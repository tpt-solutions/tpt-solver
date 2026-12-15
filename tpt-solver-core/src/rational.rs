//! Exact rational arithmetic for the LRA engine and the certificate checker.
//!
//! The only arithmetic the Farkas/simplex machinery needs is exact rational
//! addition, multiplication, division and total order. Numerators and
//! denominators are 256-bit signed integers, so a 64-bit overflow VC and its
//! 128-bit widened product are exact. Any operation whose result would need more
//! than 256 bits returns `None`, so callers can degrade to
//! `Outcome::Inconclusive` rather than panic, keeping the
//! `#![deny(clippy::panic)]` guarantee.

extern crate alloc;

use core::cmp::Ordering;
use core::fmt;

/// An unsigned 256-bit integer, as two 128-bit halves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U256 {
    lo: u128,
    hi: u128,
}

impl U256 {
    const ZERO: U256 = U256 { lo: 0, hi: 0 };

    fn from_u128(lo: u128) -> U256 {
        U256 { lo, hi: 0 }
    }

    fn is_zero(self) -> bool {
        self.lo == 0 && self.hi == 0
    }

    fn checked_add(self, o: U256) -> Option<U256> {
        let (lo, carry) = self.lo.overflowing_add(o.lo);
        let hi = self.hi.checked_add(o.hi)?.checked_add(u128::from(carry))?;
        Some(U256 { lo, hi })
    }

    /// `self - o`, or `None` if `o` is larger.
    fn checked_sub(self, o: U256) -> Option<U256> {
        if self < o {
            return None;
        }
        Some(self.wrapping_sub(o))
    }

    /// `self - o` modulo 2^256.
    fn wrapping_sub(self, o: U256) -> U256 {
        let (lo, borrow) = self.lo.overflowing_sub(o.lo);
        let hi = self.hi.wrapping_sub(o.hi).wrapping_sub(u128::from(borrow));
        U256 { lo, hi }
    }

    /// The full 256-bit product of two 128-bit values.
    fn mul128(a: u128, b: u128) -> U256 {
        const M: u128 = (1u128 << 64) - 1;
        let (a0, a1) = (a & M, a >> 64);
        let (b0, b1) = (b & M, b >> 64);
        let p00 = a0 * b0;
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let p11 = a1 * b1;
        // Each partial product is below 2^128. The middle sum is below 3 * 2^64, so
        // no step can overflow.
        let mid = (p00 >> 64) + (p01 & M) + (p10 & M);
        let lo = (p00 & M) | ((mid & M) << 64);
        let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        U256 { lo, hi }
    }

    fn checked_mul(self, o: U256) -> Option<U256> {
        if self.hi != 0 && o.hi != 0 {
            return None;
        }
        let mut product = U256::mul128(self.lo, o.lo);
        if o.hi != 0 {
            let cross = U256::mul128(self.lo, o.hi);
            if cross.hi != 0 {
                return None;
            }
            product.hi = product.hi.checked_add(cross.lo)?;
        }
        if self.hi != 0 {
            let cross = U256::mul128(self.hi, o.lo);
            if cross.hi != 0 {
                return None;
            }
            product.hi = product.hi.checked_add(cross.lo)?;
        }
        Some(product)
    }

    /// The number of significant bits (`0` for zero).
    fn bits(self) -> u32 {
        if self.hi != 0 {
            256 - self.hi.leading_zeros()
        } else {
            128 - self.lo.leading_zeros()
        }
    }

    /// `self << n` for `n` below 256 (bits shifted out are dropped, so callers keep
    /// the result within range).
    fn shl(self, n: u32) -> U256 {
        match n {
            0 => self,
            1..=127 => U256 {
                lo: self.lo << n,
                hi: (self.hi << n) | (self.lo >> (128 - n)),
            },
            128..=255 => U256 {
                lo: 0,
                hi: self.lo << (n - 128),
            },
            _ => U256::ZERO,
        }
    }

    /// `self >> 1`.
    fn shr1(self) -> U256 {
        U256 {
            lo: (self.lo >> 1) | (self.hi << 127),
            hi: self.hi >> 1,
        }
    }

    /// Quotient and remainder, or `None` for a zero divisor.
    fn divrem(self, d: U256) -> Option<(U256, U256)> {
        if d.is_zero() {
            return None;
        }
        if self.hi == 0 && d.hi == 0 {
            return Some((
                U256::from_u128(self.lo / d.lo),
                U256::from_u128(self.lo % d.lo),
            ));
        }
        let (sb, db) = (self.bits(), d.bits());
        if sb < db {
            return Some((U256::ZERO, self));
        }
        // Restoring division: subtract d << i wherever it fits, from the top bit
        // down. The loop runs over the quotient's bit length, not all 256 bits.
        let shift = sb - db;
        let mut divisor = d.shl(shift);
        let mut q = U256::ZERO;
        let mut r = self;
        for i in (0..=shift).rev() {
            if r >= divisor {
                r = r.wrapping_sub(divisor);
                if i < 128 {
                    q.lo |= 1u128 << i;
                } else {
                    q.hi |= 1u128 << (i - 128);
                }
            }
            divisor = divisor.shr1();
        }
        Some((q, r))
    }

    /// `self >> n` for `n` below 256.
    fn shr(self, n: u32) -> U256 {
        match n {
            0 => self,
            1..=127 => U256 {
                lo: (self.lo >> n) | (self.hi << (128 - n)),
                hi: self.hi >> n,
            },
            128..=255 => U256 {
                lo: self.hi >> (n - 128),
                hi: 0,
            },
            _ => U256::ZERO,
        }
    }

    /// The number of trailing zero bits. Only meaningful for a nonzero value.
    fn trailing_zeros(self) -> u32 {
        if self.lo != 0 {
            self.lo.trailing_zeros()
        } else {
            128 + self.hi.trailing_zeros()
        }
    }

    /// Greatest common divisor. Binary (shift and subtract) GCD, so no 256-bit
    /// division is needed.
    fn gcd(a: U256, b: U256) -> U256 {
        if a.is_zero() {
            return b;
        }
        if b.is_zero() {
            return a;
        }
        if a.hi == 0 && b.hi == 0 {
            return U256::from_u128(gcd_u128(a.lo, b.lo));
        }
        let (za, zb) = (a.trailing_zeros(), b.trailing_zeros());
        let common = za.min(zb);
        let mut x = a.shr(za);
        let mut y = b.shr(zb);
        // Both are odd from here on.
        loop {
            if x > y {
                core::mem::swap(&mut x, &mut y);
            }
            y = y.wrapping_sub(x);
            if y.is_zero() {
                break;
            }
            y = y.shr(y.trailing_zeros());
        }
        x.shl(common)
    }

    /// Decimal digits, most significant first.
    fn to_decimal(self) -> alloc::string::String {
        let mut digits = alloc::vec::Vec::new();
        let mut v = self;
        let ten = U256::from_u128(10);
        loop {
            let Some((q, r)) = v.divrem(ten) else { break };
            digits.push(b'0' + r.lo as u8);
            v = q;
            if v.is_zero() {
                break;
            }
        }
        if digits.is_empty() {
            digits.push(b'0');
        }
        digits.reverse();
        alloc::string::String::from_utf8(digits).unwrap_or_default()
    }
}

/// Euclid's gcd on 128-bit values.
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl PartialOrd for U256 {
    fn partial_cmp(&self, o: &U256) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for U256 {
    fn cmp(&self, o: &U256) -> Ordering {
        self.hi.cmp(&o.hi).then(self.lo.cmp(&o.lo))
    }
}

/// A signed 256-bit integer in sign-magnitude form. Zero is never negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Int {
    neg: bool,
    mag: U256,
}

impl Int {
    fn from_i128(v: i128) -> Int {
        Int {
            neg: v < 0,
            mag: U256::from_u128(v.unsigned_abs()),
        }
    }

    fn from_mag(mag: U256) -> Int {
        Int { neg: false, mag }
    }

    fn signed(neg: bool, mag: U256) -> Int {
        Int {
            neg: neg && !mag.is_zero(),
            mag,
        }
    }

    fn is_zero(self) -> bool {
        self.mag.is_zero()
    }

    fn negate(self) -> Int {
        Int::signed(!self.neg, self.mag)
    }

    fn to_i128(self) -> Option<i128> {
        if self.mag.hi != 0 {
            return None;
        }
        if self.neg {
            if self.mag.lo <= 1u128 << 127 {
                Some((self.mag.lo as i128).wrapping_neg())
            } else {
                None
            }
        } else if self.mag.lo <= i128::MAX as u128 {
            Some(self.mag.lo as i128)
        } else {
            None
        }
    }

    fn checked_add(self, o: Int) -> Option<Int> {
        if self.neg == o.neg {
            return Some(Int::signed(self.neg, self.mag.checked_add(o.mag)?));
        }
        match self.mag.cmp(&o.mag) {
            Ordering::Greater => Some(Int::signed(self.neg, self.mag.checked_sub(o.mag)?)),
            Ordering::Less => Some(Int::signed(o.neg, o.mag.checked_sub(self.mag)?)),
            Ordering::Equal => Some(Int::from_mag(U256::ZERO)),
        }
    }

    fn checked_mul(self, o: Int) -> Option<Int> {
        Some(Int::signed(self.neg != o.neg, self.mag.checked_mul(o.mag)?))
    }

    /// Floor division by a positive magnitude `d`: the quotient and the remainder,
    /// which lies in `[0, d)`.
    fn floor_div(self, d: U256) -> Option<(Int, U256)> {
        let (q, r) = self.mag.divrem(d)?;
        if !self.neg {
            return Some((Int::from_mag(q), r));
        }
        if r.is_zero() {
            return Some((Int::signed(true, q), r));
        }
        // -(|a|) = -(q+1)*d + (d - r)
        let q1 = q.checked_add(U256::from_u128(1))?;
        Some((Int::signed(true, q1), d.checked_sub(r)?))
    }
}

/// An exact rational `num / den` with `den > 0` (canonical form: the fraction is
/// reduced, so equal values have equal representations).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    num: Int,
    den: U256,
}

impl Rational {
    /// Build from an integer numerator and denominator, reducing by the GCD.
    fn from_parts(num: Int, den: Int) -> Option<Rational> {
        if den.is_zero() {
            return None;
        }
        let num = Int::signed(num.neg != den.neg, num.mag);
        let g = U256::gcd(num.mag, den.mag);
        let (n, _) = num.mag.divrem(g)?;
        let (d, _) = den.mag.divrem(g)?;
        Some(Rational {
            num: Int::signed(num.neg, n),
            den: d,
        })
    }

    /// Build a rational, reducing by the GCD. Returns `None` for a zero denominator.
    pub fn new(num: i128, den: i128) -> Option<Rational> {
        Rational::from_parts(Int::from_i128(num), Int::from_i128(den))
    }

    /// From a plain integer.
    pub fn from_i64(n: i64) -> Rational {
        Rational {
            num: Int::from_i128(n as i128),
            den: U256::from_u128(1),
        }
    }

    /// The rational zero.
    pub fn zero() -> Rational {
        Rational {
            num: Int::from_mag(U256::ZERO),
            den: U256::from_u128(1),
        }
    }

    /// Whether the rational is exactly zero.
    pub fn is_zero(self) -> bool {
        self.num.is_zero()
    }

    /// Whether the rational is strictly negative.
    pub fn is_negative(self) -> bool {
        self.num.neg
    }

    /// Whether the rational is strictly positive.
    pub fn is_positive(self) -> bool {
        !self.num.neg && !self.num.is_zero()
    }

    /// The value as a `u64`, iff it is a non-negative integer that fits.
    /// Used by the array-theory front end, whose element universe is `u64`.
    pub fn to_u64(self) -> Option<u64> {
        if self.den != U256::from_u128(1) || self.num.neg || self.num.mag.hi != 0 {
            return None;
        }
        u64::try_from(self.num.mag.lo).ok()
    }

    /// Negation. Takes and returns `Rational` by value, not `&Self`/`Neg`, to match
    /// the rest of this by-value, no-operator-overload API on a small `Copy` type.
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Rational {
        Rational {
            num: self.num.negate(),
            den: self.den,
        }
    }

    /// Addition, or `None` on overflow. By-value like [`Rational::neg`], not `Add`.
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, o: Rational) -> Option<Rational> {
        let num = self
            .num
            .checked_mul(Int::from_mag(o.den))?
            .checked_add(o.num.checked_mul(Int::from_mag(self.den))?)?;
        let den = self.den.checked_mul(o.den)?;
        Rational::from_parts(num, Int::from_mag(den))
    }

    /// Multiplication, or `None` on overflow. By-value like [`Rational::neg`], not
    /// `Mul`.
    #[allow(clippy::should_implement_trait)]
    pub fn mul(self, o: Rational) -> Option<Rational> {
        let num = self.num.checked_mul(o.num)?;
        let den = self.den.checked_mul(o.den)?;
        Rational::from_parts(num, Int::from_mag(den))
    }

    /// Total order. By-value like [`Rational::neg`]; the reference-taking
    /// [`Ord::cmp`] impl below delegates to this one.
    ///
    /// Cross-multiplication when it fits. Otherwise the order comes from the
    /// continued-fraction comparison, which is exact and needs no wider integers.
    #[allow(clippy::should_implement_trait)]
    pub fn cmp(self, o: Rational) -> Ordering {
        if let (Some(lhs), Some(rhs)) = (
            self.num.checked_mul(Int::from_mag(o.den)),
            o.num.checked_mul(Int::from_mag(self.den)),
        ) {
            return lhs.cmp_signed(rhs);
        }
        cmp_fraction(self.num, self.den, o.num, o.den)
    }

    /// Division, or `None` on overflow or division by zero.
    pub fn checked_div(self, o: Rational) -> Option<Rational> {
        if o.is_zero() {
            return None;
        }
        let num = self.num.checked_mul(Int::from_mag(o.den))?;
        let den = Int::signed(o.num.neg, self.den.checked_mul(o.num.mag)?);
        Rational::from_parts(num, den)
    }

    /// The canonical `(numerator, denominator)` pair, when both fit in `i128`.
    /// Test-only: production code never needs to decompose a `Rational`, but the
    /// oracle differential test below does, to compare against an independent
    /// reference implementation.
    #[cfg(test)]
    pub(crate) fn parts(self) -> Option<(i128, i128)> {
        Some((self.num.to_i128()?, Int::from_mag(self.den).to_i128()?))
    }
}

impl Int {
    /// Signed comparison.
    fn cmp_signed(self, o: Int) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.mag.cmp(&o.mag),
            (true, true) => o.mag.cmp(&self.mag),
        }
    }
}

/// Exact comparison of `a/b` with `c/d` (both denominators positive) by continued
/// fractions. It needs only division, so it cannot overflow.
fn cmp_fraction(a: Int, b: U256, c: Int, d: U256) -> Ordering {
    let (Some((qa, ra)), Some((qc, rc))) = (a.floor_div(b), c.floor_div(d)) else {
        return Ordering::Equal;
    };
    match qa.cmp_signed(qc) {
        Ordering::Equal => {}
        other => return other,
    }
    // Both fractional parts lie in [0, 1): ra/b and rc/d.
    match (ra.is_zero(), rc.is_zero()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            // ra/b < rc/d exactly when d/rc < b/ra, so compare the reciprocals.
            cmp_fraction(Int::from_mag(d), rc, Int::from_mag(b), ra)
        }
    }
}

impl Rational {
    /// The number of bits needed for the larger of the numerator's magnitude and
    /// the denominator. Arithmetic cost grows with it, so callers use it to charge
    /// work.
    pub fn bit_len(self) -> u32 {
        self.num.mag.bits().max(self.den.bits())
    }

    /// Whether the value is an integer (denominator one).
    pub fn is_integer(self) -> bool {
        self.den == U256::from_u128(1)
    }

    /// The numerator of the canonical form (carries the sign), or `None` if it
    /// does not fit in `i128`.
    pub fn num(self) -> Option<i128> {
        self.num.to_i128()
    }

    /// The denominator of the canonical form (always positive), or `None` if it
    /// does not fit in `i128`.
    pub fn den(self) -> Option<i128> {
        Int::from_mag(self.den).to_i128()
    }

    /// The greatest integer not above the value.
    pub fn floor(self) -> Option<Rational> {
        let (q, _) = self.num.floor_div(self.den)?;
        Rational::from_parts(q, Int::from_mag(U256::from_u128(1)))
    }

    /// Parse `n` or `n/d` in the same form [`Display`](fmt::Display) prints.
    /// Returns `None` on malformed text, a zero denominator, or overflow.
    pub fn parse(text: &str) -> Option<Rational> {
        match text.split_once('/') {
            None => Rational::new(text.parse().ok()?, 1),
            Some((n, d)) => Rational::new(n.parse().ok()?, d.parse().ok()?),
        }
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign = if self.num.neg { "-" } else { "" };
        let num = self.num.mag.to_decimal();
        if self.den == U256::from_u128(1) {
            write!(f, "{sign}{num}")
        } else {
            write!(f, "{sign}{num}/{}", self.den.to_decimal())
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Rational {
    fn cmp(&self, o: &Self) -> Ordering {
        Rational::cmp(*self, *o)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn display_parse_round_trip() {
        for r in [
            Rational::new(3, 1).unwrap(),
            Rational::new(-7, 3).unwrap(),
            Rational::new(1, 2).unwrap(),
            Rational::zero(),
        ] {
            assert_eq!(Rational::parse(&r.to_string()), Some(r));
        }
        assert_eq!(Rational::parse("4/0"), None);
        assert_eq!(Rational::parse("x/2"), None);
        assert_eq!(Rational::parse("6/4"), Rational::new(3, 2));
    }

    #[test]
    fn arithmetic() {
        let a = Rational::new(1, 2).unwrap();
        let b = Rational::new(1, 3).unwrap();
        assert_eq!(a.add(b).unwrap(), Rational::new(5, 6).unwrap());
        assert_eq!(a.mul(b).unwrap(), Rational::new(1, 6).unwrap());
        assert_eq!(Rational::new(2, 4).unwrap(), Rational::new(1, 2).unwrap());
        assert!(Rational::new(-3, 1).unwrap().is_negative());
        assert!(!Rational::new(-3, 1).unwrap().is_zero());
    }

    #[test]
    fn ordering() {
        assert!(Rational::new(1, 3).unwrap() < Rational::new(1, 2).unwrap());
        assert_eq!(
            Rational::new(2, 4)
                .unwrap()
                .cmp(Rational::new(1, 2).unwrap()),
            Ordering::Equal
        );
    }
}

/// Differential fuzzing of `Rational` against an independent, arbitrary-precision
/// reference implementation (spec §4.2: a custom exact-rational is only permitted
/// if it's checked against a reference oracle from day one — `num-rational` is a
/// dev-dependency-only oracle, never a runtime dependency of this `no_std` crate).
#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod oracle {
    use super::Rational;
    use num_rational::Ratio;
    use proptest::prelude::*;

    /// Bounded so every operation below stays comfortably within `i128`; the
    /// point of this test is comparing *values*, not `Rational`'s own overflow
    /// handling (already covered directly by `invariants.rs`/unit tests).
    fn small_num() -> impl Strategy<Value = i64> {
        -1_000i64..=1_000
    }
    fn small_den() -> impl Strategy<Value = i64> {
        1i64..=1_000
    }

    fn to_oracle(n: i64, d: i64) -> Ratio<i128> {
        Ratio::new(n as i128, d as i128)
    }

    fn oracle_parts(r: Ratio<i128>) -> (i128, i128) {
        (*r.numer(), *r.denom())
    }

    proptest! {
        #[test]
        fn add_matches_oracle(n1 in small_num(), d1 in small_den(), n2 in small_num(), d2 in small_den()) {
            let ours = Rational::new(n1 as i128, d1 as i128).unwrap()
                .add(Rational::new(n2 as i128, d2 as i128).unwrap())
                .unwrap();
            let oracle = to_oracle(n1, d1) + to_oracle(n2, d2);
            prop_assert_eq!(ours.parts(), Some(oracle_parts(oracle)));
        }

        #[test]
        fn mul_matches_oracle(n1 in small_num(), d1 in small_den(), n2 in small_num(), d2 in small_den()) {
            let ours = Rational::new(n1 as i128, d1 as i128).unwrap()
                .mul(Rational::new(n2 as i128, d2 as i128).unwrap())
                .unwrap();
            let oracle = to_oracle(n1, d1) * to_oracle(n2, d2);
            prop_assert_eq!(ours.parts(), Some(oracle_parts(oracle)));
        }

        #[test]
        fn neg_matches_oracle(n in small_num(), d in small_den()) {
            let ours = Rational::new(n as i128, d as i128).unwrap().neg();
            let oracle = -to_oracle(n, d);
            prop_assert_eq!(ours.parts(), Some(oracle_parts(oracle)));
        }

        #[test]
        fn cmp_matches_oracle(n1 in small_num(), d1 in small_den(), n2 in small_num(), d2 in small_den()) {
            let ours = Rational::new(n1 as i128, d1 as i128).unwrap()
                .cmp(Rational::new(n2 as i128, d2 as i128).unwrap());
            let oracle = to_oracle(n1, d1).cmp(&to_oracle(n2, d2));
            prop_assert_eq!(ours, oracle);
        }

        #[test]
        fn is_zero_and_is_negative_match_oracle(n in small_num(), d in small_den()) {
            let ours = Rational::new(n as i128, d as i128).unwrap();
            let oracle = to_oracle(n, d);
            prop_assert_eq!(ours.is_zero(), oracle.numer() == &0);
            prop_assert_eq!(ours.is_negative(), oracle.numer() < &0);
        }

        #[test]
        fn checked_div_matches_oracle(n1 in small_num(), d1 in small_den(), n2 in small_num(), d2 in small_den()) {
            prop_assume!(n2 != 0);
            let ours = Rational::new(n1 as i128, d1 as i128).unwrap()
                .checked_div(Rational::new(n2 as i128, d2 as i128).unwrap())
                .unwrap();
            let oracle = to_oracle(n1, d1) / to_oracle(n2, d2);
            prop_assert_eq!(ours.parts(), Some(oracle_parts(oracle)));
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod wide_tests {
    use super::*;

    const M: i128 = i128::MAX;

    fn r(n: i128, d: i128) -> Rational {
        Rational::new(n, d).unwrap()
    }

    #[test]
    fn product_beyond_128_bits_is_exact() {
        let big = r(M, 1).mul(r(M, 1)).unwrap();
        assert_eq!(
            big.to_string(),
            "28948022309329048855892746252171976962977213799489202546401021394546514198529"
        );
        assert_eq!(big.num(), None);
        assert_eq!(big.checked_div(r(M, 1)).unwrap(), r(M, 1));
    }

    #[test]
    fn product_past_256_bits_is_none_not_a_panic() {
        let sq = r(M, 1).mul(r(M, 1)).unwrap();
        // (M^2)^2 is about 2^508, which does not fit in 256 bits.
        assert_eq!(sq.mul(sq), None);
    }

    #[test]
    fn comparison_is_exact_when_cross_products_overflow() {
        let u = r(M, M - 1);
        let v = u.mul(u).unwrap();
        assert_eq!(v.cmp(u), Ordering::Greater);
        assert_eq!(u.cmp(v), Ordering::Less);
        assert_eq!(v.cmp(v), Ordering::Equal);
        assert_eq!(u.neg().cmp(v), Ordering::Less);
    }

    #[test]
    fn floor_of_big_values_including_negative() {
        let u = r(M, M - 1);
        assert_eq!(u.floor().unwrap(), r(1, 1));
        assert_eq!(u.neg().floor().unwrap(), r(-2, 1));
    }

    #[test]
    fn i128_extremes_round_trip() {
        assert_eq!(
            r(i128::MIN, 1).to_string(),
            "-170141183460469231731687303715884105728"
        );
        assert_eq!(r(i128::MIN, 1).num(), Some(i128::MIN));
        assert_eq!(r(i128::MIN, 1).neg().num(), None);
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod division_tests {
    use super::*;

    /// A deterministic pseudo-random 256-bit value with a random bit length.
    fn next(seed: &mut u64) -> U256 {
        let mut step = || {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *seed
        };
        let len = (step() % 257) as u32;
        let mut v = U256::ZERO;
        for _ in 0..len {
            v = v.shl(1);
            v.lo |= u128::from(step() & 1);
        }
        v
    }

    /// Euclid's gcd built on `divrem`, as an independent reference.
    fn euclid(mut a: U256, mut b: U256) -> U256 {
        while !b.is_zero() {
            let r = a.divrem(b).unwrap().1;
            a = b;
            b = r;
        }
        a
    }

    #[test]
    fn binary_gcd_matches_euclid() {
        let mut seed = 0xc0ffee_u64;
        for _ in 0..3000 {
            let a = next(&mut seed);
            let b = next(&mut seed);
            assert_eq!(U256::gcd(a, b), euclid(a, b));
        }
        let x = U256::from_u128(1 << 100).shl(3);
        assert_eq!(U256::gcd(x, U256::from_u128(12)), U256::from_u128(4));
    }

    #[test]
    fn divrem_satisfies_the_division_identity() {
        let mut seed = 0x5eed_u64;
        for _ in 0..3000 {
            let a = next(&mut seed);
            let d = next(&mut seed);
            if d.is_zero() {
                assert_eq!(a.divrem(d), None);
                continue;
            }
            let (q, r) = a.divrem(d).unwrap();
            assert!(r < d, "remainder must be below the divisor");
            // a = q * d + r, with the product and sum in range.
            let back = q.checked_mul(d).and_then(|p| p.checked_add(r));
            assert_eq!(back, Some(a));
        }
    }
}
