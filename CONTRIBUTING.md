# Contributing to tpt-solver

Thanks for taking the time to help. For now, contributions are handled through
GitHub issues: report a bug, or suggest a feature. Please don't open pull requests.

## Before you open an issue

Search the existing issues first, open and closed, in case it has already been
reported or discussed. If it has, add your details to that thread instead.

Use the template that fits:

- **Bug report** for a wrong answer, a crash, or a result the checker refused.
- **Feature request** for a new input format, theory, or CLI option.

## Reporting a bug

Bugs are easiest to fix when they can be reproduced, so include:

- **The input.** Attach the file, or a minimal version that still shows the problem.
- **The exact command**, including every flag.
- **What you got and what you expected**, such as SAT, UNSAT, or what another
  solver returned for the same input.
- **Your version and platform.** Run `tpt-solver --version` and name your operating
  system.
- **The checker output**, if it printed a verdict line.

If the checker rejected a result that is actually valid, say so explicitly. That is a
bug in its own right, not just a failed answer.

## Suggesting a feature

Describe the problem you want solved before the solution. Then say how the feature
should behave.

Also say what it does to trust. Every reported answer goes through the independent
checker, so a new theory, input format, or output needs a path for that check. If
you don't know whether one exists, say that and we can work it out in the issue.
