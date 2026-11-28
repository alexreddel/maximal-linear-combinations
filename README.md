[![Lean](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml/badge.svg)](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml)

This repository contains a Lean 4 proof of the following result: over every finite field, the largest dimension of a vector space of degree-$`d`$ forms in three variables whose nonzero members are all absolutely irreducible is 3 for $d=1$ and $d+1$ for $d \geq 2$ (see [Main.lean](https://github.com/alexreddel/maximal-linear-combinations/blob/3340cb5e146d0bfdbd7520ecaa579e3a5ff56caa/MaximalLinearCombinations/Main.lean#L47-L57)). In degree three, the upper bound of $4$ was already known. The existence part shows that this bound is attained over every finite field, proving Asgarli and Ghioca’s [Conjecture 4](https://arxiv.org/abs/2407.18104v2). See [LinearSystem.lean](https://github.com/alexreddel/maximal-linear-combinations/blob/3340cb5e146d0bfdbd7520ecaa579e3a5ff56caa/MaximalLinearCombinations/LinearSystem.lean#L187-L206) for the proof in the language of linear systems.

I used Codex (GPT-6.x) and Claude Code (Opus 5.5, Fable 5.2) to develop it. I’ve checked that the repository builds and that the main theorem has no unexpected dependencies. I haven’t independently checked a written proof and am releasing the Lean formalisation on its own.

## Checking the proof

GitHub checks every commit automatically (see the badge above and the [Actions](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml) tab). To repeat the check yourself, install [elan](https://github.com/leanprover/elan) and run these commands from the root of the repository:

```
lake exe cache get        # download the prebuilt Mathlib
lake --wfail build        # check every proof, treating warnings as errors
lake env lean Verify.lean # print the statements and check the axioms
```

[Verify.lean](Verify.lean) prints the main theorems and the definitions they rely on, so you can read exactly what is proved. It also lists the axioms each theorem depends on. The check fails if anything other than Lean’s three standard axioms (`propext`, `Classical.choice` and `Quot.sound`) appears, such as `sorryAx` from an unfinished proof.

## The cubic construction

Let $`k`$ be a finite field with more than two elements. Choose $`\tau \in k`$ with $`\tau \neq -3`$ such that $`h(U) = U^3 + \tau U + 1`$ has no root in $`k`$ ([Parameter.lean](MaximalLinearCombinations/Cubic/Parameter.lean)). The roots $`\theta_0, \theta_1, \theta_2`$ of $`h`$ are permuted cyclically by Frobenius. Put $`X_i = x + \theta_i y + \theta_i^2 z`$ and $`\rho_i = (1 - \theta_i)^{-1}`$. For $`a \in k`$ and $`b`$ in the cubic extension of $`k`$, with conjugates $`b_0, b_1, b_2`$, take

```math
F = a(\rho_0 X_0^2 X_2 + \rho_1 X_1^2 X_0 + \rho_2 X_2^2 X_1) + b_0 X_0^2 X_1 + b_1 X_1^2 X_2 + b_2 X_2^2 X_0 - \kappa X_0 X_1 X_2,
```

where $`\kappa = (1 + \rho_0\rho_1\rho_2)a + \rho_2 b_0 + \rho_0 b_1 + \rho_1 b_2`$. Frobenius fixes $`F`$, so $`F`$ has coefficients in $`k`$, and these forms make up a space of dimension $`1 + 3 = 4`$ ([Family.lean](MaximalLinearCombinations/Cubic/Family.lean)). A cubic that is reducible over the algebraic closure has a linear factor, so it vanishes on a line. [Algebra.lean](MaximalLinearCombinations/Cubic/Algebra.lean) shows that no nonzero member vanishes on a line by evaluating it at a few points of the line. There are three cases, according to whether the line passes through no vertex of the coordinate triangle, through exactly one vertex, or is one of its sides.

Over the field with two elements, [CharTwo.lean](MaximalLinearCombinations/Cubic/CharTwo.lean) uses the four cubics

```math
x^2y + x^2z + y^2z, \quad x^3 + yz^2, \quad xy^2 + y^3 + xyz + xz^2, \quad x^2y + xy^2 + xz^2 + z^3.
```

A nonzero member that is reducible over the algebraic closure is divisible by one of the seven lines over the field, or is singular at all of its rational points ([Singular.lean](MaximalLinearCombinations/Cubic/Singular.lean)). The file rules out the first case by evaluating at a point of degree four on each line. It rules out the second by finding a smooth rational point on every nonzero member.
