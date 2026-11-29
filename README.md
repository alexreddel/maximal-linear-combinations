[![Lean](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml/badge.svg)](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml)

This repository contains a Lean 4 proof of the following result: over every finite field, the largest dimension of a vector space of degree-$`d`$ forms in three variables whose nonzero members are all absolutely irreducible is 3 for $d=1$ and $d+1$ for $d \geq 2$ (see [Main.lean](https://github.com/alexreddel/maximal-linear-combinations/blob/3340cb5e146d0bfdbd7520ecaa579e3a5ff56caa/MaximalLinearCombinations/Main.lean#L47-L57)). In degree three, the upper bound of $4$ was already known. The existence part shows that this bound is attained over every finite field, proving Asgarli and Ghioca’s [Conjecture 4](https://arxiv.org/abs/2407.18104v2). See [LinearSystem.lean](https://github.com/alexreddel/maximal-linear-combinations/blob/3340cb5e146d0bfdbd7520ecaa579e3a5ff56caa/MaximalLinearCombinations/LinearSystem.lean#L187-L206) for the proof in the language of linear systems.

I used AI tools, including Codex (GPT-6.x), to develop it. I’ve checked that the repository builds and that the main theorem has no unexpected dependencies. I haven’t independently checked a written proof and am releasing the Lean formalisation on its own.

## Checking the proof

GitHub checks every commit automatically (see the badge above and the [Actions](https://github.com/alexreddel/maximal-linear-combinations/actions/workflows/lean.yml) tab). To repeat the check yourself, install [elan](https://github.com/leanprover/elan) and run these commands from the root of the repository:

```
lake exe cache get        # download the prebuilt Mathlib
lake --wfail build        # check every proof, treating warnings as errors
lake env lean Verify.lean # print the statements and check the axioms
```

[Verify.lean](Verify.lean) prints the main theorems and the definitions they rely on, so you can read exactly what is proved. It also lists the axioms each theorem depends on. The check fails if anything other than Lean’s three standard axioms (`propext`, `Classical.choice` and `Quot.sound`) appears, such as `sorryAx` from an unfinished proof.
