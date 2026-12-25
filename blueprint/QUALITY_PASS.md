# Quality pass (Tau Ceti filters)

Final pass (25 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: three agents on disjoint groups of modules.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `SidonConstant/`.
* All the constants of `SidonConstant/` depend only on `propext`, `Classical.choice` and `Quot.sound` (`scripts/AllAxioms.lean`).
* The 41 theorems of `comparator/challenge.json` do not depend on the Bohnenblust–Hille inequality of the copied files, nor on the results deduced from it, nor on its other tools that would replace Theorem 3. This was checked by following all the constants in the proofs; a control theorem that does depend on them was detected.
* The library builds without warnings with the Mathlib standard linter set. `#lint in SidonConstant` (14 linters): 0 errors.
* `scripts/check_binders.py SidonConstant`: 0 numerals or variables of doubtful type. In the statements of the comparator the variables of type `ℕ` are degrees, numbers of variables and indices.
* `scripts/check_statements.py scaffold-reviewed .`: no public statement of the reviewed scaffold has changed.
* `lake comparator` accepts the 41 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: `(1+x/n)^n ≤ e^x`, `(log n)^m/n → 0` (Mathlib); the Taylor bounds of `sin` and `cos`, the bound of `|sinc x - 1|`, the root of a power, the number of injective maps, integrability of bounded powers (Tau Ceti). The numerical bounds of `κ` use the Mathlib tactic `dyadic_interval`.
  `exact?` was tried on part of the helper statements, with about ten timeouts; the others were compared by searching only, so other duplicates cannot be excluded.
  Tau Ceti has modules on logarithmic Sobolev inequalities (`Probability/MarkovChain/LogSobolev`, `Probability/MarkovChain/Product/LogSobolev`) that could replace `logSobolev_cube`; they were not compiled in the shared store, and the proof here was kept.
- **Q2, project duplicates.** One lemma each for: the supports of the two parts of a polynomial, the bounds of `binom(n+m-1, m)` (`choose_le_exp_mul_div_pow`), the sum of the first terms and a geometric tail (`summable_and_tsum_le`), the seven ranges of `log n` (`goodRadius_of_head_le`), and a function with nonnegative derivative.
- **Q3, hypotheses and imports.** Superfluous conditions `1 ≤ m`, `1 ≤ n` were removed from helper lemmas.
- **Q4, proofs.** The two proofs with more than 80 lines were split into lemmas that state a step of the blueprint.
- **Q5, names and docstrings.** Helpers that are used in one file are private; the ranges have descriptive names. The notes on the paper are in the blueprint, and the module docstrings say what is proved and how.
- **Q6, blueprint.** Section "Implementation notes" in the documents M1–M9, with the differences between the final proofs and the plan.
