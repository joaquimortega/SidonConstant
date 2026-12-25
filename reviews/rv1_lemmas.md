# Review rv1: definitions and M1–M6 (Sections 1–4 of arXiv:0903.1455)

Reviewed at commit 70af93a against the PDF. "Proved" means proved in Lean by the referee in `scratch/` (gitignored; list at the end).

**Nothing blocks the freeze: no false statement, no blocker.** Every statement is true as written, including `m = 0`, `m = 1`, `n = 0`, `m > n` and an empty `σ`.

| Module | Statements | Blueprint | Verdict |
|---|---|---|---|
| `Defs.lean` | faithful | – | accept |
| M1 Polarization | true, faithful | complete, correct | accept |
| M2 Kappa | true, faithful | (c) has no proof (finding 1) | accept the statements; revise the document |
| M3 Tetrahedral | true, faithful | complete, correct | accept; optional: finding 5 |
| M4 Remainder | true, faithful | complete, correct | accept; optional: findings 6, 7 |
| M5 Hypercontractivity | true, faithful | complete, correct | accept; optional: finding 8 |
| M6 TetrahedralSidon | true, faithful | complete, one import missing (finding 3) | accept |

## Findings

**1. M2, step 5 (c) (major, blueprint only; solved in `scratch/K3.lean`).** `sinc(πt) ≤ (1-t²)^a (1+0.33t⁴)` is stated "for small `t`" without proof and without a range. It is false at `t = 1/2` (the constant there is 0.350), true for `t ≤ 1/3` (0.307). It needs a lower estimate of `(1-t²)^a`, which the document does not give.
*Fix*: replace step 5 by the proof with logarithms, which avoids real powers and is checked in Lean. Let `d_p = log sinc(π/p) - (π²/6) log(1-p⁻²)`.
  - For `p ≥ 11`: `0 ≤ d_p ≤ 0.38 p⁻⁴`, from the Taylor bounds of `sin` and `|x + x²/2 + log(1-x)| ≤ x³/(1-x)` (`Real.abs_log_sub_add_sum_range_le`).
  - `∑_{p ≥ 11} p⁻⁴ ≤ 1/3000`, by telescoping.
  - `-log κ = ∑_{p ≤ 7} d_p + ∑_{p ≥ 11} d_p + (π²/6) log(6/π²)`.
  - The first and last terms together are between `log(1/2.2093084)` and `log(1/2.2093078)`.

**2. M2, step 5 (minor).**
  - The primes `≤ 7` are enough for **both** bounds, not only the upper one: `2.2093078·exp(-0.38/3000) = 2.20903 > 2.209`. So `sin(π/11)` and `sin(π/13)` are not needed.
  - Step (a) is in Tau Ceti: `TauCeti.sin_bound_seven` (`|x| ≤ 1`), file `TauCeti/Analysis/SpecialFunctions/Trigonometric/Bounds.lean`. `Kappa.lean` needs a `public import` of it.
  - The numerical part is done by the Mathlib tactic `dyadic_interval` (`Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic`), without `+native`; the axioms are the three standard ones.
  - With the primes `≤ 13` the margin that the written proof can use for `2.209` is `8.3·10⁻⁵` (after the factor `exp(0.33 ∑ p⁻⁴)`), not `1.0·10⁻⁴`, which is the margin of `κ` itself. It is still enough.
  - Checked: `κ = 2.2092261`, `1/(QW) = 2.2092433`, `W = 0.97313`, `(6/π²)/q = 0.98358`; the raw product passes 2.209 at `p = 1879`.

**3. M6, step 1 (minor).** `BohnenblustHille.sum_insertNth` is in `Blei.lean`, which `TetrahedralSidon.lean` does not import (checked: unknown identifier).
*Fix*: add `public import BohnenblustHille.Blei`, or write "`Fin.consEquiv` and `Equiv.sum_comp`" in the document.

**4. `blueprint/README.md`, the rule (minor, fix before the implementation starts).** The list of forbidden results has a gap. `BohnenblustHille.sum_sqrt_sum_classCard_mul_le` (`MainTheorem.lean`) contains a stronger Lemma 3: for injective indices `classCard = (m-1)!`, and Cauchy–Schwarz gives the estimate with `√2^{m-1}` in place of `e^{m-1}` and without `κ`. "Everything on `polarForm`" can be read as permission. `bayart` and `sum_sqrt_sum_sq_norm_coeff_le` (`Bayart.lean`) also replace Theorem 3.
*Fix*: add these three names to the forbidden list.

**5. `eval_tetrahedralPart_eq_integral` (minor).** `hr : AEStronglyMeasurable r μ` is superfluous: if `r` is not integrable, its integral is `0 ≠ 1`, against `h1`. Proved without it (`P1b.lean`).
*Fix*: delete `(hr : AEStronglyMeasurable r μ)`. `hK` cannot simply be deleted (without it `∫ r^k = 0` may be a junk value).

**6. `choose_sub_choose_le`, `coeffSum_remainderPart_le` (minor, optional).** Both hold for `m ^ 2 ≤ n`, and without the factor `2` (proved in this form, `P4.lean`). The present statements are those of the paper. Keep them, or replace `hn : m ^ 2 < n` by `hn : m ^ 2 ≤ n`, which contains the paper's case.

**7. `Remainder.lean`, imports (minor).** `public import BohnenblustHille.MainTheorem` is not needed: `sum_sq_norm_coeff_le_supNorm_sq` is in `Polydisc.lean`, already imported, and `coeffSum_le_sqrt_choose_mul` is private. Checked: `P4.lean` proves the whole module importing only `SidonConstant.Tetrahedral`. Without this import the forbidden theorems are not in scope here.
*Fix*: delete the line.

**8. M5, hypotheses (minor, optional).**
  - `two_point_logSobolev`: `ha`, `hb` are superfluous, since `(|a|-|b|)² ≤ (a-b)²` (`two_point_real` in `P5.lean`). *Fix*: delete both; the proof reduces to `|a|, |b|`.
  - `hypercontractivity`: `[IsProbabilityMeasure μ]` follows from `hind` (`iIndepFun.isProbabilityMeasure`). Keep it, it is the usual form. Keep `hε` too.

**9. `supNorm_tetrahedralPart_le` (minor, no change proposed).** `[Finite σ]` is not necessary mathematically, but its removal costs a reduction to `P.vars`, and the paper has `n` variables.

## What was checked
- **Elaboration**: with the coercions shown, `choose_sub_choose_le`, `averagingFun`, `logSobolev_cube`, `polarization` and `hypercontractivity_cube` have their casts in the right places. `n + m - 1` and `m - 1` are in ℕ and harmless for `m = 0`; `1 / 2` is real.
- **Library names**: all the names of M1–M6 that were looked up exist with the cited meaning; only `sum_insertNth` (finding 3) is not reachable from its module.
- **M5 by hand**: the derivatives of step 1, the decomposition of the entropy, the factor `4m`, and step 4. Numerically (random `f`, `n ≤ 5`) the two sides of `logSobolev_cube` have ratio at most `1.000`; random complex chaoses, `0 ≤ m ≤ n`, satisfy Theorem 3 (equality for `m = 0`).
- **M6 by hand**: the count `k!`, `binom(n-1, k)`, the constant `e^k · e · κ^m`. `norm_polarForm_update_le` accepts points with `|z_i| ≤ 1`, which is needed since `|λ_i| = 1` and `ε_i = ±1`; for `m = 1` its factor is `1`.
- **M4**: `choose_sub_choose_le` without the factor `2` for `m ≤ 13` and many `n`; `card_not_tetrahedral` by enumeration for `m, n ≤ 4`.
- **`polarization`** numerically for `m ≤ 3`, `n ≤ 3` (not proved in Lean).
- **Interface M6 → M7**: `coeffSum (tetrahedralPart P)` is estimated by Lemma 3 through `coeffSum_eq_formCoeffSum`, `isHomogeneous_tetrahedralPart`, `polarCoeff_tetrahedralPart`; the implicit `m` agrees (last example of `P5.lean`).

## NOTEBOOK, sections 1–2 (items on Sections 1–4 of the paper)
Items 1, 2, 3, 7, 9, 10, 11, 12 were compared with the PDF and are right. Section 2 is right for these sections. The comparison of the PDF with the TeX file was not repeated.
  - **Item 1, optional addition**: the misprint is harmless for the proof. The first inequality of the last display is true also with `n+m+1` (for `m = 2` it reads `3n+3 ≤ 4n`; checked in exact arithmetic for `2 ≤ m ≤ 12` and `m² < n < m² + 80`). Only the sentence on the number of monomials is wrong.
  - **Item 3, wording**: perhaps the authors meant "a factor *greater* than `c^m` with `c < 1`" (lower estimate divided by upper estimate). Suggested: "it must be `c > 1`, or 'greater than' in place of 'less than'".
  - **Item 7, to add**: `λ_{i_1}(z)` has modulus `1`, so it is not in the open disc; the supremum over `𝔻ⁿ × 𝔻ⁿ` is the same by continuity.
  - **Item 12, to add**: in the proof of Lemma 1, `t_1, t_2, …` are first the coordinates of a point of `Q` and then, in the integral over `Qⁿ`, points of `Q`.
  - **Item 11, to add** (if finding 6 is accepted): `n ≥ m²` is enough in Lemma 2.

## Lean proofs in `scratch/` (worktree `rv1`, all compile without `sorry`)
The primes in the names avoid a clash with the scaffold. P1, P1b, P3, P4 and P5 use statements of the scaffold as black boxes; the scaffold lemmas used in P1, P1b, P3, P4 are themselves proved in these files, except as said below.
- `P1.lean`: `multiForm_single`, `supNorm_le_formSupNorm`, `coeffSum_eq_formCoeffSum`, `coeff_tetrahedralPart`, `isHomogeneous_tetrahedralPart`, `coeffSum_eq_add`, `polarCoeff_tetrahedralPart`, `supNorm_tetrahedralPart_le` (Lemma 1, from the other statements of M3).
- `P1b.lean`: `eval_tetrahedralPart_eq_integral` without `hr`.
- `P2.lean`: the first five statements of M2.
- `P3.lean`: `integral_averagingFun`, `integral_averagingFun_pow`, `norm_averagingFun_le`.
- `P4.lean`: `card_not_tetrahedral`; `choose_sub_choose_le` and Lemma 2 for `m² ≤ n` and without the factor `2`.
- `P5.lean`: `exists_polarCoeff_eq`; the two-point inequality for `0 < b ≤ a` (step 1 of M5); its extension to real `a, b` from the scaffold statement; the interface M6 → M7 from the scaffold statements.
- `K3.lean`: `kappa_bounds`, complete and independent of the scaffold lemmas; axioms `propext`, `Classical.choice`, `Quot.sound`. `d_bounds` needs `maxHeartbeats 400000`, within the limit of `GUIDE_impl.md`.

Together these cover all of M2, M3 and M4, and M1 except `polarization`. Not proved in Lean: `polarization`, `logSobolev_cube`, `hypercontractivity_cube`, `hypercontractivity`, `formCoeffSum_tetrahedral_le`.
