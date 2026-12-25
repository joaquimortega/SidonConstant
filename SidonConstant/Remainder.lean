/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Tetrahedral
public import BohnenblustHille.MainTheorem

/-!
# The remainder `R(P)`

**Lemma 2** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `|||R(P)|||₁ ≤ (2me n^{m-1}/(m-1)!)^{1/2} ‖P‖_∞` when `n > m²`
(`coeffSum_remainderPart_le`), by the Cauchy–Schwarz inequality and the number of monomials that are
not tetrahedral, `binom(n+m-1, m) - binom(n, m)`.
-/

open MvPolynomial BohnenblustHille
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- The number of monomials `z^α` of degree `m` in `n` variables with `max_j α_j > 1` is
`binom(n+m-1, m) - binom(n, m)` (the paper has `n + m + 1`, a misprint). -/
theorem card_not_tetrahedral (m n : ℕ) :
    ((Finset.univ : Finset (Fin n)).finsuppAntidiag m |>.filter fun α ↦ ∃ i, 1 < α i).card =
      (n + m - 1).choose m - n.choose m := by
  sorry

/-- `binom(n+m-1, m) - binom(n, m) ≤ 2em n^{m-1}/(m-1)!` for `n > m²`. -/
theorem choose_sub_choose_le {m n : ℕ} (hn : m ^ 2 < n) :
    ((n + m - 1).choose m - n.choose m : ℝ) ≤
      2 * Real.exp 1 * m * ((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  sorry

/-- **Lemma 2.** `|||R(P)|||₁ ≤ (2me n^{m-1}/(m-1)!)^{1/2} ‖P‖_∞` for every homogeneous polynomial
`P` of degree `m` in `n > m²` variables. -/
theorem coeffSum_remainderPart_le {m n : ℕ} (hn : m ^ 2 < n) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    coeffSum (remainderPart P) ≤
      √(2 * m * Real.exp 1 * ((n : ℝ) ^ (m - 1) / (m - 1)!)) * supNorm P := by
  sorry

end SidonConstant
