/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Hypercontractivity
public import SidonConstant.Tetrahedral

/-!
# The coefficients of the tetrahedral part

**Lemma 3** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `|||T(B)|||₁ ≤ (eκ)^m binom(n-1, m-1)^{1/2} ‖P‖_∞`
(`formCoeffSum_tetrahedral_le`). The coefficients are grouped by the first index; the Cauchy–Schwarz
inequality and Theorem 3 are applied in the other `m - 1`, and then the inequality (6) of Harris and
Lemma 1.
-/

open MvPolynomial BohnenblustHille

@[expose] public noncomputable section

namespace SidonConstant

/-- **Lemma 3.** `|||T(B)|||₁ ≤ (eκ)^m binom(n-1, m-1)^{1/2} ‖P‖_∞` for every homogeneous polynomial
`P` of degree `m` in `n` variables with associated form `B` (the paper supposes `m < n`, which is
not needed). -/
theorem formCoeffSum_tetrahedral_le {m n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    formCoeffSum (formTetrahedral (polarCoeff (m := m) P)) ≤
      (Real.exp 1 * kappa) ^ m * √((n - 1).choose (m - 1)) * supNorm P := by
  sorry

end SidonConstant
