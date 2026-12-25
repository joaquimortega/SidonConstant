/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.BohrLower

/-!
# A numerical value of `γ`

The constant `γ` of Theorem 2 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for
homogeneous polynomials*, arXiv:0903.1455, can be taken larger than `0.2`: here `K_n ≥ 0.21 (log n /
n)^{1/2}` for all `n ≥ 1` (`bohrRadius_ge_mul_sqrt`), and `0.21 ≤ b(n) ≤ 2` in `K_n = b(n) (log n /
n)^{1/2}`.
-/

open MvPolynomial BohnenblustHille

@[expose] public noncomputable section

namespace SidonConstant

/-- **The constant `γ` can be taken larger than `0.2`**: `K_n ≥ 0.21 (log n / n)^{1/2}` for all
`n ≥ 1`. -/
theorem bohrRadius_ge_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    0.21 * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- `K_n = b(n) (log n / n)^{1/2}` with `0.21 ≤ b(n) ≤ 2`, for `n > 1`. -/
theorem exists_bohrRadius_eq_mul_sqrt :
    ∃ b : ℕ → ℝ, ∀ n : ℕ, 1 < n →
      bohrRadius n = b n * √(Real.log n / n) ∧ 0.21 ≤ b n ∧ b n ≤ 2 := by
  sorry

end SidonConstant
