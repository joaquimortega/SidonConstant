/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Remainder
public import SidonConstant.TetrahedralSidon
public import BohnenblustHille.RandomPolynomials

/-!
# The estimate of the Sidon constant

**Theorem 1** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` when `n > m² > 1`
(`theorem1`), from Lemmas 2 and 3; the estimate (2); and the optimality of (1) and (3) up to a
factor exponential in `m` (`sidonConst_two_sided`).
-/

open MvPolynomial BohnenblustHille
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- The estimate that Lemmas 2 and 3 give:
`S(m, n) ≤ ((eκ)^m + (2me)^{1/2}) (n^{m-1}/(m-1)!)^{1/2}` for `n > m² > 1`. -/
theorem sidonConst_le_explicit {m n : ℕ} (hm : 1 < m) (hn : m ^ 2 < n) :
    sidonConst m n ≤ ((Real.exp 1 * kappa) ^ m + √(2 * m * Real.exp 1)) *
      √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  sorry

/-- **Theorem 1.** There is an absolute constant `C` such that
`S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` when `n > m² > 1`. -/
theorem theorem1 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 < m → m ^ 2 < n →
      sidonConst m n ≤ C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  sorry

/-- The estimate (2): `S(m, n) ≤ C^m n^{(m-1)/2}` with an absolute constant `C`. It follows from
Theorem 1 and the trivial estimate (3). -/
theorem formula2 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m →
      sidonConst m n ≤ C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  sorry

/-- **Optimality.** The estimates (1), for `n > m²`, and (3), for `n ≤ m²`, together give the right
value of `S(m, n)` up to a factor `c^m`, where `c > 1` is an absolute constant. -/
theorem sidonConst_two_sided :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (m ^ 2 < n → √((n : ℝ) ^ (m - 1) / (m - 1)!) ≤ c ^ m * sidonConst m n ∧
        sidonConst m n ≤ c ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) ∧
      (n ≤ m ^ 2 → √((n + m - 1).choose m) ≤ c ^ m * sidonConst m n ∧
        sidonConst m n ≤ √((n + m - 1).choose m)) := by
  sorry

end SidonConstant
