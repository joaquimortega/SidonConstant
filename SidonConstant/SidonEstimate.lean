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

open MvPolynomial
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- `S(1, n) = 1`: for `P = ∑ c_i z_i` take `z_i` with `c_i z_i = |c_i|`. (The vendored proof uses
the Bohnenblust–Hille inequality.) -/
theorem sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1 := by
  refine le_antisymm ((isLeast_sidonConst 1 n).2 ⟨zero_le_one, fun P hP ↦ ?_⟩)
    (one_le_sidonConst hn 1)
  rw [one_mul]
  -- evaluate at `z_i = conj c_i / |c_i|`
  let z : Fin n → ℂ := fun i ↦
    (starRingEnd ℂ) (P.coeff (Finsupp.single i 1)) / ‖P.coeff (Finsupp.single i 1)‖
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i ↦ by
    simp only [z, norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj]
    exact div_self_le_one _
  refine le_trans ?_ (norm_eval_le_supNorm P hz)
  have h : eval z P = (coeffSum P : ℂ) := by
    rw [eval_eq, coeffSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hd : α.degree = 1 := by
      have := hP (mem_support_iff.1 hα)
      rw [Finsupp.degree_eq_weight_one]; exact this
    obtain ⟨i, rfl⟩ : ∃ i, α = Finsupp.single i 1 := by
      have := (Finsupp.sum_eq_one_iff α).1 hd
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    have h0 : (‖P.coeff (Finsupp.single i 1)‖ : ℂ) ≠ 0 := by simpa using hα
    rw [Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
      Finsupp.single_eq_same, pow_one]
    simp only [z]
    rw [← mul_div_assoc, Complex.mul_conj', sq, mul_div_assoc, div_self h0, mul_one]
  rw [h, Complex.norm_real]
  exact le_abs_self _

/-- The estimate that Lemmas 2 and 3 give:
`S(m, n) ≤ ((eκ)^m + (2me)^{1/2}) (n^{m-1}/(m-1)!)^{1/2}` for `n > m²`. -/
theorem sidonConst_le_explicit {m n : ℕ} (hn : m ^ 2 < n) :
    sidonConst m n ≤ ((Real.exp 1 * kappa) ^ m + √(2 * m * Real.exp 1)) *
      √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  have hk := one_le_kappa
  refine (isLeast_sidonConst m n).2 ⟨by positivity, fun P hP ↦ ?_⟩
  have h1 := coeffSum_remainderPart_le hn hP
  have h2 := formCoeffSum_tetrahedral_le hP
  rw [← polarCoeff_tetrahedralPart,
    ← coeffSum_eq_formCoeffSum (isHomogeneous_tetrahedralPart hP)] at h2
  have h3 : √((n - 1).choose (m - 1) : ℝ) ≤ √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
    refine Real.sqrt_le_sqrt ((Nat.choose_le_pow_div _ _).trans ?_)
    gcongr
    omega
  rw [Real.sqrt_mul (by positivity)] at h1
  have h4 := supNorm_nonneg P
  have h5 : (Real.exp 1 * kappa) ^ m * √((n - 1).choose (m - 1) : ℝ) * supNorm P ≤
      (Real.exp 1 * kappa) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) * supNorm P := by gcongr
  rw [coeffSum_eq_add]
  linarith

/-- **Theorem 1.** There is an absolute constant `C` such that
`S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` when `n > m²` (the paper supposes also `m > 1`, which is not
needed). -/
theorem theorem1 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, m ^ 2 < n →
      sidonConst m n ≤ C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  have hk := one_le_kappa
  refine ⟨Real.exp 1 * kappa + 2 * Real.exp 1, by positivity, fun m n hn ↦
    (sidonConst_le_explicit hn).trans ?_⟩
  gcongr
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have h1 : √(2 * m * Real.exp 1) ≤ (2 * Real.exp 1) ^ m := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 : ℝ) * m ≤ 2 ^ m * 2 ^ m := by
      have h3 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      have h4 : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
      exact mul_le_mul h4 h3 (by positivity) (by positivity)
    have h5 : Real.exp 1 ≤ Real.exp 1 ^ m * Real.exp 1 ^ m := by
      rw [← pow_add]
      exact le_self_pow₀ (Real.one_le_exp zero_le_one) (by omega)
    calc 2 * (m : ℝ) * Real.exp 1 ≤ 2 ^ m * 2 ^ m * (Real.exp 1 ^ m * Real.exp 1 ^ m) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  linarith [pow_add_pow_le (by positivity : 0 ≤ Real.exp 1 * kappa)
    (by positivity : 0 ≤ 2 * Real.exp 1) hm.ne']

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
