/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.GammaTerms

/-!
# A numerical value of `γ`

The constant `γ` of Theorem 2 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for
homogeneous polynomials*, arXiv:0903.1455, can be taken larger than `0.2`: here `K_n ≥ 0.21 (log n /
n)^{1/2}` for all `n ≥ 1` (`bohrRadius_ge_mul_sqrt`), and `0.21 ≤ b(n) ≤ 2` in `K_n = b(n) (log n /
n)^{1/2}`. The proof splits according to the size of `log n` into the eight ranges of
`GammaTerms.lean` and applies the criterion `le_bohrRadius_of_tsum_le`.
-/

open MvPolynomial
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div

@[expose] public noncomputable section

namespace SidonConstant

/-- `N ≤ n` if `x < log n` and `N ≤ 2.7182818283^x`. -/
private lemma le_of_lt_log {n N x : ℕ} (hN : (N : ℝ) ≤ 2.7182818283 ^ x)
    (h : (x : ℝ) < Real.log n) : N ≤ n := by
  have hn0 : (0 : ℝ) < n := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    rw [h0, Nat.cast_zero, Real.log_zero] at h
    exact h.not_ge (Nat.cast_nonneg x)
  have h1 : (N : ℝ) ≤ Real.exp x := by
    rw [← Real.exp_one_pow]
    exact hN.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le x)
  exact_mod_cast (h1.trans_lt ((Real.lt_log_iff_exp_lt hn0).1 h)).le

/-- `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2` for `r = 0.21 (log n / n)^{1/2}` and `n ≥ 2`. -/
private lemma goodRadius_mul_sqrt {n : ℕ} (hn : 2 ≤ n) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  rcases le_or_gt (Real.log n) 3 with h3 | h3
  · exact goodRadius_of_log_le_three hn h3
  rcases le_or_gt (Real.log n) 7 with h7 | h7
  · exact goodRadius_of_log_le_seven
      (le_of_lt_log (x := 3) (by norm_num) (by exact_mod_cast h3)) h7
  rcases le_or_gt (Real.log n) 9 with h9 | h9
  · exact goodRadius_of_log_le_nine
      (le_of_lt_log (x := 7) (by norm_num) (by exact_mod_cast h7)) h9
  rcases le_or_gt (Real.log n) 12 with h12 | h12
  · exact goodRadius_of_log_le_twelve
      (le_of_lt_log (x := 9) (by norm_num) (by exact_mod_cast h9)) h12
  rcases le_or_gt (Real.log n) 16 with h16 | h16
  · exact goodRadius_of_log_le_sixteen
      (le_of_lt_log (x := 12) (by norm_num) (by exact_mod_cast h12)) h16
  rcases le_or_gt (Real.log n) 24 with h24 | h24
  · exact goodRadius_of_log_le_twentyfour
      (le_of_lt_log (x := 16) (by norm_num) (by exact_mod_cast h16)) h24
  rcases le_or_gt (Real.log n) 34 with h34 | h34
  · exact goodRadius_of_log_le_thirtyfour
      (le_of_lt_log (x := 24) (by norm_num) (by exact_mod_cast h24)) h34
  exact goodRadius_of_thirtyfour_le_log h34.le

/-- **The constant `γ` can be taken larger than `0.2`**: `K_n ≥ 0.21 (log n / n)^{1/2}` for all
`n ≥ 1`. -/
theorem bohrRadius_ge_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    0.21 * √(Real.log n / n) ≤ bohrRadius n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using (isGreatest_bohrRadius le_rfl).1.1.le
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have h := goodRadius_mul_sqrt hn2
  exact le_bohrRadius_of_tsum_le hn (by positivity) h.1 h.2

/-- `K_n = b(n) (log n / n)^{1/2}` with `0.21 ≤ b(n) ≤ 2`, for `n > 1`. -/
theorem exists_bohrRadius_eq_mul_sqrt :
    ∃ b : ℕ → ℝ, ∀ n : ℕ, 1 < n →
      bohrRadius n = b n * √(Real.log n / n) ∧ 0.21 ≤ b n ∧ b n ≤ 2 := by
  refine ⟨fun n ↦ bohrRadius n / √(Real.log n / n), fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h : 0 < √(Real.log n / n) :=
    Real.sqrt_pos.2 (div_pos (Real.log_pos hn1) (by linarith))
  exact ⟨(div_mul_cancel₀ _ h.ne').symm, (le_div_iff₀ h).2 (bohrRadius_ge_mul_sqrt hn.le),
    (div_le_iff₀ h).2 (bohrRadius_le_two_mul_sqrt hn)⟩

end SidonConstant
