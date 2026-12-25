/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.SidonEstimate

/-!
# The Bohr radius of the polydisc

**Theorem 2** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `K_n ≥ γ (log n / n)^{1/2}` (`theorem2`), and the
estimate `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for `b(n) = K_n / (log n / n)^{1/2}`
(`exists_tendsto_zero_le_bohrRadius_div`). For small `m` the terms of
`∑_{m ≥ 1} r^m S(m, n)` are estimated by Theorem 1, and for large `m` by the trivial estimate (3).
-/

open MvPolynomial Filter Topology
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- `(log n)^m / n ≤ m!`. -/
theorem log_pow_div_le_factorial (n m : ℕ) :
    Real.log n ^ m / n ≤ m ! := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (Real.log n) (Real.log_natCast_nonneg n) m
  rw [Real.exp_log hn', div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hn']
  linarith

/-- `(log n)² < n` for `n ≥ 1`: Theorem 1 can be used for all `1 < m ≤ log n`. -/
theorem sq_lt_of_le_log {m n : ℕ} (hn : 1 ≤ n) (hmn : (m : ℝ) ≤ Real.log n) : m ^ 2 < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 : Real.log n = 2 * Real.log √(n : ℝ) := by rw [Real.log_sqrt hn'.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (show 0 < √(n : ℝ) / 2 by positivity)
  rw [Real.log_div hs.ne' two_ne_zero] at h2
  have h3 := Real.log_two_lt_d9
  have h4 : (m : ℝ) < √(n : ℝ) := by linarith
  have h5 : (m : ℝ) ^ 2 < n := by
    have := Real.sq_sqrt hn'.le
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), h4]
  exact_mod_cast h5

/-- The estimate of the trivial bound that leads to (10):
`binom(n+m-1, m)^{1/2} ≤ (2e)^m max(1, n/m)^{m/2}`. -/
theorem sqrt_choose_le (m n : ℕ) :
    √((n + m - 1).choose m) ≤ (2 * Real.exp 1) ^ m * √(max 1 ((n : ℝ) / m)) ^ m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set M := max 1 ((n : ℝ) / m)
  have hM : 1 ≤ M := le_max_left _ _
  have h1 : ((n + m - 1).choose m : ℝ) ≤ (2 * Real.exp 1 * M) ^ m := by
    calc ((n + m - 1).choose m : ℝ) ≤ ((n : ℝ) + m) ^ m / m ! := by
          refine (Nat.choose_le_pow_div m (n + m - 1)).trans ?_
          gcongr
          exact_mod_cast (by omega : n + m - 1 ≤ n + m)
      _ = ((n : ℝ) / m + 1) ^ m * ((m : ℝ) ^ m / m !) := by
          rw [mul_div_assoc', ← mul_pow, add_mul, div_mul_cancel₀ _ hm'.ne', one_mul]
      _ ≤ (2 * M) ^ m * Real.exp 1 ^ m := by
          have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (by positivity) m
          rw [show (m : ℝ) = m * 1 by ring, Real.exp_natCast_mul, mul_one] at this
          gcongr
          linarith [le_max_right 1 ((n : ℝ) / m)]
      _ = _ := by rw [← mul_pow]; ring
  rw [← mul_pow, Real.sqrt_le_left (by positivity)]
  refine h1.trans ?_
  rw [← pow_mul, mul_comm m 2, pow_mul]
  have h2 : (2 * Real.exp 1 * √M) ^ 2 = (2 * Real.exp 1) ^ 2 * M := by
    rw [mul_pow _ √M, Real.sq_sqrt (by positivity)]
  rw [h2]
  have := Real.one_le_exp (zero_le_one (α := ℝ))
  gcongr
  nlinarith

/-- **Theorem 2.** `K_n ≥ γ (log n / n)^{1/2}` for an absolute constant `γ > 0`. -/
theorem theorem2 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → γ * √(Real.log n / n) ≤ bohrRadius n := by
  obtain ⟨C, hC, h1⟩ := theorem1
  set C' := 2 * Real.exp 1 + 2 * C
  have hC0 : 0 < C' := by positivity
  set ε := 1 / (3 * C') with hε
  have hε0 : 0 < ε := by positivity
  have hεC : C' * ε = 1 / 3 := by rw [hε]; field_simp
  refine ⟨ε, hε0, fun n hn ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa using (isGreatest_bohrRadius le_rfl).1.1.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLn : Real.log (n : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; linarith [Real.log_le_sub_one_of_pos hn0]
  have key : ∀ m : ℕ, 1 ≤ m → (ε * √(Real.log n / n)) ^ m * sidonConst m n ≤ (1 / 3) ^ m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← hεC, mul_pow C', mul_pow ε]
    rcases lt_or_ge (Real.log (n : ℝ)) m with h | h
    · have h2 := (sidonConst_le_sqrt_choose m n).trans (sqrt_choose_le m n)
      have h3 : √(Real.log n / n) * √(max 1 ((n : ℝ) / m)) ≤ 1 := by
        rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_one,
          mul_max_of_nonneg _ _ (by positivity), mul_one]
        refine max_le hLn ?_
        rw [div_mul_div_cancel₀ hn0.ne', div_le_one hm0]
        exact h.le
      calc ε ^ m * √(Real.log n / n) ^ m * sidonConst m n
          ≤ ε ^ m * √(Real.log n / n) ^ m *
            ((2 * Real.exp 1) ^ m * √(max 1 ((n : ℝ) / m)) ^ m) := by gcongr
        _ = (2 * Real.exp 1) ^ m * ε ^ m *
            (√(Real.log n / n) * √(max 1 ((n : ℝ) / m))) ^ m := by rw [mul_pow √_]; ring
        _ ≤ C' ^ m * ε ^ m * 1 := by
            gcongr
            · linarith
            · exact pow_le_one₀ (by positivity) h3
        _ = _ := mul_one _
    · have h2 := h1 m n (sq_lt_of_le_log hn h)
      have h3 : √(Real.log n / n) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) ≤ 2 ^ m := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_comm (1 / 2 : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
        have h4 := log_pow_div_le_factorial n (k + 1)
        have h5 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
        have h6 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
        have h7 : (Real.log n / n) ^ (k + 1) * ((n : ℝ) ^ (k + 1 - 1) / (k + 1 - 1)!) =
            Real.log n ^ (k + 1) / n / k ! := by
          rw [Nat.add_sub_cancel, div_pow]; field_simp; ring
        rw [h7, div_le_iff₀ (by positivity)]
        refine h4.trans ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        gcongr
        nlinarith
      calc ε ^ m * √(Real.log n / n) ^ m * sidonConst m n
          ≤ ε ^ m * √(Real.log n / n) ^ m * (C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) := by gcongr
        _ = C ^ m * ε ^ m * (√(Real.log n / n) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) := by ring
        _ ≤ C ^ m * ε ^ m * 2 ^ m := by gcongr
        _ = (2 * C) ^ m * ε ^ m := by rw [mul_pow]; ring
        _ ≤ C' ^ m * ε ^ m := by gcongr; linarith [Real.exp_pos 1]
  have hg : HasSum (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1)) (1 / 2) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 3)
    convert this using 1
    · funext m; ring
    · norm_num
  have hb := fun m : ℕ ↦ key (m + 1) (by omega)
  have hs := Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _))
    hb hg.summable
  exact le_bohrRadius_of_tsum_le hn (by positivity) hs
    ((hs.tsum_le_tsum hb hg.summable).trans hg.tsum_eq.le)

/-- For every `c < (2e(1 + log κ))^{-1/2}`, `K_n ≥ c (log n / n)^{1/2}` if `n` is large enough. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ}
    (hc : c < 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- **The asymptotic estimate of Section 5**: `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for
`b(n) = K_n / (log n / n)^{1/2}`. -/
theorem exists_tendsto_zero_le_bohrRadius_div :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      1 / √(2 * Real.exp 1 * (1 + Real.log kappa)) + ε n ≤
        bohrRadius n / √(Real.log n / n) := by
  set B := 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))
  refine ⟨fun n ↦ min 0 (bohrRadius n / √(Real.log n / n) - B), ?_, fun n _ ↦ ?_⟩
  swap
  · dsimp only
    linarith [min_le_right 0 (bohrRadius n / √(Real.log n / n) - B)]
  refine tendsto_order.2 ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ .of_forall fun n ↦
    (min_le_left _ _).trans_lt hδ⟩
  filter_upwards [eventually_mul_sqrt_le_bohrRadius (c := B + δ / 2) (by linarith),
    eventually_ge_atTop 2] with n h hn
  have hpos : 0 < √(Real.log n / n) := by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [← le_div_iff₀ hpos] at h
  exact lt_min hδ (by linarith)

end SidonConstant
