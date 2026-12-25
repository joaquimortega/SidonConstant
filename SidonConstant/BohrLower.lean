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

/-- The terms with `m > θ log n`: `r^m binom(n+m-1, m)^{1/2} ≤ q^m`. -/
private lemma pow_mul_sqrt_choose_le {m n : ℕ} {c q θ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hθ : 0 < θ) (hθm : θ * Real.log n < m)
    (hq2 : c ^ 2 * Real.exp 1 * (1 / θ + Real.log n / n) ≤ q ^ 2) :
    (c * √(Real.log n / n)) ^ m * √((n + m - 1).choose m) ≤ q ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := Real.log_natCast_nonneg n
  set L := Real.log n
  set r := c * √(L / n) with hr
  have hr2 : r ^ 2 = c ^ 2 * (L / n) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul,
    pow_mul]
  refine (mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow n hm) (by positivity)).trans ?_
  rw [← mul_pow]
  gcongr
  refine le_trans ?_ hq2
  have h1 : L / m ≤ 1 / θ := by
    rw [div_le_div_iff₀ hm0 hθ]
    linarith
  calc r ^ 2 * (Real.exp 1 * ((n : ℝ) + m) / m) = c ^ 2 * Real.exp 1 * (L / m + L / n) := by
        rw [hr2]
        field_simp
    _ ≤ _ := by gcongr

/-- The exponential inequality for the terms with `m ≤ θ log n`, where `θ = 1/(2a)`:
`(e^a)^{2m} (θ log n / m)^m ≤ n`. -/
private lemma exp_pow_mul_div_pow_le {m n : ℕ} {a θ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hθ : θ = 1 / (2 * a)) (hθm : (m : ℝ) ≤ θ * Real.log n) :
    Real.exp a ^ (2 * m) * (θ * Real.log n / m) ^ m ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have := Real.log_natCast_nonneg n
  set y := θ * Real.log n / m with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : y ^ m ≤ Real.exp (θ * Real.log n - m) := by
    have h2 : y ≤ Real.exp (y - 1) := by
      have := Real.add_one_le_exp (y - 1)
      linarith
    refine (pow_le_pow_left₀ hy0 h2 m).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hy]
    field_simp
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hn0)
  have h3 : θ * (2 * a) = 1 := by rw [hθ]; field_simp
  have h4 := mul_le_mul_of_nonneg_right hθm (show 0 ≤ 2 * a - 1 by linarith)
  have h5 : θ * Real.log n * (2 * a) = Real.log n := by
    rw [mul_right_comm, h3, one_mul]
  push_cast
  linear_combination h4 + h5

/-- The terms with `m ≤ θ log n`: `r^m S(m, n) ≤ 4 m q^m`. -/
private lemma pow_mul_sidonConst_le_of_le_log {m n : ℕ} {c q θ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hθ : θ = 1 / (2 * (1 + Real.log kappa)))
    (hθm : (m : ℝ) ≤ θ * Real.log n) (hq2 : c ^ 2 * Real.exp 1 / θ ≤ q ^ 2) :
    (c * √(Real.log n / n)) ^ m * sidonConst m n ≤ 4 * m * q ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk := one_le_kappa
  have hlk := Real.log_nonneg hk
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith
  have hL := Real.log_natCast_nonneg n
  have hmL : (m : ℝ) ≤ Real.log n := hθm.trans (mul_le_of_le_one_left hL hθ1)
  have := Real.one_le_exp (zero_le_one (α := ℝ))
  set K := Real.exp 1 * kappa with hK
  have hKa : K = Real.exp (1 + Real.log kappa) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have hK1 : Real.exp 1 ≤ K := le_mul_of_one_le_right (by positivity) hk
  set L := Real.log n with hLdef
  set r := c * √(L / n) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = c ^ 2 * (L / n) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  set A := (n : ℝ) ^ (m - 1) / (m - 1)! with hA
  have hA0 : 0 ≤ A := by positivity
  have : 0 < K := by positivity
  clear_value r K A
  have h1 : sidonConst m n ≤ 4 * K ^ m * √A := by
    refine (sidonConst_le_explicit (sq_lt_of_le_log hn hmL)).trans ?_
    rw [← hK, ← hA]
    gcongr
    have h2 : √(2 * m * Real.exp 1) ≤ 3 * K ^ m := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have h3 : 2 * (m : ℝ) ≤ Real.exp 1 ^ (2 * m) := by
        have := Real.add_one_le_exp ((2 * m : ℕ) : ℝ)
        rw [← Real.exp_one_pow] at this
        push_cast at this
        linarith
      have h4 : Real.exp 1 ≤ 9 := by linarith [Real.exp_one_lt_d9]
      calc 2 * (m : ℝ) * Real.exp 1 ≤ K ^ (2 * m) * 9 := by
            gcongr
            exact h3.trans (by gcongr)
        _ = _ := by rw [mul_comm 2 m, pow_mul]; ring
    linarith
  have h5 : A ≤ m * (n : ℝ) ^ m * Real.exp 1 ^ m / (n * (m : ℝ) ^ m) := by
    have h6 : (m : ℝ) ^ m / m ! ≤ Real.exp 1 ^ m := by
      have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (by positivity) m
      rwa [← Real.exp_one_pow] at this
    have h7 : A = m * (n : ℝ) ^ m / (n * (m : ℝ) ^ m) * ((m : ℝ) ^ m / m !) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hA, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ (n : ℝ)]
      push_cast
      field_simp
    rw [h7, mul_div_right_comm _ (Real.exp 1 ^ m)]
    gcongr
  have h8 := exp_pow_mul_div_pow_le hm hn (by linarith) hθ hθm
  rw [← hKa, ← hLdef] at h8
  have h9 : (r ^ m * (4 * K ^ m * √A)) ^ 2 ≤ (4 * m * q ^ m) ^ 2 := by
    have hrm : (r ^ m) ^ 2 = (c ^ 2 * (L / n)) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, hr2]
    have e : (c ^ 2 * (L / n)) ^ m * ((n : ℝ) ^ m * Real.exp 1 ^ m / (m : ℝ) ^ m) =
        (c ^ 2 * Real.exp 1 / θ) ^ m * (θ * L / m) ^ m := by
      rw [← mul_pow (n : ℝ), ← div_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    calc (r ^ m * (4 * K ^ m * √A)) ^ 2 = 16 * ((r ^ m) ^ 2 * K ^ (2 * m) * A) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA0, mul_comm 2 m, pow_mul K]
          ring
      _ ≤ 16 * ((c ^ 2 * (L / n)) ^ m * K ^ (2 * m) *
            (m * (n : ℝ) ^ m * Real.exp 1 ^ m / (n * (m : ℝ) ^ m))) := by
          rw [hrm]
          gcongr
      _ = 16 * m / n * (((c ^ 2 * (L / n)) ^ m *
            ((n : ℝ) ^ m * Real.exp 1 ^ m / (m : ℝ) ^ m)) * K ^ (2 * m)) := by
          field_simp
      _ = 16 * m / n * ((c ^ 2 * Real.exp 1 / θ) ^ m * (K ^ (2 * m) * (θ * L / m) ^ m)) := by
          rw [e]
          ring
      _ ≤ 16 * m / n * ((q ^ 2) ^ m * n) := by gcongr
      _ = 16 * m * (q ^ m) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm m 2]
          field_simp
      _ ≤ 16 * m ^ 2 * (q ^ m) ^ 2 := by
          gcongr
          exact le_self_pow₀ hm1 two_ne_zero
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h9

/-- Each term of `∑ r^m S(m, n)`, `r = c (log n / n)^{1/2}`, tends to `0` as `n → ∞`. -/
private lemma tendsto_pow_mul_sidonConst {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (c * √(Real.log n / n)) ^ m * sidonConst m n) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := SidonConstant.formula2
  have h1 : Tendsto (fun n : ℕ ↦ (c * C) ^ m * √(Real.log n ^ m / n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ Real.log n ^ m / n) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using this
    simpa using h2.sqrt.const_mul ((c * C) ^ m)
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _))
    ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := Real.log_natCast_nonneg n
  have e : √(Real.log n / n) ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) = √(Real.log n ^ m / n) := by
    have h3 : (n : ℝ) ^ (((m : ℝ) - 1) / 2) = √((n : ℝ) ^ (m - 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Nat.cast_sub hm]
      congr 1
      push_cast
      ring
    have h4 : √(Real.log n / n) ^ m = √((Real.log n / n) ^ m) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_natCast_mul (by positivity), mul_comm]
    rw [h3, h4, ← Real.sqrt_mul (by positivity)]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, div_pow, pow_succ (n : ℝ)]
    field_simp
  calc (c * √(Real.log n / n)) ^ m * sidonConst m n
      ≤ (c * √(Real.log n / n)) ^ m * (C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2)) := by
        gcongr
        exact h m n hm
    _ = (c * C) ^ m * (√(Real.log n / n) ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2)) := by
        rw [mul_pow, mul_pow]
        ring
    _ = _ := by rw [e]

/-- For every `c < (2e(1 + log κ))^{-1/2}`, `K_n ≥ c (log n / n)^{1/2}` if `n` is large enough. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ}
    (hc : c < 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _)).trans
      (isGreatest_bohrRadius hn).1.1.le
  have hk := one_le_kappa
  have hlk := Real.log_nonneg hk
  have := Real.exp_pos 1
  set θ := 1 / (2 * (1 + Real.log kappa)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hc1 : c ^ 2 * Real.exp 1 / θ < 1 := by
    have h1 := pow_lt_pow_left₀ hc hc0.le two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)] at h1
    have e : c ^ 2 * Real.exp 1 / θ = c ^ 2 * (2 * Real.exp 1 * (1 + Real.log kappa)) := by
      rw [hθ]
      field_simp
    rwa [e]
  set B := c ^ 2 * Real.exp 1 / θ with hB
  set q := √((B + 1) / 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (B + 1) / 2 := Real.sq_sqrt (by positivity)
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    linarith
  have hlarge : ∀ᶠ n : ℕ in atTop,
      c ^ 2 * Real.exp 1 * (1 / θ + Real.log n / n) ≤ q ^ 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using this
    have h2 := (h1.const_add (1 / θ)).const_mul (c ^ 2 * Real.exp 1)
    have e : c ^ 2 * Real.exp 1 * (1 / θ + 0) = B := by rw [hB]; ring
    rw [e] at h2
    exact h2.eventually_le_const (by rw [hq2]; linarith)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖(c * √(Real.log n / n)) ^ (k + 1) * sidonConst (k + 1) n‖ ≤
        4 * ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) := by
    filter_upwards [hlarge, eventually_ge_atTop 1] with n hn hn1 k
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sidonConst_nonneg _ _))]
    rcases lt_or_ge (θ * Real.log n) ((k + 1 : ℕ) : ℝ) with h | h
    · have h1 := pow_mul_sqrt_choose_le (m := k + 1) (by omega) hn1 hc0.le hq0 hθ0 h hn
      refine (mul_le_mul_of_nonneg_left (sidonConst_le_sqrt_choose _ _)
        (by positivity)).trans (h1.trans (le_mul_of_one_le_left (by positivity) ?_))
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    · exact pow_mul_sidonConst_le_of_le_log (by omega) hn1 hc0.le hq0 hθ h (by linarith)
  have hsum : Summable fun k : ℕ ↦ 4 * ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := q) (by rwa [Real.norm_of_nonneg hq0])
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left 4
    refine h2.congr fun k ↦ ?_
    rw [pow_one, mul_assoc]
  have htend := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ ↦ (0 : ℝ)) hsum
    (fun k ↦ tendsto_pow_mul_sidonConst (m := k + 1) (by omega) hc0.le) hbound
  rw [tsum_zero] at htend
  filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hbound,
    eventually_gt_atTop 1] with n hn hb hn1
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  exact le_bohrRadius_of_tsum_le hn1.le (by positivity) (hsum.of_norm_bounded hb) hn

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
