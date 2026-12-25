/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.BohrRadius

/-!
# The Bohr radius of the polydisc: Theorem 2

`K_n ≥ γ √(log n / n)` (Theorem 2 of the paper) and the asymptotic estimate
`b(n) ≥ 1/√2 + o(1)`, where `b(n) = K_n / √(log n / n)` (Section 4). Both follow from the criterion
`∑_{m ≥ 1} r^m S(m, n) ≤ 1/2` of `BohrRadius.lean` and the bound `S(m, n) ≤ e m (√2)^m √(D/n)`,
`D = binom(n+m-1, m)`, which is Corollary 1 together with `(n/m)^m ≤ D`; what remains is to estimate
`(log n / n)^m D / n` in the different ranges of `m`.
-/

open MvPolynomial Finset Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-! ### Theorem 2 and the asymptotic estimate -/

/-- `m^m / m! ≤ e^m`. -/
private lemma pow_div_factorial_le (m : ℕ) : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
  have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (by positivity) m
  rwa [show (m : ℝ) = m * 1 by ring, Real.exp_natCast_mul, mul_one] at this

/-- The number `binom(n+m-1, m)` of monomials of degree `m` in `n` variables is at least
`(n/m)^m`. -/
lemma div_pow_le_choose {m n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / m) ^ m ≤ ((n + m - 1).choose m : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) m (n + m - 1)
  rw [show n + m - 1 + 1 - m = n by omega] at h
  refine le_trans ?_ h
  rw [div_pow]
  gcongr
  exact_mod_cast Nat.factorial_le_pow m

/-- `D^{(m-1)/(2m)} √(n/m) ≤ √D` for `D = binom(n+m-1, m)`, since `(n/m)^m ≤ D`. -/
lemma rpow_choose_mul_sqrt_div_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * √((n : ℝ) / m) ≤
      √((n + m - 1).choose m) := by
  set D : ℝ := ((n + m - 1).choose m : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]; exact_mod_cast Nat.choose_pos (by omega)
  have h1 : √((n : ℝ) / m) ≤ D ^ (1 / (2 * m : ℝ)) := by
    have : √((n : ℝ) / m) = (((n : ℝ) / m) ^ m) ^ (1 / (2 * m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp
    rw [this]; exact Real.rpow_le_rpow (by positivity) (div_pow_le_choose hn) (by positivity)
  calc _ ≤ D ^ (((m : ℝ) - 1) / (2 * m)) * D ^ (1 / (2 * m : ℝ)) := by gcongr
    _ = √D := by rw [← Real.rpow_add hD0, Real.sqrt_eq_rpow]; congr 1; field_simp; ring

/-- `S(m, n) ≤ e m (√2)^m √(D/n)`, with `D = binom(n+m-1, m)`: Corollary 1 and `(n/m)^m ≤ D`. -/
private lemma sidonConst_le_mul_sqrt_choose_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sidonConst m n ≤ Real.exp 1 * m * √2 ^ m * √((n + m - 1).choose m / n) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set D : ℝ := ((n + m - 1).choose m : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]; exact_mod_cast Nat.choose_pos (by omega)
  rcases eq_or_ne n 1 with rfl | _
  · have hD1 : D = 1 := by rw [hD, show 1 + m - 1 = m by omega]; simp
    refine (sidonConst_le_sqrt_choose m 1).trans ?_
    rw [← hD, hD1]; simp only [Nat.cast_one, div_one, Real.sqrt_one, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hm1)
      (one_le_pow₀ h2)
  rcases eq_or_ne m 1 with rfl | hm1'
  · rw [sidonConst_one hn]
    have : D / n = 1 := by rw [hD]; simp [hn0.ne']
    rw [this]; simp only [Nat.cast_one, mul_one, Real.sqrt_one, pow_one]
    exact one_le_mul_of_one_le_of_one_le he h2
  have hc := corollary1 (m := m) (n := n) (by omega)
  rw [← hD] at hc
  have hx : D ^ (((m : ℝ) - 1) / (2 * m)) ≤ √m * √(D / n) := by
    have h4 : 0 < √((n : ℝ) / m) := Real.sqrt_pos.2 (by positivity)
    refine le_of_mul_le_mul_right ?_ h4
    calc _ ≤ √D := rpow_choose_mul_sqrt_div_le hm hn
      _ = _ := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp
  have he1 : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 1 := by
    have h := Real.one_add_inv_pow_le_exp (n := m - 1)
    rwa [Nat.cast_sub hm, Nat.cast_one, ← one_div] at h
  calc _ ≤ _ := hc
    _ ≤ Real.exp 1 * √m * √2 ^ m * (√m * √(D / n)) := by
        have h5 : √2 ^ (m - 1) ≤ √2 ^ m := pow_le_pow_right₀ h2 (by omega)
        gcongr
    _ = Real.exp 1 * (√m * √m) * √2 ^ m * √(D / n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hm0.le]

/-- A bound for `r^{2m} D / n` gives one for the term `r^m S(m, n)` of the criterion. -/
private lemma pow_mul_sidonConst_le_of_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {r A b : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (h : (r ^ 2) ^ m * ((n + m - 1).choose m / n) ≤ A ^ 2 * (b ^ 2) ^ m) :
    r ^ m * sidonConst m n ≤ Real.exp 1 * A * m * (√2 * b) ^ m := by
  have h1 : r ^ m * √((n + m - 1).choose m / n) ≤ A * b ^ m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2,
      pow_mul, pow_mul]
    exact h
  calc _ ≤ r ^ m * (Real.exp 1 * m * √2 ^ m * √((n + m - 1).choose m / n)) := by
        have := sidonConst_le_mul_sqrt_choose_div hm hn; gcongr
    _ = Real.exp 1 * m * √2 ^ m * (r ^ m * √((n + m - 1).choose m / n)) := by ring
    _ ≤ Real.exp 1 * m * √2 ^ m * (A * b ^ m) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma choose_le_add_pow_div {m n : ℕ} (hn : 1 ≤ n) :
    ((n + m - 1).choose m : ℝ) ≤ ((n : ℝ) + m) ^ m / m.factorial := by
  refine (Nat.choose_le_pow_div m (n + m - 1)).trans ?_
  gcongr
  exact_mod_cast (by omega : n + m - 1 ≤ n + m)

private lemma log_pow_div_factorial_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.log n ^ m / m.factorial ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pow_div_factorial_le_exp (x := Real.log n)
    (Real.log_nonneg (by exact_mod_cast hn)) m
  rwa [Real.exp_log hn0] at this

/-- The uniform bound: `r^m S(m,n) ≤ 2 e m (√2 c)^m` for all `m ≥ 1`, if `2 e log n ≤ √n`. -/
private lemma pow_mul_sidonConst_le {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n)
    (hL : 2 * Real.exp 1 * Real.log n ≤ √n) {m : ℕ} (hm : 1 ≤ m) :
    (c * √(Real.log n / n)) ^ m * sidonConst m n ≤ Real.exp 1 * 2 * m * (√2 * c) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.exp_pos 1
  refine pow_mul_sidonConst_le_of_sq hm (by omega) (by positivity) (by norm_num) hc ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_assoc, mul_comm ((2 : ℝ) ^ 2)]
  gcongr
  have hch := choose_le_add_pow_div (m := m) (n := n) (by omega)
  have hfact : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rcases le_or_gt ((m : ℝ) ^ 2) n with h | h
  · -- `m ≤ √n`
    have h1 : ((n : ℝ) + m) ^ m ≤ n ^ m * Real.exp 1 := by
      calc ((n : ℝ) + m) ^ m = n ^ m * (1 + m / n) ^ m := by rw [← mul_pow]; congr 1; field_simp
        _ ≤ n ^ m * Real.exp (m / n) ^ m := by
          gcongr; linarith [Real.add_one_le_exp ((m : ℝ) / n)]
        _ = n ^ m * Real.exp (m ^ 2 / n) := by
          rw [← Real.exp_natCast_mul]; congr 2; ring
        _ ≤ _ := by gcongr; rw [div_le_one hn0]; exact h
    have h2 := log_pow_div_factorial_le (n := n) (by omega) m
    calc (Real.log n / n) ^ m * ((n + m - 1).choose m / n)
        ≤ (Real.log n / n) ^ m * ((n ^ m * Real.exp 1) / m.factorial / n) := by
          have := hch.trans (div_le_div_of_nonneg_right h1 hfact.le)
          gcongr
      _ = Real.exp 1 * ((Real.log n ^ m / m.factorial) / n) := by rw [div_pow]; field_simp
      _ ≤ Real.exp 1 * (n / n) := by gcongr
      _ ≤ 2 ^ 2 := by rw [div_self hn0.ne']; linarith [Real.exp_one_lt_d9]
  · -- `m > √n`
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
    have hsm : √(n : ℝ) ≤ m := by rw [Real.sqrt_le_left hm0.le]; exact h.le
    have h1 : ((n : ℝ) + m) ≤ (2 * √n) * m := by nlinarith
    have h2 : ((n + m - 1).choose m : ℝ) ≤ (2 * Real.exp 1 * √n) ^ m := by
      calc _ ≤ _ := hch
        _ ≤ ((2 * √n) * m) ^ m / m.factorial := by gcongr
        _ = (2 * √n) ^ m * ((m : ℝ) ^ m / m.factorial) := by rw [mul_pow]; ring
        _ ≤ (2 * √n) ^ m * Real.exp 1 ^ m := by have := pow_div_factorial_le m; gcongr
        _ = _ := by rw [← mul_pow]; congr 1; ring
    calc (Real.log n / n) ^ m * ((n + m - 1).choose m / n)
        ≤ (Real.log n / n) ^ m * ((2 * Real.exp 1 * √n) ^ m / 1) := by gcongr
      _ = ((2 * Real.exp 1 * Real.log n) * √n / n) ^ m := by rw [div_one, ← mul_pow]; congr 1; ring
      _ ≤ 1 ^ m := by
          gcongr
          rw [div_le_one hn0]
          calc _ ≤ √n * √n := by gcongr
            _ = _ := hsq
      _ ≤ 2 ^ 2 := by norm_num

/-- The bound of the proof of Theorem 2, for all `n ≥ 2` and `m ≥ 1`. -/
private lemma pow_mul_sidonConst_le_of_two_le {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) :
    (ε * √(Real.log n / n)) ^ m * sidonConst m n ≤
      Real.exp 1 * m * (2 * √(Real.exp 1) * ε) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he0 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hch := choose_le_add_pow_div (m := m) (n := n) (by omega)
  have key : (Real.log n / n) ^ m * ((n + m - 1).choose m / n) ≤ (2 * Real.exp 1) ^ m := by
    rcases le_or_gt m n with h | h
    · have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
      have h2 := log_pow_div_factorial_le (n := n) (by omega) m
      calc _ ≤ (Real.log n / n) ^ m * ((2 * n) ^ m / m.factorial / n) := by
            have : ((n : ℝ) + m) ^ m / m.factorial ≤ (2 * n) ^ m / m.factorial := by
              gcongr; linarith
            have := hch.trans this
            gcongr
        _ = 2 ^ m * ((Real.log n ^ m / m.factorial) / n) := by rw [div_pow, mul_pow]; field_simp
        _ ≤ 2 ^ m * (n / n) := by gcongr
        _ ≤ _ := by rw [div_self hn0.ne', mul_one]; gcongr; linarith
    · have hmn : (n : ℝ) ≤ m := by exact_mod_cast h.le
      have h1 : Real.log n / n ≤ 1 := by
        rw [div_le_one hn0]; linarith [Real.log_le_sub_one_of_pos hn0]
      have h2 : ((n + m - 1).choose m : ℝ) ≤ (2 * Real.exp 1) ^ m := by
        calc _ ≤ _ := hch
          _ ≤ (2 * m) ^ m / m.factorial := by gcongr; linarith
          _ = 2 ^ m * ((m : ℝ) ^ m / m.factorial) := by rw [mul_pow]; ring
          _ ≤ 2 ^ m * Real.exp 1 ^ m := by have := pow_div_factorial_le m; gcongr
          _ = _ := by rw [← mul_pow]
      calc _ ≤ 1 ^ m * ((2 * Real.exp 1) ^ m / 1) := by gcongr
        _ = _ := by simp
  have h := pow_mul_sidonConst_le_of_sq (n := n) (r := ε * √(Real.log n / n)) (A := 1)
    (b := √(2 * Real.exp 1) * ε) hm
    (by omega) (by positivity) zero_le_one (by positivity) (by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        one_pow, one_mul, mul_pow, mul_assoc, mul_comm ((2 * Real.exp 1) ^ m)]
      gcongr)
  refine h.trans (le_of_eq ?_)
  rw [mul_one]; congr 2
  rw [← mul_assoc, ← Real.sqrt_mul (by norm_num), ← mul_assoc, Real.sqrt_mul (by norm_num),
    Real.sqrt_mul_self (by norm_num)]

/-- **Theorem 2.** `K_n ≥ γ √(log n / n)` for an absolute constant `γ > 0`. -/
theorem theorem2 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → γ * √(Real.log n / n) ≤ bohrRadius n := by
  refine ⟨1 / (32 * √(Real.exp 1)), by positivity, fun n hn ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa using (isGreatest_bohrRadius le_rfl).1.1.le
  have hn2 : 2 ≤ n := by omega
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set ε := 1 / (32 * √(Real.exp 1)) with hε
  have hq : 2 * √(Real.exp 1) * ε = 1 / 16 := by rw [hε]; field_simp; norm_num
  have hb : ∀ m : ℕ, (ε * √(Real.log n / n)) ^ (m + 1) * sidonConst (m + 1) n ≤
      Real.exp 1 * (1 / 8) ^ (m + 1) := by
    intro m
    refine (pow_mul_sidonConst_le_of_two_le (by positivity) hn2 (by omega)).trans ?_
    rw [hq, mul_assoc]
    gcongr
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc _ ≤ (2 : ℝ) ^ (m + 1) * (1 / 16) ^ (m + 1) := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  have hg : HasSum (fun m : ℕ ↦ Real.exp 1 * (1 / 8 : ℝ) ^ (m + 1)) (Real.exp 1 * (1 / 7)) := by
    have := ((hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 8)).mul_left (Real.exp 1)
    convert this using 1
    · funext m; ring
    · norm_num
  have hs := Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _))
    hb hg.summable
  refine le_bohrRadius_of_tsum_le hn (by positivity) hs
    ((hs.tsum_le_tsum hb hg.summable).trans (hg.tsum_eq.le.trans ?_))
  linarith [Real.exp_one_lt_d9]

/-- For fixed `m`, `(c √(log n / n))^m S(m, n) → 0` as `n → ∞`. -/
private lemma tendsto_pow_mul_sidonConst_zero {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (c * √(Real.log (n : ℝ) / n)) ^ (m + 1) *
      sidonConst (m + 1) n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp 1 * √(Real.log (n : ℝ) ^ (m + 1) / n) *
      (m + 1 : ℕ) * (√2 * c) ^ (m + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ (m + 1) / n) atTop (𝓝 0) := by
      have := (Real.isLittleO_pow_log_id_atTop (n := m + 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using this
    have := (((h1.sqrt).const_mul (Real.exp 1)).mul_const ((m + 1 : ℕ) : ℝ)).mul_const
      ((√2 * c) ^ (m + 1))
    simpa using this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    exact mul_nonneg (by positivity) (sidonConst_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine pow_mul_sidonConst_le_of_sq (by omega) hn (by positivity) (by positivity) hc ?_
    have hD : ((n + (m + 1) - 1).choose (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
      rw [← Nat.multichoose_eq]
      exact_mod_cast Nat.multichoose_le_pow n (m + 1)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow]
    calc _ ≤ (c ^ 2) ^ (m + 1) * (Real.log n / n) ^ (m + 1) * ((n : ℝ) ^ (m + 1) / n) := by gcongr
      _ = _ := by rw [div_pow]; field_simp

/-- The estimate `b(n) ≥ 1/√2 + o(1)`, in the form: for every `c < 1/√2`,
`K_n ≥ c √(log n / n)` for `n` large. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ} (hc : c < 1 / √2) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  rcases le_or_gt c 0 with h0 | h0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.sqrt_nonneg _)).trans
      (isGreatest_bohrRadius hn).1.1.le
  have hq1 : √2 * c < 1 := by rwa [lt_div_iff₀' (by positivity)] at hc
  have hq0 : 0 ≤ √2 * c := by positivity
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * Real.exp 1 * Real.log n ≤ √n := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (c := 1 / (2 * Real.exp 1)) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn h1
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow,
      one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hn
    linarith
  have hterm := fun m ↦ tendsto_pow_mul_sidonConst_zero h0.le m
  have hsum : Summable fun m : ℕ ↦ Real.exp 1 * 2 * (m + 1 : ℕ) * (√2 * c) ^ (m + 1) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := √2 * c)
      (by rwa [Real.norm_of_nonneg hq0]))
    have := ((summable_nat_add_iff 1).2 this).mul_left (Real.exp 1 * 2)
    refine this.congr fun m ↦ ?_
    push_cast; ring
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ‖(c * √(Real.log (n : ℝ) / n)) ^ (m + 1) *
      sidonConst (m + 1) n‖ ≤ Real.exp 1 * 2 * (m + 1 : ℕ) * (√2 * c) ^ (m + 1) := by
    filter_upwards [hev1, eventually_ge_atTop 2] with n h1 h2 m
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sidonConst_nonneg _ _))]
    exact pow_mul_sidonConst_le h0.le h2 h1 (by omega)
  have hlim := tendsto_tsum_of_dominated_convergence hsum hterm hbound
  rw [tsum_zero] at hlim
  filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hbound,
    eventually_ge_atTop 2] with n h1 h2 hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact le_bohrRadius_of_tsum_le (by omega) (by positivity)
    (Summable.of_norm_bounded hsum h2) h1

/-- The estimate `b(n) ≥ 1/√2 + o(1)` for `b(n) = K_n / √(log n / n)`. -/
theorem exists_tendsto_zero_le_bohrRadius_div :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n → 1 / √2 + ε n ≤ bohrRadius n / √(Real.log n / n) := by
  refine ⟨fun n ↦ min 0 (bohrRadius n / √(Real.log n / n) - 1 / √2), ?_, fun n _ ↦ ?_⟩
  swap
  · dsimp only
    linarith [min_le_right 0 (bohrRadius n / √(Real.log n / n) - 1 / √2)]
  refine tendsto_order.2 ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ .of_forall fun n ↦
    (min_le_left _ _).trans_lt hδ⟩
  filter_upwards [eventually_mul_sqrt_le_bohrRadius (c := 1 / √2 + δ / 2) (by linarith),
    eventually_ge_atTop 2] with n h hn
  have hpos : 0 < √(Real.log n / n) := by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [← le_div_iff₀ hpos] at h
  exact lt_min hδ (by linarith)

end BohnenblustHille
