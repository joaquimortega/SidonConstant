/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.MainTheorem
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
public import TauCeti.Data.Nat.Choose.Bounds
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# The Bohr radius of the polydisc: lower estimates

Section 4 of the paper: the lemma of F. Wiener (Lemma 3), the set of the radii in the definition of
the Bohr radius `K_n`, the criterion `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2`, the estimates `K_n ≤ 1/3` and
`K_n ≥ (1/3) √(1/n)` (the left inequality in (9)), and the relation between `K_n` and the
unconditional basis constants. Theorem 2 and the estimate `b(n) ≥ 1/√2 + o(1)` are in
`BohrRadiusLower.lean`.
-/

open MvPolynomial Finset Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-! ### Wiener's lemma -/

/-- Along the line through `z`, `P` is the sum of its homogeneous components. -/
private lemma eval_const_mul {σ : Type*} (P : MvPolynomial σ ℂ) (z : σ → ℂ) (μ : ℂ) :
    eval (fun i ↦ μ * z i) P =
      ∑ j ∈ range (P.totalDegree + 1), μ ^ j * eval z (homogeneousComponent j P) := by
  have h : ∀ j, eval (fun i ↦ μ * z i) (homogeneousComponent j P) =
      μ ^ j * eval z (homogeneousComponent j P) := fun j ↦
    (homogeneousComponent_isHomogeneous j P).eval₂_smul (RingHom.id ℂ) μ z
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact sum_congr rfl fun j _ ↦ h j

/-- Schwarz–Pick at the origin, for a polynomial bounded by `1` on the closed unit disc. -/
private lemma norm_coeff_one_le {G : Polynomial ℂ} (hG : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖G.eval u‖ ≤ 1) :
    ‖G.coeff 1‖ ≤ 1 - ‖G.coeff 0‖ ^ 2 := by
  have h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * ‖G.coeff 1‖ ≤ 1 - (t * ‖G.coeff 0‖) ^ 2 := by
    intro t ht
    set f : ℂ → ℂ := fun u ↦ t * G.eval u with hf
    have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := by
      intro u hu
      rw [mem_ball_zero_iff] at hu ⊢
      rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le (hG u hu.le)).trans_lt ht.2
    have hd : Differentiable ℂ f := G.differentiable.const_mul _
    have h0 : f 0 = t * G.coeff 0 := by rw [hf, G.coeff_zero_eq_eval_zero]
    have h1 : deriv f 0 = t * G.coeff 1 := by
      rw [hf, deriv_const_mul _ G.differentiableAt, G.deriv, ← G.derivative.coeff_zero_eq_eval_zero,
        G.coeff_derivative]
      simp
    have key := TauCeti.norm_deriv_div_one_sub_norm_sq_le hd.differentiableOn hmaps
      (Metric.mem_ball_self one_pos)
    have hlt : ‖f 0‖ < 1 := by simpa using hmaps (Metric.mem_ball_self one_pos)
    have hpos : 0 < 1 - ‖f 0‖ ^ 2 := by
      have := pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
      linarith
    rw [norm_zero, div_le_iff₀ hpos, h0, h1] at key
    simpa [abs_of_pos ht.1] using key
  have hl : Tendsto (fun t : ℝ ↦ t * ‖G.coeff 1‖) (𝓝[<] 1) (𝓝 (1 * ‖G.coeff 1‖)) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ ↦ 1 - (t * ‖G.coeff 0‖) ^ 2) (𝓝[<] 1)
      (𝓝 (1 - (1 * ‖G.coeff 0‖) ^ 2)) :=
    ((continuous_const.sub ((continuous_id.mul continuous_const).pow 2)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using h t ht)
  simpa using this

/-- **Lemma 3** (F. Wiener). If `‖P‖_∞ ≤ 1` and `P = ∑ P_m` is the expansion in homogeneous
polynomials, then `‖P_m‖_∞ ≤ 1 - |P_0|²` for every `m > 0`. -/
theorem wiener {σ : Type*} {P : MvPolynomial σ ℂ} (hP : supNorm P ≤ 1) {m : ℕ}
    (hm : 0 < m) : supNorm (homogeneousComponent m P) ≤ 1 - ‖P.coeff 0‖ ^ 2 := by
  refine supNorm_le_of_forall_torus _ fun z hz ↦ ?_
  set D := P.totalDegree with hD
  set c : ℕ → ℂ := fun j ↦ eval z (homogeneousComponent j P) with hc
  set G : Polynomial ℂ :=
    ∑ j ∈ range (D + 1) with m ∣ j, Polynomial.C (c j) * Polynomial.X ^ (j / m) with hGdef
  have hcoeff : ∀ k, G.coeff k = c (k * m) := by
    intro k
    have h1 : ∀ j ∈ (range (D + 1)).filter (m ∣ ·),
        (Polynomial.C (c j) * Polynomial.X ^ (j / m)).coeff k =
          if k * m = j then c j else 0 := by
      intro j hj
      rw [Polynomial.coeff_C_mul_X_pow]
      refine if_congr ?_ rfl rfl
      rw [mem_filter] at hj
      rw [eq_comm (a := k), Nat.div_eq_iff_eq_mul_left hm hj.2, eq_comm]
    rw [hGdef, Polynomial.finsetSum_coeff, sum_congr rfl h1, sum_ite_eq]
    split_ifs with h
    · rfl
    · have hlt : D < k * m := by
        simpa only [mem_filter, mem_range, dvd_mul_left, and_true, Nat.lt_succ_iff, not_le]
          using h
      rw [hc]
      simp only [homogeneousComponent_eq_zero _ _ hlt, map_zero]
  have hG : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖G.eval u‖ ≤ 1 := by
    intro u hu
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u hm
    have hl : ‖l‖ ≤ 1 := by
      rw [norm_pow] at hu
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 hu
    have hω := Complex.isPrimitiveRoot_exp m hm.ne'
    set ω := Complex.exp (2 * Real.pi * Complex.I / m)
    have havg : ∑ t ∈ range m, eval (fun i ↦ ω ^ t * l * z i) P = m * G.eval (l ^ m) := by
      simp only [eval_const_mul P z, mul_pow, ← hD]
      rw [sum_comm, hGdef, Polynomial.eval_finsetSum, mul_sum, sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul, ← sum_mul, sum_congr rfl fun t _ ↦ pow_right_comm ω t j,
        hω.sum_range_pow_pow_eq]
      split_ifs with h
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          ← pow_mul, Nat.mul_div_cancel' h]
        simp only [hc]
        ring
      · simp only [zero_mul]
    have hb : ∀ t ∈ range m, ‖eval (fun i ↦ ω ^ t * l * z i) P‖ ≤ 1 := by
      intro t _
      refine (norm_eval_le_supNorm P fun i ↦ ?_).trans hP
      rwa [norm_mul, norm_mul, norm_pow, hω.norm'_eq_one hm.ne', one_pow, one_mul, hz, mul_one]
    have h := (norm_sum_le _ _).trans (sum_le_sum hb)
    rw [havg, norm_mul, Complex.norm_natCast, sum_const, card_range, nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast hm)
  have h := norm_coeff_one_le hG
  rw [hcoeff, hcoeff, one_mul, zero_mul] at h
  simpa only [hc, homogeneousComponent_zero, eval_C] using h

/-! ### The set of the radii of the definition -/

/-- The set of the radii `r` of the definition of `K_n`. -/
private def bohrSet (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∀ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ,
    (∀ i, ‖z i‖ < r) → ∑ α ∈ P.support, ‖P.coeff α * ∏ i, z i ^ α i‖ ≤ supNorm P}

private lemma norm_mul_prod_pow_le {n : ℕ} {α : Fin n →₀ ℕ} {z : Fin n → ℂ} {r : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ r) (c : ℂ) :
    ‖c * ∏ i, z i ^ α i‖ ≤ ‖c‖ * r ^ α.degree := by
  rw [norm_mul, norm_prod, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

/-- `r > 0` belongs to the set if and only if `∑ |a_α| r^{|α|} ≤ ‖P‖_∞`. -/
private lemma mem_bohrSet_iff {n : ℕ} {r : ℝ} (hr : 0 < r) : r ∈ bohrSet n ↔
    ∀ P : MvPolynomial (Fin n) ℂ, ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ α.degree ≤ supNorm P := by
  refine ⟨fun h P ↦ ?_, fun h ↦ ⟨hr, fun P z hz ↦
    (sum_le_sum fun α _ ↦ norm_mul_prod_pow_le (fun i ↦ (hz i).le) _).trans (h P)⟩⟩
  have hc : Continuous fun s : ℝ ↦ ∑ α ∈ P.support, ‖P.coeff α‖ * s ^ α.degree := by fun_prop
  refine le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r))) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  refine le_trans (le_of_eq (sum_congr rfl fun α _ ↦ ?_)) (h.2 P (fun _ ↦ (s : ℂ)) fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2)
  rw [norm_mul, norm_prod, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  simp [abs_of_pos hs.1]

private lemma le_one_of_mem_bohrSet {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (h : r ∈ bohrSet n) : r ≤ 1 := by
  have h1 := (mem_bohrSet_iff h.1).1 h (X ⟨0, hn⟩)
  rw [support_X, sum_singleton, coeff_X, ite_eq_left rfl, norm_one, one_mul,
    Finsupp.degree_single, pow_one] at h1
  refine h1.trans (supNorm_le_of_forall_torus _ fun z hz ↦ ?_)
  rw [eval_X]; exact (hz _).le

/-- Bohr's criterion for `‖P‖_∞ ≤ 1`: Wiener's lemma and `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2`. -/
private lemma sum_norm_coeff_mul_pow_le_one_of_tsum_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hs : Summable fun m : ℕ ↦ r ^ (m + 1) * sidonConst (m + 1) n)
    (h : ∑' m : ℕ, r ^ (m + 1) * sidonConst (m + 1) n ≤ 1 / 2)
    {P : MvPolynomial (Fin n) ℂ} (hP : supNorm P ≤ 1) :
    ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ α.degree ≤ 1 := by
  set a := ‖P.coeff 0‖ with ha
  have ha1 : a ≤ 1 := (norm_coeff_le_supNorm P 0).trans hP
  have ha0 : 0 ≤ a := norm_nonneg _
  set D := P.totalDegree
  have hdeg : ∀ α ∈ P.support, α.degree ∈ range (D + 1) := fun α hα ↦ by
    rw [mem_range, Nat.lt_succ_iff]
    have := le_totalDegree hα
    simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using this
  rw [← sum_fiberwise_of_maps_to hdeg, sum_range_succ']
  have h0 : ∑ α ∈ P.support with α.degree = 0, ‖P.coeff α‖ * r ^ α.degree ≤ a := by
    calc _ ≤ ∑ α ∈ ({0} : Finset (Fin n →₀ ℕ)), ‖P.coeff α‖ * r ^ α.degree :=
          sum_le_sum_of_subset_of_nonneg (fun α hα ↦ by
            rw [mem_filter, Finsupp.degree_eq_zero_iff] at hα; simp [hα.2])
            fun _ _ _ ↦ by positivity
      _ = a := by simp [ha]
  have h1 : ∀ k, ∑ α ∈ P.support with α.degree = k + 1, ‖P.coeff α‖ * r ^ α.degree ≤
      (r ^ (k + 1) * sidonConst (k + 1) n) * (1 - a ^ 2) := by
    intro k
    have hw := wiener hP (Nat.succ_pos k)
    have hS := coeffSum_le_sidonConst_mul (homogeneousComponent_isHomogeneous (k + 1) P)
    have e : ∑ α ∈ P.support with α.degree = k + 1, ‖P.coeff α‖ * r ^ α.degree =
        r ^ (k + 1) * coeffSum (homogeneousComponent (k + 1) P) := by
      rw [coeffSum, support_homogeneousComponent, mul_sum]
      refine sum_congr rfl fun α hα ↦ ?_
      rw [mem_filter] at hα
      rw [coeff_homogeneousComponent, ite_eq_left hα.2, hα.2, mul_comm]
    rw [e, mul_assoc]
    gcongr
    exact hS.trans (mul_le_mul_of_nonneg_left hw (sidonConst_nonneg _ _))
  have h2 : ∑ k ∈ range D, ∑ α ∈ P.support with α.degree = k + 1, ‖P.coeff α‖ * r ^ α.degree ≤
      1 / 2 * (1 - a ^ 2) := by
    refine (sum_le_sum fun k _ ↦ h1 k).trans ?_
    rw [← sum_mul]
    have h3 : 0 ≤ 1 - a ^ 2 := by nlinarith
    gcongr
    exact (hs.sum_le_tsum _ fun k _ ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _)).trans h
  nlinarith [sq_nonneg (1 - a)]

/-- Bohr's criterion: if `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2`, then `r` belongs to the set. -/
private lemma mem_bohrSet_of_tsum_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hs : Summable fun m : ℕ ↦ r ^ (m + 1) * sidonConst (m + 1) n)
    (h : ∑' m : ℕ, r ^ (m + 1) * sidonConst (m + 1) n ≤ 1 / 2) : r ∈ bohrSet n := by
  rw [mem_bohrSet_iff hr]
  intro P
  rcases eq_or_ne P 0 with rfl | hP
  · simpa using supNorm_nonneg _
  have hN : 0 < supNorm P := lt_of_le_of_ne (supNorm_nonneg P)
    fun h ↦ hP ((supNorm_eq_zero_iff P).1 h.symm)
  set c : ℂ := (((supNorm P)⁻¹ : ℝ) : ℂ) with hcdef
  have hc : c ≠ 0 := by simp [hcdef, hN.ne']
  have hcn : ‖c‖ = (supNorm P)⁻¹ := by
    rw [hcdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := sum_norm_coeff_mul_pow_le_one_of_tsum_le hr hs h (P := C c * P)
    (supNorm_le_of_forall_torus _ fun z hz ↦ by
    rw [map_mul, eval_C, norm_mul, hcn, inv_mul_le_iff₀ hN, mul_one]
    exact norm_eval_le_supNorm P fun i ↦ (hz i).le)
  have hsupp : (C c * P).support = P.support := by
    ext α; simp [mem_support_iff, coeff_C_mul, hc]
  rw [hsupp] at h1
  simp only [coeff_C_mul, norm_mul, hcn, mul_assoc] at h1
  rw [← mul_sum, inv_mul_le_iff₀ hN, mul_one] at h1
  exact h1

/-- `S(m, n) ≤ n^{m/2}`. -/
private lemma sidonConst_le_sqrt_pow (m n : ℕ) : sidonConst m n ≤ √(n : ℝ) ^ m := by
  refine (sidonConst_le_sqrt_choose _ _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity), ← Nat.multichoose_eq]
  exact_mod_cast Nat.multichoose_le_pow n m

private lemma hasSum_one_third_pow : HasSum (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (m + 1)) (1 / 2) := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 3)
  convert this using 1
  · funext m
    ring
  · norm_num

/-- A term-wise bound `r^m S(m, n) ≤ 3^{-m}` puts `r` in the set. -/
private lemma mem_bohrSet_of_le_pow {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ m : ℕ, r ^ (m + 1) * sidonConst (m + 1) n ≤ (1 / 3) ^ (m + 1)) : r ∈ bohrSet n := by
  have hs := Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _))
    hb hasSum_one_third_pow.summable
  exact mem_bohrSet_of_tsum_le hr hs
    ((hs.tsum_le_tsum hb hasSum_one_third_pow.summable).trans hasSum_one_third_pow.tsum_eq.le)

/-- The left inequality in (9), before the supremum. -/
private lemma one_third_mul_sqrt_mem_bohrSet {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 * √(1 / n) ∈ bohrSet n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine mem_bohrSet_of_le_pow (by positivity) fun m ↦ ?_
  have h1 := sidonConst_le_sqrt_pow (m + 1) n
  calc _ ≤ (1 / 3 * √(1 / n : ℝ)) ^ (m + 1) * √(n : ℝ) ^ (m + 1) := by gcongr
    _ = _ := by
      rw [← mul_pow, mul_assoc, ← Real.sqrt_mul (by positivity), one_div_mul_cancel hn0.ne',
        Real.sqrt_one, mul_one]

/-- The supremum in the definition of `K_n` is attained: `K_n` is the largest `r > 0` with the
property of the definition. -/
theorem isGreatest_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {r : ℝ | 0 < r ∧ ∀ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ,
      (∀ i, ‖z i‖ < r) → ∑ α ∈ P.support, ‖P.coeff α * ∏ i, z i ^ α i‖ ≤ supNorm P}
      (bohrRadius n) := by
  change IsGreatest (bohrSet n) (bohrRadius n)
  have hb : BddAbove (bohrSet n) := ⟨1, fun r h ↦ le_one_of_mem_bohrSet hn h⟩
  have h3 := one_third_mul_sqrt_mem_bohrSet hn
  have hpos : 0 < bohrRadius n := lt_of_lt_of_le h3.1 (le_csSup hb h3)
  refine ⟨⟨hpos, fun P z hz ↦ ?_⟩, fun r h ↦ le_csSup hb h⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖z i‖
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup ⟨_, h3⟩ (hz i)
  exact hr.2 P z fun j ↦ (hi j).trans_lt hlt

/-- The definition of `K_n` in terms of the homogeneous components: for `0 < r ≤ K_n`,
`∑ |a_α| r^{|α|} ≤ ‖P‖_∞`. -/
theorem sum_norm_coeff_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrK : r ≤ bohrRadius n) (P : MvPolynomial (Fin n) ℂ) :
    ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ α.degree ≤ supNorm P := by
  have hK := (isGreatest_bohrRadius hn).1
  refine le_trans ?_ ((mem_bohrSet_iff hK.1).1 hK P)
  gcongr

/-- If `∑_{m ≥ 1} r^m S(m, n) ≤ 1/2`, then `r ≤ K_n`. -/
theorem le_bohrRadius_of_tsum_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hs : Summable fun m : ℕ ↦ r ^ (m + 1) * sidonConst (m + 1) n)
    (h : ∑' m : ℕ, r ^ (m + 1) * sidonConst (m + 1) n ≤ 1 / 2) : r ≤ bohrRadius n :=
  (isGreatest_bohrRadius hn).2 (mem_bohrSet_of_tsum_le hr hs h)

/-! ### The upper estimate `K_n ≤ 1/3` -/

/-- `∑ |a_α| r^{|α|}` for a polynomial in the single variable `z_i`. -/
private lemma sum_norm_coeff_mul_pow_single {σ : Type*} (i : σ) (c : ℕ → ℂ)
    (r : ℝ) (M : ℕ) :
    ∑ α ∈ (∑ k ∈ range M, monomial (Finsupp.single i k) (c k)).support,
        ‖(∑ k ∈ range M, monomial (Finsupp.single i k) (c k)).coeff α‖ * r ^ α.degree =
      ∑ k ∈ range M, ‖c k‖ * r ^ k := by
  classical
  set T := ∑ k ∈ range M, monomial (Finsupp.single i k) (c k) with hT
  have hinj : Function.Injective (Finsupp.single i : ℕ → σ →₀ ℕ) := Finsupp.single_injective i
  have hco : ∀ k ∈ range M, T.coeff (Finsupp.single i k) = c k := by
    intro k hk
    simp only [hT, coeff_sum, coeff_monomial, hinj.eq_iff, sum_ite_eq', hk, ite_true]
  have hsub : T.support ⊆ (range M).image (Finsupp.single i) := by
    refine support_sum.trans fun α hα ↦ ?_
    obtain ⟨k, hk, h⟩ := mem_biUnion.1 hα
    exact mem_image.2 ⟨k, hk, (mem_singleton.1 (support_monomial_subset h)).symm⟩
  rw [sum_subset hsub fun α _ h ↦ by rw [notMem_support_iff.1 h, norm_zero, zero_mul],
    sum_image hinj.injOn]
  exact sum_congr rfl fun k hk ↦ by rw [hco k hk, Finsupp.degree_single]

private lemma norm_one_sub_ofReal_sq {a : ℝ} (ha : 0 ≤ 1 - a ^ 2) :
    ‖1 - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg ha]

/-- The partial sums of the Taylor series of the Möbius map `(a - w) / (1 - a w)` on the circle. -/
private lemma norm_moebius_partialSum_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ}
    (hw : ‖w‖ = 1) (M : ℕ) :
    ‖(a : ℂ) - (1 - (a : ℂ) ^ 2) * ∑ k ∈ range M, (a : ℂ) ^ k * w ^ (k + 1)‖ ≤
      1 + (1 + a) * a ^ M := by
  have haw : ‖(a : ℂ) * w‖ = a := by
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0]
  have hden : 1 - a ≤ ‖1 - (a : ℂ) * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * w)
    rwa [norm_one, haw] at this
  have hne : 1 - (a : ℂ) * w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by linarith) hden)
  have hmoeb : ‖(a : ℂ) - w‖ = ‖1 - (a : ℂ) * w‖ := by
    have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply] at h1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (1 - a ^ 2) * h1
  have hsum : ∑ k ∈ range M, (a : ℂ) ^ k * w ^ (k + 1) =
      w * ((1 - ((a : ℂ) * w) ^ M) / (1 - a * w)) := by
    have h1 : ∑ k ∈ range M, ((a : ℂ) * w) ^ k = (1 - ((a : ℂ) * w) ^ M) / (1 - a * w) := by
      rw [eq_div_iff hne, geom_sum_mul_neg]
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have heq : (a : ℂ) - (1 - (a : ℂ) ^ 2) * ∑ k ∈ range M, (a : ℂ) ^ k * w ^ (k + 1) =
      (a - w) / (1 - a * w) + (1 - (a : ℂ) ^ 2) * w * (a * w) ^ M / (1 - a * w) := by
    rw [hsum]
    field_simp
    ring
  have hsq : ‖1 - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := norm_one_sub_ofReal_sq (by nlinarith)
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, hmoeb, div_self (norm_ne_zero_iff.2 hne)]
  · rw [norm_div, norm_mul, norm_mul, norm_pow, haw, hw, hsq, mul_one,
      div_le_iff₀ (norm_pos_iff.2 hne)]
    calc (1 - a ^ 2) * a ^ M = (1 + a) * a ^ M * (1 - a) := by ring
      _ ≤ _ := by gcongr

/-- Bohr's inequality with `r ≤ K_n` for the partial sums of the Möbius map `(a - z_1)/(1 - a z_1)`,
`0 < a < 1`. -/
private lemma add_mul_sum_pow_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrK : r ≤ bohrRadius n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (M : ℕ) :
    a + (1 - a ^ 2) * r * ∑ k ∈ range M, (a * r) ^ k ≤ 1 + (1 + a) * a ^ M := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  let c : ℕ → ℂ := fun k ↦ if k = 0 then (a : ℂ) else -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (k - 1))
  have h1 := sum_norm_coeff_mul_pow_le hn hr hrK
    (∑ k ∈ range (M + 1), monomial (Finsupp.single (⟨0, hn⟩ : Fin n) k) (c k))
  rw [sum_norm_coeff_mul_pow_single] at h1
  have h2 : ∑ k ∈ range (M + 1), ‖c k‖ * r ^ k =
      a + (1 - a ^ 2) * r * ∑ k ∈ range M, (a * r) ^ k := by
    have h3 := norm_one_sub_ofReal_sq ha2
    rw [sum_range_succ', add_comm, mul_sum]
    congr 1
    · simp [c, abs_of_pos ha.1]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [c, Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right, norm_neg, norm_mul,
      norm_pow, h3, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
    ring
  rw [h2] at h1
  refine h1.trans (supNorm_le_of_forall_torus _ fun z hz ↦ ?_)
  have h4 : eval z (∑ k ∈ range (M + 1),
        monomial (Finsupp.single (⟨0, hn⟩ : Fin n) k) (c k)) =
      (a : ℂ) - (1 - (a : ℂ) ^ 2) *
        ∑ k ∈ range M, (a : ℂ) ^ k * z ⟨0, hn⟩ ^ (k + 1) := by
    simp only [map_sum, eval_monomial, pow_zero, Finsupp.prod_single_index]
    rw [sum_range_succ', add_comm, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp [c]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [c, Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right]
    ring
  rw [h4]
  exact norm_moebius_partialSum_le ha.1.le ha.2 (hz _) M

/-- `K_n ≤ 1/3`. -/
theorem bohrRadius_le_one_third {n : ℕ} (hn : 1 ≤ n) : bohrRadius n ≤ 1 / 3 := by
  have hK0 : 0 < bohrRadius n := (isGreatest_bohrRadius hn).1.1
  have hK1 : bohrRadius n ≤ 1 := le_one_of_mem_bohrSet hn (isGreatest_bohrRadius hn).1
  set r := bohrRadius n with hr
  have key : ∀ a ∈ Set.Ioo (0 : ℝ) 1, r * (1 + 2 * a) ≤ 1 := by
    intro a ha
    have har : a * r < 1 := (mul_le_of_le_one_right ha.1.le hK1).trans_lt ha.2
    have har0 : 0 ≤ a * r := mul_nonneg ha.1.le hK0.le
    have hM := add_mul_sum_pow_le hn hK0 hr.le ha
    have hl : Tendsto (fun M ↦ a + (1 - a ^ 2) * r * ∑ k ∈ range M, (a * r) ^ k) atTop
        (𝓝 (a + (1 - a ^ 2) * r * (1 - a * r)⁻¹)) :=
      ((hasSum_geometric_of_lt_one har0 har).tendsto_sum_nat.const_mul _).const_add _
    have hrt : Tendsto (fun M : ℕ ↦ 1 + (1 + a) * a ^ M) atTop (𝓝 (1 + (1 + a) * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2).const_mul _).const_add _
    have h := le_of_tendsto_of_tendsto' hl hrt hM
    have hpos : 0 < 1 - a * r := by linarith
    rw [mul_zero, add_zero, ← le_sub_iff_add_le', ← div_eq_mul_inv, div_le_iff₀ hpos] at h
    have h' : (1 + a) * r ≤ 1 - a * r :=
      le_of_mul_le_mul_left (by linear_combination h) (sub_pos.2 ha.2)
    linear_combination h'
  have hl : Tendsto (fun a : ℝ ↦ r * (1 + 2 * a)) (𝓝[<] 1) (𝓝 (r * (1 + 2 * 1))) :=
    ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).tendsto
      1).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hl (by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with a ha using key a ha)
  linarith

/-- The left inequality in (9), of Boas and Khavinson: `K_n ≥ (1/3) √(1/n)`. -/
theorem one_third_mul_sqrt_le_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 * √(1 / n) ≤ bohrRadius n :=
  (isGreatest_bohrRadius hn).2 (one_third_mul_sqrt_mem_bohrSet hn)

/-- The theorem of M. Riesz, I. Schur and F. Wiener: the classical Bohr radius is `1/3`. -/
theorem bohrRadius_one : bohrRadius 1 = 1 / 3 := by
  refine le_antisymm (bohrRadius_le_one_third le_rfl) ?_
  simpa using one_third_mul_sqrt_le_bohrRadius le_rfl

/-! ### The unconditional basis constants -/

private lemma bddAbove_range_unconditionalConst_rpow {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (Set.range fun m : ℕ ↦
      unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))) := by
  refine ⟨√n, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [← sidonConst_eq_unconditionalConst hn]
  calc _ ≤ (√(n : ℝ) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) :=
        Real.rpow_le_rpow (sidonConst_nonneg _ _) (sidonConst_le_sqrt_pow _ _) (by positivity)
    _ = √n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        push_cast; rw [mul_one_div_cancel (by positivity), Real.rpow_one]

/-- The relation between the Bohr radius and the unconditional basis constants `C_m` of the
monomials of degree `m`, lower estimate: `K_n ≥ 1 / (3 sup_m C_m^{1/m})`. -/
theorem one_div_three_mul_iSup_le_bohrRadius {n : ℕ} (hn : 1 ≤ n) :
    1 / (3 * ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))) ≤ bohrRadius n := by
  set s := ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))
  have h1 : ∀ m : ℕ, sidonConst (m + 1) n ≤ s ^ (m + 1) := fun m ↦ by
    have h := le_ciSup (bddAbove_range_unconditionalConst_rpow hn) m
    rw [← sidonConst_eq_unconditionalConst hn] at h
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (sidonConst_nonneg _ _) _) h (m + 1)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (sidonConst_nonneg _ _), Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity), Real.rpow_one] at h2
  have hs1 : 1 ≤ s := by
    have := (one_le_sidonConst hn 1).trans (h1 0)
    simpa using this
  refine (isGreatest_bohrRadius hn).2 (mem_bohrSet_of_le_pow (by positivity) fun m ↦ ?_)
  calc _ ≤ (1 / (3 * s)) ^ (m + 1) * s ^ (m + 1) := by
        have := h1 m
        gcongr
    _ = _ := by
      rw [← mul_pow]
      congr 1
      field_simp

/-- The relation between the Bohr radius and the unconditional basis constants `C_m` of the
monomials of degree `m`, upper estimate: `K_n ≤ min(1/3, 1 / sup_m C_m^{1/m})`. -/
theorem bohrRadius_le_min_one_div_iSup {n : ℕ} (hn : 1 ≤ n) :
    bohrRadius n ≤
      min (1 / 3) (1 / ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1))) := by
  refine le_min (bohrRadius_le_one_third hn) ?_
  have hK := (isGreatest_bohrRadius hn).1
  have hK0 : 0 < bohrRadius n := hK.1
  have h1 : ∀ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1)) ≤ (bohrRadius n)⁻¹ := by
    intro m
    rw [← sidonConst_eq_unconditionalConst hn]
    have h : sidonConst (m + 1) n ≤ (bohrRadius n)⁻¹ ^ (m + 1) := by
      refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by positivity, fun P hP ↦ ?_⟩
      have h2 := (mem_bohrSet_iff hK0).1 hK P
      have e : ∑ α ∈ P.support, ‖P.coeff α‖ * bohrRadius n ^ α.degree =
          coeffSum P * bohrRadius n ^ (m + 1) := by
        rw [coeffSum, sum_mul]
        refine sum_congr rfl fun α hα ↦ ?_
        rw [show α.degree = m + 1 from (hP.degree_eq_sum_deg_support hα).symm]
      rw [e, ← le_div_iff₀ (by positivity)] at h2
      rw [inv_pow, inv_mul_eq_div]; exact h2
    calc _ ≤ ((bohrRadius n)⁻¹ ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) :=
          Real.rpow_le_rpow (sidonConst_nonneg _ _) h (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have h2 := ciSup_le h1
  have hpos : 0 < ⨆ m : ℕ, unconditionalConst (m + 1) n ^ (1 / ((m : ℝ) + 1)) := by
    refine lt_of_lt_of_le ?_ (le_ciSup (bddAbove_range_unconditionalConst_rpow hn) 0)
    rw [← sidonConst_eq_unconditionalConst hn]
    exact Real.rpow_pos_of_pos (by linarith [one_le_sidonConst hn (0 + 1)]) _
  rw [le_div_iff₀ hpos]
  calc _ ≤ bohrRadius n * (bohrRadius n)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hK0.ne'

end BohnenblustHille
