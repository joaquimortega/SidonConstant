/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs

/-!
# Hypercontractivity of the Rademacher chaos

**Theorem 3** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `(𝔼|X|²)^{1/2} ≤ e^m 𝔼|X|` for a homogeneous chaos
`X` of order `m` with complex coefficients (`hypercontractivity`). The paper quotes it from
de la Peña and Giné, *Decoupling*, Theorem 3.2.2, and Bonami.

The proof is the logarithmic Sobolev inequality of Gross on the discrete cube `{±1}^n`,
`Ent(f²) ≤ 2 𝓔(f, f)` (`logSobolev_cube`), obtained from the two-point inequality
(`two_point_logSobolev`) by induction on `n`. It is applied to `f = |X|`, for which
`𝓔(f, f) ≤ m 𝔼|X|²` by orthogonality, and the inequality `log t ≤ t - 1` gives the constant
`e^m` (`hypercontractivity_cube`). Independent random signs have the uniform law on the cube.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public noncomputable section

namespace SidonConstant

/-- The average over `{±1}^(n+1)` is the average, over the first sign, of the averages over the
other signs. -/
private theorem expect_cube_succ {n : ℕ} (F : (Fin (n + 1) → ℤˣ) → ℝ) :
    𝔼 ε, F ε = ((𝔼 η, F (Fin.cons 1 η)) + 𝔼 η, F (Fin.cons (-1) η)) / 2 := by
  have h : 𝔼 ε, F ε = 𝔼 p : ℤˣ × (Fin n → ℤˣ), F (Fin.cons p.1 p.2) :=
    (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ ℤˣ) _ _ fun _ ↦ rfl).symm
  rw [h, ← Finset.univ_product_univ, Finset.expect_product, UnitsInt.univ,
    Finset.expect_eq_sum_div_card, Finset.sum_pair (by decide), Finset.card_pair (by decide),
    Nat.cast_ofNat]

/-- Changing the sign of the coordinate `i` changes the sign of `∏_{j ∈ s} ε_j` iff `i ∈ s`. -/
private theorem prod_sign_flip {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε : ι → ℤˣ) (i : ι) :
    ∏ j ∈ s, (((Function.update ε i (-ε i) j : ℤ) : ℝ) : ℂ) =
      (if i ∈ s then -1 else 1) * ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ) := by
  have h : ∀ j, (((Function.update ε i (-ε i) j : ℤ) : ℝ) : ℂ) =
      (if j = i then -1 else 1) * (((ε j : ℤ) : ℝ) : ℂ) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq']

/-- The monomials `ε^s` are orthonormal on the cube. -/
private theorem expect_prod_signs_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    𝔼 ε : ι → ℤˣ, (∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)) * ∏ j ∈ t, (((ε j : ℤ) : ℝ) : ℂ) =
      if s = t then 1 else 0 := by
  split_ifs with hst
  · subst hst
    have h : ∀ ε : ι → ℤˣ, (∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)) *
        ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ) = 1 := by
      intro ε
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
    simp only [h, Fintype.expect_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := not_forall.1 fun h ↦ hst (Finset.ext h)
    have hinv : Function.Involutive fun ε : ι → ℤˣ ↦ Function.update ε i (-ε i) := by
      intro ε
      simp
    set F : (ι → ℤˣ) → ℂ := fun ε ↦
      (∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)) * ∏ j ∈ t, (((ε j : ℤ) : ℝ) : ℂ) with hF
    have hneg : ∀ ε, F (Function.update ε i (-ε i)) = -F ε := by
      intro ε
      simp only [hF, prod_sign_flip]
      by_cases his : i ∈ s
      · have hit : i ∉ t := fun h ↦ hi (iff_of_true his h)
        simp [his, hit]
      · have hit : i ∈ t := by_contra fun h ↦ hi (iff_of_false his h)
        simp [his, hit]
    have h : 𝔼 ε, F ε = -𝔼 ε, F ε := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv hinv.toPerm _ _ fun ε ↦ by
        rw [Function.Involutive.coe_toPerm, hneg, neg_neg]
    exact self_eq_neg.1 h

/-- Orthogonality of the monomials `ε^s`: the Parseval identity on the cube. -/
private theorem expect_norm_sum_signs_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (Finset ι)) (y : Finset ι → ℂ) :
    𝔼 ε : ι → ℤˣ, ‖∑ s ∈ S, y s * ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)‖ ^ 2 =
      ∑ s ∈ S, ‖y s‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hconj : ∀ (ε : ι → ℤˣ) (s : Finset ι),
      starRingEnd ℂ (∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)) = ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ) := by
    intro ε s
    simp only [map_prod, Complex.conj_ofReal]
  rw [← Complex.coe_algebraMap, map_expect, map_sum]
  simp only [Complex.coe_algebraMap, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul,
    hconj, Finset.sum_mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have h : ∀ t : Finset ι, 𝔼 ε : ι → ℤˣ, (y s * ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)) *
      (starRingEnd ℂ (y t) * ∏ j ∈ t, (((ε j : ℤ) : ℝ) : ℂ)) =
        if s = t then y s * starRingEnd ℂ (y t) else 0 := by
    intro t
    rw [Finset.expect_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _, ← Finset.mul_expect,
      expect_prod_signs_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun t _ ↦ h t, Finset.sum_ite_eq, ite_eq_left hs]

/-- Orthogonality of the Rademacher chaos on the cube: `𝔼 |X|² = ∑_s |x_s|²`. -/
theorem expect_norm_chaos_sq {n : ℕ} (m : ℕ) (x : Finset (Fin n) → ℂ) :
    𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun i ↦ ((ε i : ℤ) : ℝ)‖ ^ 2 =
      ∑ s ∈ Finset.univ.powersetCard m, ‖x s‖ ^ 2 :=
  expect_norm_sum_signs_sq _ x

/-- The integral of a function of independent signs is its average over the discrete cube. -/
private theorem integral_eq_expect_signs {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ}
    (hε : ∀ i, AEMeasurable (ε i) μ) (hind : iIndepFun ε μ) (h1 : ∀ i, μ {ω | ε i ω = 1} = 1 / 2)
    (h2 : ∀ i, μ {ω | ε i ω = -1} = 1 / 2) (F : (ι → ℝ) → ℝ) :
    ∫ ω, F (fun i ↦ ε i ω) ∂μ = 𝔼 δ : ι → ℤˣ, F fun i ↦ ((δ i : ℤ) : ℝ) := by
  set E : (ι → ℤˣ) → Set Ω := fun δ ↦ ⋂ i, ε i ⁻¹' {((δ i : ℤ) : ℝ)} with hE
  have hEm : ∀ δ, NullMeasurableSet (E δ) μ := fun δ ↦
    NullMeasurableSet.iInter fun i ↦ (hε i).nullMeasurableSet_preimage (measurableSet_singleton _)
  have hEμ : ∀ δ, μ.real (E δ) = (1 / 2) ^ Fintype.card ι := by
    intro δ
    have h := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i ↦ {((δ i : ℤ) : ℝ)}) fun i _ ↦ measurableSet_singleton _
    simp only [Finset.mem_univ, Set.iInter_true] at h
    have h' : ∀ i, μ (ε i ⁻¹' {((δ i : ℤ) : ℝ)}) = 1 / 2 := by
      intro i
      rcases Int.units_eq_one_or (δ i) with hδ | hδ
      · rw [hδ, Units.val_one, Int.cast_one]
        exact h1 i
      · rw [hδ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact h2 i
    rw [measureReal_def, hE, h, Finset.prod_congr rfl fun i _ ↦ h' i, Finset.prod_const,
      Finset.card_univ]
    simp
  have hsign : ∀ᵐ ω ∂μ, ∀ i, ε i ω = 1 ∨ ε i ω = -1 := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hm : ∀ c : ℝ, NullMeasurableSet {ω | ε i ω = c} μ := fun c ↦
      (hε i).nullMeasurableSet_preimage (measurableSet_singleton c)
    have hd : Disjoint {ω | ε i ω = 1} {ω | ε i ω = -1} := by
      refine Set.disjoint_left.2 fun ω (h : ε i ω = 1) (h' : ε i ω = -1) ↦ ?_
      rw [h] at h'
      norm_num at h'
    have hu : μ ({ω | ε i ω = 1} ∪ {ω | ε i ω = -1}) = 1 := by
      rw [measure_union₀ (hm _) hd.aedisjoint, h1, h2, ENNReal.add_halves]
    exact (mem_ae_iff_prob_eq_one₀ ((hm 1).union (hm (-1)))).2 hu
  have hae : (fun ω ↦ F fun i ↦ ε i ω) =ᵐ[μ]
      fun ω ↦ ∑ δ, (E δ).indicator (fun _ ↦ F fun i ↦ ((δ i : ℤ) : ℝ)) ω := by
    filter_upwards [hsign] with ω hω
    have h : ∀ i, ∃ u : ℤˣ, ε i ω = ((u : ℤ) : ℝ) := by
      intro i
      rcases hω i with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    choose δ₀ hδ₀ using h
    rw [Finset.sum_eq_single δ₀]
    · rw [Set.indicator_of_mem (Set.mem_iInter.2 fun i ↦ hδ₀ i)]
      simp only [← hδ₀]
    · intro δ _ hδ
      refine Set.indicator_of_notMem (fun hmem ↦ hδ (funext fun i ↦ ?_)) _
      have hi : ε i ω = ((δ i : ℤ) : ℝ) := Set.mem_iInter.1 hmem i
      rw [hδ₀ i] at hi
      exact Units.ext (by exact_mod_cast hi.symm)
    · simp
  rw [integral_congr_ae hae, integral_finsetSum _ fun δ _ ↦ (integrable_const _).indicator₀ (hEm δ),
    Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [integral_indicator₀ (hEm δ), setIntegral_const, hEμ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_units_int, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat, inv_mul_eq_div]

/-- The two-point inequality when one of the numbers is `0`. -/
private lemma two_point_logSobolev_zero (a : ℝ) :
    (a ^ 2 * Real.log (a ^ 2)) / 2 - a ^ 2 / 2 * Real.log (a ^ 2 / 2) ≤ a ^ 2 / 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  rw [Real.log_div (pow_ne_zero _ ha) two_ne_zero]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

/-- A function that vanishes at `b` and has a nonnegative derivative on `[b, ∞)` is nonnegative
there. -/
private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} {a b : ℝ} (h0 : f b = 0)
    (hd : ∀ t ∈ Set.Ici b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Ici b, 0 ≤ f' t)
    (hab : b ≤ a) : 0 ≤ f a := by
  have hm : MonotoneOn f (Set.Ici b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ h t (interior_subset ht)
  exact h0 ▸ hm Set.self_mem_Ici hab hab

/-- The first derivative `(t - b) - t log (t²/s)`, `s = (t² + b²)/2`, of the difference of the two
sides of the two-point inequality is nonnegative for `t ≥ b`: it vanishes at `b`, and its derivative
is `u - 1 - log u ≥ 0` with `u = t²/s`. -/
private lemma two_point_deriv_nonneg {b t : ℝ} (hb : 0 < b) (ht : b ≤ t) :
    0 ≤ (t - b) - t * (Real.log (t ^ 2) - Real.log ((t ^ 2 + b ^ 2) / 2)) := by
  have hpos : ∀ u ∈ Set.Ici b, 0 < u := fun u hu ↦ hb.trans_le hu
  have hs : ∀ u : ℝ, 0 < (u ^ 2 + b ^ 2) / 2 := fun u ↦ by positivity
  have hsq : ∀ u : ℝ, HasDerivAt (fun t ↦ t ^ 2) (2 * u) u := fun u ↦ by
    simpa using hasDerivAt_pow 2 u
  refine nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t ↦ (t - b) - t * (Real.log (t ^ 2) - Real.log ((t ^ 2 + b ^ 2) / 2)))
    (f' := fun t ↦ 1 - (1 * (Real.log (t ^ 2) - Real.log ((t ^ 2 + b ^ 2) / 2)) +
      t * (2 * t / t ^ 2 - 2 * t / 2 / ((t ^ 2 + b ^ 2) / 2)))) ?_ (fun u hu ↦ ?_)
    (fun u hu ↦ ?_) ht
  · rw [show (b ^ 2 + b ^ 2) / 2 = b ^ 2 by ring]
    ring
  · exact ((hasDerivAt_id u).sub_const b).sub ((hasDerivAt_id u).mul
      (((hsq u).log (pow_ne_zero _ (hpos u hu).ne')).sub
        ((((hsq u).add_const _).div_const _).log (hs u).ne')))
  · have hu0 := (hpos u hu).ne'
    have hs0 := (hs u).ne'
    have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos (hpos u hu) 2) (hs u))
    rw [Real.log_div (pow_ne_zero _ hu0) hs0] at h
    have e : u * (2 * u / u ^ 2 - 2 * u / 2 / ((u ^ 2 + b ^ 2) / 2)) =
        2 - u ^ 2 / ((u ^ 2 + b ^ 2) / 2) := by
      field_simp
    rw [e]
    linarith

/-- The two-point inequality for `0 < b ≤ a`: the difference of the two sides, as a function of
`a`, vanishes at `b` and has a nonnegative derivative on `[b, ∞)`. -/
private lemma two_point_logSobolev_of_pos {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      (a ^ 2 + b ^ 2) / 2 * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun t ↦ t ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  refine sub_nonneg.1 (nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t ↦ (t - b) ^ 2 / 2 - ((t ^ 2 * Real.log (t ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      (t ^ 2 + b ^ 2) / 2 * Real.log ((t ^ 2 + b ^ 2) / 2)))
    (f' := fun t ↦ (t - b) - t * (Real.log (t ^ 2) - Real.log ((t ^ 2 + b ^ 2) / 2)))
    ?_ (fun t ht ↦ ?_) (fun t ht ↦ two_point_deriv_nonneg hb ht) hab)
  · rw [show (b ^ 2 + b ^ 2) / 2 = b ^ 2 by ring]
    ring
  have ht0 : t ≠ 0 := (hb.trans_le ht).ne'
  have hs0 : (t ^ 2 + b ^ 2) / 2 ≠ 0 := (show 0 < (t ^ 2 + b ^ 2) / 2 by positivity).ne'
  have hA := (((hasDerivAt_id t).sub_const b).pow 2).div_const 2
  have hB := (((hsq t).mul ((hsq t).log (pow_ne_zero _ ht0))).add_const
    (b ^ 2 * Real.log (b ^ 2))).div_const 2
  have hC := (((hsq t).add_const (b ^ 2)).div_const 2).mul
    ((((hsq t).add_const (b ^ 2)).div_const 2).log hs0)
  refine (hA.sub (hB.sub hC)).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- The two-point inequality for nonnegative numbers. -/
private lemma two_point_logSobolev_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      (a ^ 2 + b ^ 2) / 2 * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  wlog hab : b ≤ a generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rw [add_comm (b ^ 2 * _), add_comm (b ^ 2)] at h
    linarith [show (b - a) ^ 2 = (a - b) ^ 2 by ring]
  rcases hb.eq_or_lt with rfl | hb0
  · simpa using two_point_logSobolev_zero a
  exact two_point_logSobolev_of_pos hb0 hab

/-- **The logarithmic Sobolev inequality for two points**: for `s = (a² + b²)/2`,
`(a² log a² + b² log b²)/2 - s log s ≤ (a - b)²/2`. -/
theorem two_point_logSobolev (a b : ℝ) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      (a ^ 2 + b ^ 2) / 2 * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  have h := two_point_logSobolev_of_nonneg (abs_nonneg a) (abs_nonneg b)
  simp only [sq_abs] at h
  have h2 := sq_le_sq.2 (abs_abs_sub_abs_le_abs_sub a b)
  linarith

/-- **The logarithmic Sobolev inequality of Gross on the discrete cube** `{±1}^n` with the uniform
probability: `𝔼 f² log f² - 𝔼 f² log 𝔼 f² ≤ (1/2) ∑_i 𝔼 |f(ε) - f(ε^{(i)})|²`, where `ε^{(i)}` is
`ε` with the sign of the coordinate `i` changed. -/
theorem logSobolev_cube {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (𝔼 ε, f ε ^ 2 * Real.log (f ε ^ 2)) - (𝔼 ε, f ε ^ 2) * Real.log (𝔼 ε, f ε ^ 2) ≤
      1 / 2 * ∑ i, 𝔼 ε, (f ε - f (Function.update ε i (-ε i))) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    set f1 : (Fin n → ℤˣ) → ℝ := fun η ↦ f (Fin.cons 1 η) with hf1
    set f2 : (Fin n → ℤˣ) → ℝ := fun η ↦ f (Fin.cons (-1) η) with hf2
    set g1 := 𝔼 η, f1 η ^ 2 with hg1
    set g2 := 𝔼 η, f2 η ^ 2 with hg2
    have hg10 : 0 ≤ g1 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    have hg20 : 0 ≤ g2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    have h2 := two_point_logSobolev √g1 √g2
    rw [Real.sq_sqrt hg10, Real.sq_sqrt hg20] at h2
    have hcs : (√g1 - √g2) ^ 2 ≤ 𝔼 η, (f1 η - f2 η) ^ 2 := by
      have h : 𝔼 η, f1 η * f2 η ≤ √g1 * √g2 := by
        rw [← Real.sqrt_mul hg10]
        exact Real.le_sqrt_of_sq_le
          (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f1 f2)
      have e : 𝔼 η, (f1 η - f2 η) ^ 2 = g1 + g2 - 2 * 𝔼 η, f1 η * f2 η := by
        rw [hg1, hg2, Finset.mul_expect, ← Finset.expect_add_distrib,
          ← Finset.expect_sub_distrib]
        exact Finset.expect_congr rfl fun η _ ↦ by ring
      rw [e, sub_sq, Real.sq_sqrt hg10, Real.sq_sqrt hg20]
      linarith
    have h0 : (𝔼 ε : Fin (n + 1) → ℤˣ, (f ε - f (Function.update ε 0 (-ε 0))) ^ 2) =
        𝔼 η, (f1 η - f2 η) ^ 2 := by
      rw [expect_cube_succ]
      simp only [Fin.cons_zero, Fin.update_cons_zero, neg_neg, hf1, hf2]
      rw [show (𝔼 η : Fin n → ℤˣ, (f (Fin.cons (-1) η) - f (Fin.cons 1 η)) ^ 2) =
          𝔼 η : Fin n → ℤˣ, (f (Fin.cons 1 η) - f (Fin.cons (-1) η)) ^ 2 from
        Finset.expect_congr rfl fun η _ ↦ by ring]
      ring
    have hi : ∀ i : Fin n,
        (𝔼 ε : Fin (n + 1) → ℤˣ, (f ε - f (Function.update ε i.succ (-ε i.succ))) ^ 2) =
          ((𝔼 η, (f1 η - f1 (Function.update η i (-η i))) ^ 2) +
            𝔼 η, (f2 η - f2 (Function.update η i (-η i))) ^ 2) / 2 := by
      intro i
      rw [expect_cube_succ]
      simp only [Fin.cons_succ, ← Fin.cons_update, hf1, hf2]
    have ih1 := ih f1
    have ih2 := ih f2
    rw [← hg1] at ih1
    rw [← hg2] at ih2
    rw [Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun i _ ↦ hi i, ← Finset.sum_div,
      Finset.sum_add_distrib, expect_cube_succ (fun ε ↦ f ε ^ 2 * Real.log (f ε ^ 2)),
      expect_cube_succ (fun ε ↦ f ε ^ 2)]
    simp only [hf1, hf2] at ih1 ih2 hg1 hg2 hcs ⊢
    rw [← hg1, ← hg2]
    linarith

/-- The Dirichlet form of `|X|` for a chaos `X` of order `m`: changing one sign at a time,
`∑_i 𝔼 (|X(ε)| - |X(ε^{(i)})|)² ≤ 4m 𝔼|X|²`. -/
private lemma sum_expect_sq_norm_chaos_sub_le {n : ℕ} (m : ℕ) (x : Finset (Fin n) → ℂ) :
    ∑ i, 𝔼 ε : Fin n → ℤˣ, (‖chaos m x fun j ↦ ((ε j : ℤ) : ℝ)‖ -
        ‖chaos m x fun j ↦ ((Function.update ε i (-ε i) j : ℤ) : ℝ)‖) ^ 2 ≤
      4 * m * 𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun j ↦ ((ε j : ℤ) : ℝ)‖ ^ 2 := by
  set X : (Fin n → ℤˣ) → ℂ := fun ε ↦ chaos m x fun i ↦ ((ε i : ℤ) : ℝ) with hX
  change ∑ i, 𝔼 ε, (‖X ε‖ - ‖X (Function.update ε i (-ε i))‖) ^ 2 ≤ 4 * m * 𝔼 ε, ‖X ε‖ ^ 2
  have hsum : 𝔼 ε, ‖X ε‖ ^ 2 = ∑ s ∈ Finset.univ.powersetCard m, ‖x s‖ ^ 2 :=
    expect_norm_chaos_sq m x
  have hi : ∀ i, 𝔼 ε, (‖X ε‖ - ‖X (Function.update ε i (-ε i))‖) ^ 2 ≤
      ∑ s ∈ Finset.univ.powersetCard m, if i ∈ s then 4 * ‖x s‖ ^ 2 else 0 := by
    intro i
    calc 𝔼 ε, (‖X ε‖ - ‖X (Function.update ε i (-ε i))‖) ^ 2
        ≤ 𝔼 ε, ‖X ε - X (Function.update ε i (-ε i))‖ ^ 2 := by
          refine Finset.expect_le_expect fun ε _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
      _ = 𝔼 ε : Fin n → ℤˣ, ‖∑ s ∈ Finset.univ.powersetCard m,
            (if i ∈ s then 2 * x s else 0) * ∏ j ∈ s, (((ε j : ℤ) : ℝ) : ℂ)‖ ^ 2 := by
          refine Finset.expect_congr rfl fun ε _ ↦ ?_
          simp only [hX, chaos, ← Finset.sum_sub_distrib]
          congr 2
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [prod_sign_flip]
          split_ifs <;> ring
      _ = _ := by
          rw [expect_norm_sum_signs_sq]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs
          · rw [norm_mul, Complex.norm_ofNat]
            ring
          · simp
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  rw [Finset.sum_comm, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    (Finset.mem_powersetCard.1 hs).2, nsmul_eq_mul]
  ring

/-- An entropy bound `Ent(f²) ≤ 2m 𝔼f²` for a nonnegative function `f` gives
`(𝔼f²)^{1/2} ≤ e^m 𝔼f`, by the inequality `log t ≤ t - 1`. -/
private lemma sqrt_expect_sq_le_of_entropy_le {α : Type*} [Fintype α] (f : α → ℝ)
    (hf0 : ∀ ε, 0 ≤ f ε) (m : ℕ)
    (hLS : (𝔼 ε, f ε ^ 2 * Real.log (f ε ^ 2)) - (𝔼 ε, f ε ^ 2) * Real.log (𝔼 ε, f ε ^ 2) ≤
      2 * m * 𝔼 ε, f ε ^ 2) :
    √(𝔼 ε, f ε ^ 2) ≤ Real.exp 1 ^ m * 𝔼 ε, f ε := by
  set A := 𝔼 ε, f ε ^ 2 with hA
  set a := 𝔼 ε, f ε with ha
  have ha0 : 0 ≤ a := Finset.expect_nonneg fun ε _ ↦ hf0 ε
  have hA0 : 0 ≤ A := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA0.eq_or_lt with h | hApos
  · rw [← h, Real.sqrt_zero]
    positivity
  have hapos : 0 < a := by
    refine ha0.lt_of_ne fun h ↦ hApos.ne' ?_
    have hz := (Finset.expect_eq_zero_iff_of_nonneg
      fun ε _ ↦ hf0 ε).1 h.symm
    exact Finset.expect_eq_zero fun ε hε ↦ by rw [hz ε hε, zero_pow two_ne_zero]
  -- the inequality `log t ≤ t - 1`
  have hpt : ∀ ε, f ε ^ 2 * Real.log (A / a) - 1 / 2 * (f ε ^ 2 * Real.log (f ε ^ 2)) ≤
      A / a * f ε - f ε ^ 2 := by
    intro ε
    rcases (hf0 ε).eq_or_lt with h | h
    · simp [← h]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hApos hapos) h)
    rw [Real.log_div (div_pos hApos hapos).ne' h.ne'] at hlog
    have := mul_le_mul_of_nonneg_left hlog (sq_nonneg (f ε))
    have e : f ε ^ 2 * (A / a / f ε - 1) = A / a * f ε - f ε ^ 2 := by
      field_simp
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hav := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul,
    ← Finset.mul_expect, ← Finset.mul_expect, ← hA, ← ha, div_mul_cancel₀ _ hapos.ne',
    sub_self] at hav
  have hmain : A * Real.log (A / a) ≤ A * (m + 1 / 2 * Real.log A) := by
    linarith
  have hlog := le_of_mul_le_mul_left hmain hApos
  rw [Real.log_div hApos.ne' hapos.ne'] at hlog
  rw [Real.exp_one_pow, ← Real.exp_log hapos, ← Real.exp_add, Real.sqrt_le_left (Real.exp_nonneg _),
    ← Real.exp_natCast_mul]
  refine (Real.exp_log hApos).symm.le.trans (Real.exp_le_exp.2 ?_)
  push_cast
  linarith

/-- Theorem 3 for the average over the discrete cube. -/
theorem hypercontractivity_cube {n : ℕ} (m : ℕ) (x : Finset (Fin n) → ℂ) :
    √(𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun i ↦ ((ε i : ℤ) : ℝ)‖ ^ 2) ≤
      Real.exp 1 ^ m * 𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun i ↦ ((ε i : ℤ) : ℝ)‖ := by
  refine sqrt_expect_sq_le_of_entropy_le _ (fun _ ↦ norm_nonneg _) m ?_
  refine (logSobolev_cube _).trans ?_
  linarith [sum_expect_sq_norm_chaos_sub_le m x]

/-- **Theorem 3 (hypercontractivity).** Let `ε_i` be independent random variables with `ℙ(ε_i = 1) =
ℙ(ε_i = -1) = 1/2`, and let `X = ∑_{i_1 < ⋯ < i_m} x_{i_1, …, i_m} ε_{i_1} ⋯ ε_{i_m}` be a
homogeneous chaos of order `m` with complex coefficients. Then `(𝔼|X|²)^{1/2} ≤ e^m 𝔼|X|`. -/
theorem hypercontractivity {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ} (hε : ∀ i, AEMeasurable (ε i) μ)
    (hind : iIndepFun ε μ) (h1 : ∀ i, μ {ω | ε i ω = 1} = 1 / 2)
    (h2 : ∀ i, μ {ω | ε i ω = -1} = 1 / 2) (m : ℕ) (x : Finset ι → ℂ) :
    √(∫ ω, ‖chaos m x fun i ↦ ε i ω‖ ^ 2 ∂μ) ≤
      Real.exp 1 ^ m * ∫ ω, ‖chaos m x fun i ↦ ε i ω‖ ∂μ := by
  classical
  have key : ∀ F : (ι → ℝ) → ℝ, ∫ ω, F (fun i ↦ ε i ω) ∂μ =
      𝔼 δ : Fin (Fintype.card ι) → ℤˣ, F fun i ↦ ((δ (Fintype.equivFin ι i) : ℤ) : ℝ) := by
    intro F
    rw [integral_eq_expect_signs hε hind h1 h2 F]
    exact (Fintype.expect_equiv ((Fintype.equivFin ι).arrowCongr (Equiv.refl ℤˣ)).symm _ _
      fun δ ↦ rfl).symm
  set e := Fintype.equivFin ι
  set y : Finset (Fin (Fintype.card ι)) → ℂ := fun s ↦ x (s.map e.symm.toEmbedding) with hy
  have hre : ∀ v : Fin (Fintype.card ι) → ℝ, (chaos m x fun i ↦ v (e i)) = chaos m y v := by
    intro v
    unfold chaos
    rw [← Finset.map_univ_equiv e.symm, Finset.powersetCard_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [hy, Finset.mapEmbedding_apply, Finset.prod_map]
  rw [key fun v ↦ ‖chaos m x v‖ ^ 2, key fun v ↦ ‖chaos m x v‖]
  have h := hypercontractivity_cube m y
  simp only [← hre] at h
  exact h

end SidonConstant
