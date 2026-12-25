/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.HardyLittlewood
public import BohnenblustHille.Polydisc
public import TauCeti.MeasureTheory.Integral.Circle.Haar
public import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Bayart's inequality

Lemma 2 of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Bohnenblust–Hille
inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2) **174** (2011),
485–497 (F. Bayart, *Hardy spaces of Dirichlet series and their composition operators*,
Theorem 9): on `m`-homogeneous polynomials the norm of `L²(𝕋ⁿ)` is at most `2^{m/2}` times the
norm of `L¹(𝕋ⁿ)` (`bayart`). The proof is the one indicated in the paper after the lemma: the
inequality of Hardy and Littlewood with the best constant (Mateljević, Vukotić) in one variable,
and iteration over the variables with Minkowski's inequality.

The form used in the applications is `sum_sqrt_sum_sq_norm_coeff_le`, for a finite family of
`m`-homogeneous polynomials whose linear combinations with unimodular coefficients are bounded.
-/

open MvPolynomial MeasureTheory

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The inequality of Hardy and Littlewood with the best constant, for polynomials:
`(∑ |a_k|² / (k + 1))^{1/2} ≤ ‖p‖_{L¹(𝕋)}`. -/
theorem sqrt_sum_sq_norm_coeff_div_le_circleAverage (p : Polynomial ℂ) :
    √(∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 / (k + 1)) ≤
      Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 := by
  have h0 : 0 ≤ Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ norm_nonneg _
  rw [Real.sqrt_le_left h0]
  have hs : p.support ⊆ Finset.range (p.natDegree + 1) :=
    Polynomial.supp_subset_range (Nat.lt_succ_self _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity).trans
    (sum_sq_norm_coeff_div_le_circleAverage_sq p _)

/-- The mean over `ℝ/ℤ` of a function of `e^{2πit}` is its mean over the unit circle. -/
private theorem integral_comp_toCircle (f : ℂ → ℝ) :
    ∫ t : UnitAddCircle, f (t.toCircle : ℂ) = Real.circleAverage f 0 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) f 0 1
  rw [← h, AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- One variable: `∑ |a_k|² 2^{-k} ≤ ‖p‖²_{L¹(𝕋)}`. -/
private theorem sum_sq_norm_div_two_pow_le {N : ℕ} (a : Fin N → ℂ) :
    ∑ k, ‖a k‖ ^ 2 / 2 ^ (k : ℕ) ≤
      (∫ t : UnitAddCircle, ‖∑ k, a k * (t.toCircle : ℂ) ^ (k : ℕ)‖) ^ 2 := by
  let p : Polynomial ℂ := ∑ k, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)
  have hp (k : Fin N) : p.coeff k = a k := by
    simp [p, Polynomial.coeff_X_pow, Fin.val_inj]
  have h := sum_sq_norm_coeff_div_le_circleAverage_sq p N
  rw [← integral_comp_toCircle] at h
  have he (t : UnitAddCircle) : p.eval (t.toCircle : ℂ) =
      ∑ k, a k * (t.toCircle : ℂ) ^ (k : ℕ) := by simp [p, Polynomial.eval_finsetSum]
  simp_rw [he] at h
  refine le_trans ?_ h
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hp]
  have : ((k : ℕ) : ℝ) + 1 ≤ 2 ^ (k : ℕ) := by exact_mod_cast Nat.lt_two_pow_self
  gcongr

/-- The contraction in several variables, for families of coefficients indexed by exponents
less than `N`. Induction on the number of variables, with Minkowski's inequality. -/
private theorem contraction (N n : ℕ) (c : (Fin n → Fin N) → ℂ) :
    √(∑ α, ‖c α‖ ^ 2 / 2 ^ (∑ i, (α i : ℕ))) ≤
      ∫ x : UnitAddTorus (Fin n), ‖∑ α, c α * ∏ i, ((x i).toCircle : ℂ) ^ (α i : ℕ)‖ := by
  induction n with
  | zero => simp [Real.sqrt_sq (norm_nonneg _)]
  | succ n ih =>
    -- `q w α' = ∑_k c(k, α') w^k`, `u w α' = 2^{-|α'|/2} |q w α'|`
    let q : UnitAddCircle → (Fin n → Fin N) → ℂ := fun w α' ↦
      ∑ k, c (Fin.cons k α') * (w.toCircle : ℂ) ^ (k : ℕ)
    let W : (Fin n → Fin N) → ℝ := fun α' ↦ 2 ^ (∑ i, (α' i : ℕ))
    have hW (α') : 0 < W α' := by positivity
    let u : UnitAddCircle → EuclideanSpace ℝ (Fin n → Fin N) := fun w ↦ WithLp.toLp 2 fun α' ↦
      (√(W α'))⁻¹ * ‖q w α'‖
    have hq (α') : Continuous fun w ↦ q w α' := by fun_prop
    have hu : Continuous u :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α' ↦ (hq α').norm.const_mul _)
    have hnorm (w) : ‖u w‖ = √(∑ α', ‖q w α'‖ ^ 2 / W α') := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      simp only [u, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hW α').le]
      ring
    have happ (α') : (∫ w, u w) α' = (√(W α'))⁻¹ * ∫ w, ‖q w α'‖ := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) α').integral_comp_comm
        (hu.integrable_of_compactSpace (μ := volume))
      rw [← integral_const_mul]
      exact this.symm
    -- one variable, for each `α'`, and Minkowski
    have h1 : √(∑ α : Fin (n + 1) → Fin N, ‖c α‖ ^ 2 / 2 ^ (∑ i, (α i : ℕ))) ≤ ‖∫ w, u w‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin N).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum fun α' _ ↦ ?_
      rw [happ, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hW α').le]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (sum_sq_norm_div_two_pow_le fun k ↦ c (Fin.cons k α')) (inv_nonneg.2 (hW α').le))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖c (Fin.cons k α')‖ ^ 2 / 2 ^ (∑ i, ((Fin.cons k α' : Fin (n + 1) → Fin N) i : ℕ)) = _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add, W]
      field_simp
    -- induction and Fubini
    let Φ : UnitAddCircle × UnitAddTorus (Fin n) → ℝ := fun y ↦
      ‖∑ α', q y.1 α' * ∏ i, ((y.2 i).toCircle : ℂ) ^ (α' i : ℕ)‖
    have hΦ : Continuous Φ := by fun_prop
    have h2 : ∫ x : UnitAddTorus (Fin (n + 1)),
        ‖∑ α, c α * ∏ i, ((x i).toCircle : ℂ) ^ (α i : ℕ)‖ =
        ∫ y : UnitAddCircle × UnitAddTorus (Fin n), Φ y := by
      rw [← (volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).integral_comp' Φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Φ, q]
      congr 1
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin N).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change c (Fin.cons k α') * ∏ i, ((x i).toCircle : ℂ) ^
        ((Fin.cons k α' : Fin (n + 1) → Fin N) i : ℕ) = _
      rw [Fin.prod_univ_succ]
      simp [Fin.tail, mul_assoc]
    rw [h2, Measure.volume_eq_prod, integral_prod _ hΦ.integrable_of_compactSpace]
    refine h1.trans ((norm_integral_le_integral_norm _).trans ?_)
    refine integral_mono hu.norm.integrable_of_compactSpace
      (hΦ.integrable_of_compactSpace (μ := volume)).integral_prod_left fun w ↦ ?_
    change ‖u w‖ ≤ _
    rw [hnorm]
    exact ih (q w)

variable {σ : Type*} [Fintype σ]

/-- The operator `P ↦ P(z / √2)` is a contraction from `L¹(𝕋ⁿ)` to `L²(𝕋ⁿ)`. -/
theorem sqrt_sum_sq_norm_coeff_div_two_pow_le (P : MvPolynomial σ ℂ) :
    √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 / 2 ^ α.degree) ≤
      ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ α ∈ P.support, ∀ i, α i < N :=
    ⟨P.totalDegree + 1, fun α hα i ↦ Nat.lt_succ_of_le
      ((Finsupp.le_degree i α).trans (MvPolynomial.le_totalDegree hα))⟩
  -- the exponents as families
  let E : (Fin (Fintype.card σ) → Fin N) → σ →₀ ℕ := fun α ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (α (e.symm i) : ℕ)
  have hE : Function.Injective E := fun α β h ↦ by
    ext i
    have := DFunLike.congr_fun h (e i)
    simpa [E] using this
  have hsum {M : Type} [AddCommMonoid M] (F : (σ →₀ ℕ) → M) (hF : ∀ α, α ∉ P.support → F α = 0) :
      ∑ α ∈ P.support, F α = ∑ α, F (E α) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := E) (f := F) fun _ _ _ _ h ↦ hE h]
    refine Finset.sum_subset (fun α hα ↦ ?_) fun α _ hα ↦ hF α hα
    exact Finset.mem_image.2 ⟨fun i ↦ ⟨α (e i), hN α hα _⟩, Finset.mem_univ _, by
      ext i; simp [E]⟩
  have h := contraction N (Fintype.card σ) fun α ↦ P.coeff (E α)
  rw [hsum _ fun α hα ↦ by simp [MvPolynomial.notMem_support_iff.1 hα]]
  have hdeg (α) : (E α).degree = ∑ i, (α i : ℕ) := by
    rw [Finsupp.degree_eq_sum, ← e.sum_comp]; simp [E]
  simp_rw [hdeg]
  refine h.trans (le_of_eq ?_)
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : σ ↦ UnitAddCircle) e).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [MvPolynomial.eval_eq', hsum _ fun α hα ↦ by simp [MvPolynomial.notMem_support_iff.1 hα]]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [E, torusPoint, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- **Lemma 2** (Bayart). For every `m`-homogeneous polynomial,
`(∑ |a_α|²)^{1/2} ≤ (√2)^m ‖P‖_{L¹(μⁿ)}`. -/
theorem bayart {P : MvPolynomial σ ℂ} {m : ℕ} (hP : P.IsHomogeneous m) :
    √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) ≤
      √2 ^ m * ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) P‖ := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sqrt_sum_sq_norm_coeff_div_two_pow_le P) (by positivity))
  have h : ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 / 2 ^ α.degree =
      (∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) / 2 ^ m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [show α.degree = m from (hP.degree_eq_sum_deg_support hα).symm]
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow (2 ^ m), Real.sqrt_eq_rpow 2,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ)]
  field_simp

omit [Fintype σ] in
/-- **Lemma 2** for a finite family `(Q_a)` of `m`-homogeneous polynomials: if `|∑ λ_a Q_a| ≤ M`
on the torus for all unimodular `λ_a`, then the sum of the `ℓ²` norms of the coefficients of the
`Q_a` is at most `(√2)^m M`. -/
theorem sum_sqrt_sum_sq_norm_coeff_le [Finite σ] {ι : Type*} [Fintype ι] {m : ℕ}
    {Q : ι → MvPolynomial σ ℂ}
    (hQ : ∀ a, (Q a).IsHomogeneous m) {M : ℝ}
    (hM : ∀ (x : UnitAddTorus σ) (l : ι → ℂ), (∀ a, ‖l a‖ = 1) →
      ‖∑ a, l a * eval (torusPoint x) (Q a)‖ ≤ M) :
    ∑ a, √(∑ α ∈ (Q a).support, ‖(Q a).coeff α‖ ^ 2) ≤ √2 ^ m * M := by
  cases nonempty_fintype σ
  have hcont (a : ι) : Continuous fun x : UnitAddTorus σ ↦ ‖eval (torusPoint x) (Q a)‖ :=
    ((continuous_eval _).comp continuous_torusPoint).norm
  have hint (a : ι) : Integrable fun x : UnitAddTorus σ ↦ ‖eval (torusPoint x) (Q a)‖ :=
    (hcont a).integrable_of_compactSpace
  -- at each point of the torus, choose the phases
  have h (x : UnitAddTorus σ) : ∑ a, ‖eval (torusPoint x) (Q a)‖ ≤ M := by
    choose l hl hl' using fun a ↦ RCLike.exists_norm_eq_mul_self (K := ℂ)
      (eval (torusPoint x) (Q a))
    have h1 := hM x l hl
    simp_rw [← hl'] at h1
    rw [← RCLike.ofReal_sum, RCLike.norm_ofReal] at h1
    exact (le_abs_self _).trans h1
  calc _ ≤ ∑ a, √2 ^ m * ∫ x : UnitAddTorus σ, ‖eval (torusPoint x) (Q a)‖ :=
        Finset.sum_le_sum fun a _ ↦ bayart (hQ a)
    _ = √2 ^ m * ∫ x : UnitAddTorus σ, ∑ a, ‖eval (torusPoint x) (Q a)‖ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun a _ ↦ hint a]
    _ ≤ √2 ^ m * ∫ _x : UnitAddTorus σ, M :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun a _ ↦ hint a)
          (integrable_const _) h) (by positivity)
    _ = _ := by simp

end BohnenblustHille
