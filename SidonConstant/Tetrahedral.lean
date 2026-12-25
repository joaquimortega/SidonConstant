/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Kappa
public import SidonConstant.Polarization
public import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The tetrahedral part of a homogeneous polynomial

Section 3 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455. **Lemma 1**: `‖T(P)‖_∞ ≤ κ^m ‖P‖_∞` for every
`m`-homogeneous polynomial `P` (`supNorm_tetrahedralPart_le`). The proof averages `P` over the
functions `r_m(t) = c_m exp(2πi ∑ t_k / p_k)`, which have mean `1` and whose powers of exponents
`2, …, m` have mean `0`.

The file also gives the coefficients and supports of `T(P)` and `R(P)`, the splitting
`|||P|||₁ = |||R(P)|||₁ + |||T(P)|||₁` and the identity `T(B)` = form of `T(P)`.
-/

open MvPolynomial BohnenblustHille MeasureTheory

@[expose] public noncomputable section

namespace SidonConstant

variable {σ : Type*} {m : ℕ}

/-- The coefficients of the tetrahedral part. -/
theorem coeff_tetrahedralPart (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    (tetrahedralPart P).coeff α = if ∀ i ∈ α.support, α i ≤ 1 then P.coeff α else 0 := by
  classical
  rw [tetrahedralPart, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_support_iff]
  split_ifs <;> simp_all

/-- The tetrahedral part of an `m`-homogeneous polynomial is `m`-homogeneous. -/
theorem isHomogeneous_tetrahedralPart {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    (tetrahedralPart P).IsHomogeneous m := by
  intro α hα
  rw [coeff_tetrahedralPart] at hα
  exact hP (by aesop)

/-- The coefficients of the remainder `R(P)`: those of `P` at the monomials which have a power of
degree `2` or higher, and `0` at the tetrahedral ones. -/
theorem coeff_remainderPart (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    (remainderPart P).coeff α = if ∀ i ∈ α.support, α i ≤ 1 then 0 else P.coeff α := by
  rw [remainderPart, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_tetrahedralPart]
  split_ifs <;> simp

/-- The monomials of `T(P)` are monomials of `P`. -/
theorem support_tetrahedralPart_subset (P : MvPolynomial σ ℂ) :
    (tetrahedralPart P).support ⊆ P.support := by
  intro α
  simp only [mem_support_iff, coeff_tetrahedralPart]
  split_ifs <;> simp

/-- The monomials of `R(P)` are monomials of `P`. -/
theorem support_remainderPart_subset (P : MvPolynomial σ ℂ) :
    (remainderPart P).support ⊆ P.support := by
  intro α
  simp only [mem_support_iff, coeff_remainderPart]
  split_ifs <;> simp

/-- `|||P|||₁ = |||R(P)|||₁ + |||T(P)|||₁`. -/
theorem coeffSum_eq_add (P : MvPolynomial σ ℂ) :
    coeffSum P = coeffSum (remainderPart P) + coeffSum (tetrahedralPart P) := by
  have key : ∀ Q : MvPolynomial σ ℂ, Q.support ⊆ P.support →
      coeffSum Q = ∑ α ∈ P.support, ‖Q.coeff α‖ := fun Q h ↦
    Finset.sum_subset h fun α _ hα ↦ by simpa using hα
  rw [key _ (support_remainderPart_subset P), key _ (support_tetrahedralPart_subset P),
    ← Finset.sum_add_distrib, coeffSum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_remainderPart, coeff_tetrahedralPart]
  split_ifs <;> simp

/-- The multilinear form that corresponds to `T(P)` is `T(B)`. -/
theorem polarCoeff_tetrahedralPart (P : MvPolynomial σ ℂ) :
    polarCoeff (m := m) (tetrahedralPart P) = formTetrahedral (polarCoeff P) := by
  classical
  funext β
  have hv : ∀ i, indexExponent β i = (Finset.univ.filter fun k ↦ β k = i).card := by
    intro i
    rw [indexExponent, Finsupp.finsetSum_apply, Finset.card_filter]
    simp only [Finsupp.single_apply]
  have : (∀ i ∈ (indexExponent β).support, indexExponent β i ≤ 1) ↔ Function.Injective β := by
    constructor
    · intro h k l hkl
      by_cases hz : indexExponent β (β k) = 0
      · rw [hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
        exact absurd rfl (hz (Finset.mem_univ k))
      · have := h _ (Finsupp.mem_support_iff.mpr hz)
        rw [hv, Finset.card_le_one] at this
        exact this k (by simp) l (by simp [hkl])
    · intro h i _
      rw [hv, Finset.card_le_one]
      intro a ha b hb
      exact h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  rw [polarCoeff, coeff_tetrahedralPart, formTetrahedral, Set.indicator_apply]
  simp only [this, Set.mem_ofPred_eq]
  split_ifs <;> simp [polarCoeff]

/-- A bounded function with integral `1` has integrable powers: it is a.e. strongly measurable,
since otherwise its integral would be `0`. -/
private lemma integrable_pow_of_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {r : Ω → ℂ} {K : ℝ} (hK : ∀ t, ‖r t‖ ≤ K) (h1 : ∫ t, r t ∂μ = 1)
    (k : ℕ) : Integrable (fun t ↦ r t ^ k) μ := by
  have hr : AEStronglyMeasurable r μ := by
    by_contra h
    rw [integral_undef fun hi ↦ h hi.aestronglyMeasurable] at h1
    exact zero_ne_one h1
  exact TauCeti.integrable_pow_of_ae_norm_le hr (.of_forall hK) k

/-- The moment `∫ ∏ᵢ r(tᵢ)^{αᵢ}` of a monomial of degree `m` is `1` if the monomial is
tetrahedral, and `0` otherwise. -/
private lemma integral_prod_pow_eq_ite [Fintype σ] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → ℂ} (h1 : ∫ t, r t ∂μ = 1)
    (h0 : ∀ k, 2 ≤ k → k ≤ m → ∫ t, r t ^ k ∂μ = 0) (α : σ →₀ ℕ) (hd : α.degree = m) :
    ∫ t : σ → Ω, ∏ i, r (t i) ^ α i ∂(Measure.pi fun _ ↦ μ) =
      if ∀ i ∈ α.support, α i ≤ 1 then 1 else 0 := by
  rw [integral_fintype_prod_eq_prod (fun i (t : Ω) ↦ r t ^ α i)]
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    have : α i = 0 ∨ α i = 1 := by
      by_cases h' : i ∈ α.support
      · have := h i h'; omega
      · left; simpa using h'
    rcases this with h | h <;> simp [h, h1]
  · push Not at h
    obtain ⟨i, _, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ hi ?_)
    rw [← hd]; exact Finsupp.le_degree i α

/-- The value of `P` at a coordinatewise product, expanded in monomials. -/
private lemma eval_mul_eq_sum [Fintype σ] (P : MvPolynomial σ ℂ) (z w : σ → ℂ) :
    eval (fun i ↦ z i * w i) P =
      ∑ α ∈ P.support, (P.coeff α * ∏ i, z i ^ α i) * ∏ i, w i ^ α i := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [mul_pow, Finset.prod_mul_distrib]; ring

/-- The averaging argument of Lemma 1: if `r` is a bounded function on a probability space with
`∫ r = 1` and `∫ r^k = 0` for `k = 2, …, m`, then
`T(P)(z) = ∫ P(z_1 r(t¹), …, z_n r(tⁿ)) dμ(t¹) ⋯ dμ(tⁿ)`. -/
theorem eval_tetrahedralPart_eq_integral [Fintype σ] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → ℂ} {K : ℝ}
    (hK : ∀ t, ‖r t‖ ≤ K) (h1 : ∫ t, r t ∂μ = 1) (h0 : ∀ k, 2 ≤ k → k ≤ m → ∫ t, r t ^ k ∂μ = 0)
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : σ → ℂ) :
    eval z (tetrahedralPart P) =
      ∫ t : σ → Ω, eval (fun i ↦ z i * r (t i)) P ∂(Measure.pi fun _ ↦ μ) := by
  calc eval z (tetrahedralPart P)
      = ∑ α ∈ P.support, (P.coeff α * ∏ i, z i ^ α i) *
          ∫ t : σ → Ω, ∏ i, r (t i) ^ α i ∂(Measure.pi fun _ ↦ μ) := by
        rw [eval_eq', Finset.sum_subset (support_tetrahedralPart_subset P)
          fun α _ h ↦ by rw [notMem_support_iff.mp h, zero_mul]]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [integral_prod_pow_eq_ite h1 h0 α
            (by_contra fun hne ↦ mem_support_iff.mp hα (hP.coeff_eq_zero hne)),
          coeff_tetrahedralPart]
        split_ifs <;> simp
    _ = ∫ t : σ → Ω, ∑ α ∈ P.support, (P.coeff α * ∏ i, z i ^ α i) * ∏ i, r (t i) ^ α i
          ∂(Measure.pi fun _ ↦ μ) := by
        rw [integral_finsetSum _ fun α _ ↦
          (Integrable.fintype_prod fun i ↦ integrable_pow_of_norm_le hK h1 (α i)).const_mul _]
        exact Finset.sum_congr rfl fun α _ ↦ (integral_const_mul _ _).symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        exact (eval_mul_eq_sum P z fun i ↦ r (t i)).symm

/-- The function `r_m` on the cube `Q = [0, 1]^{ϖ(m)}`, whose coordinates are indexed by the primes
`p ≤ m`: `r_m(t) = c_m exp(2πi ∑ t_p / p)`, `c_m = ∏ ((p / (2πi)) (e^{2πi/p} - 1))⁻¹`. -/
def averagingFun (m : ℕ) (t : {p : Fin (m + 1) // (p : ℕ).Prime} → unitInterval) : ℂ :=
  (∏ p : {p : Fin (m + 1) // (p : ℕ).Prime},
    ((p.val : ℕ) / (2 * Real.pi * Complex.I) *
      (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℕ)) - 1))⁻¹) *
  Complex.exp (2 * Real.pi * Complex.I * ∑ p, ((t p : ℝ) : ℂ) / (p.val : ℕ))

/-- The modulus of the normalizing factor of `r_m` for the integer `p` is `|sinc (π / p)|`. -/
private lemma norm_sinc_factor {p : ℕ} (hp : p ≠ 0) :
    ‖((p : ℂ) / (2 * Real.pi * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I / p) - 1))‖ =
      |Real.sinc (Real.pi / p)| := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hx : Real.pi / p ≠ 0 := div_ne_zero Real.pi_ne_zero hp'
  have : 2 * Real.pi * Complex.I / p = Complex.I * ((2 * Real.pi / p : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.sinc_of_ne_zero hx]
  simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_two, mul_one]
  rw [show 2 * Real.pi / p / 2 = Real.pi / p by ring]
  have : |Real.pi| ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

/-- The integral of the `k`-th power of the exponential in one variable of `r_m`. -/
private lemma integral_exp_mul_div {p k : ℕ} (hp : p ≠ 0) (hk : k ≠ 0) :
    ∫ t : unitInterval, Complex.exp (2 * Real.pi * Complex.I * (k * (((t : ℝ) : ℂ) / p))) =
      p / (2 * Real.pi * Complex.I * k) * (Complex.exp (2 * Real.pi * Complex.I * k / p) - 1) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hc : 2 * Real.pi * Complex.I * k / p ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero hk') hp'
  have e : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k * ((t : ℂ) / p))) =
      Complex.exp ((2 * Real.pi * Complex.I * k / p) * t) := fun t ↦ by congr 1; ring
  have hI : (∫ t : unitInterval,
        Complex.exp (2 * Real.pi * Complex.I * (k * (((t : ℝ) : ℂ) / p)))) =
      ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k * ((t : ℂ) / p))) :=
    integral_subtype_comap measurableSet_Icc
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k * ((t : ℂ) / p))))
  rw [hI]
  simp only [e]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  have := Complex.two_pi_I_ne_zero
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- By Fubini, `∫ r_m^k` is a product of one-variable integrals. -/
private lemma integral_averagingFun_pow_eq_prod (m k : ℕ) (hk : k ≠ 0) :
    ∫ t, averagingFun m t ^ k =
      ∏ p : {p : Fin (m + 1) // (p : ℕ).Prime},
        ((((p.val : ℕ) : ℂ) / (2 * Real.pi * Complex.I) *
          (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℕ)) - 1))⁻¹) ^ k *
        ((p.val : ℕ) / (2 * Real.pi * Complex.I * k) *
          (Complex.exp (2 * Real.pi * Complex.I * k / (p.val : ℕ)) - 1)) := by
  have : ∀ t : {p : Fin (m + 1) // (p : ℕ).Prime} → unitInterval, averagingFun m t ^ k =
      ∏ p, ((((p.val : ℕ) : ℂ) / (2 * Real.pi * Complex.I) *
        (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℕ)) - 1))⁻¹) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * (k * (((t p : ℝ) : ℂ) / (p.val : ℕ)))) := by
    intro t
    rw [averagingFun, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, ← Complex.exp_natCast_mul,
      ← Complex.exp_sum, Finset.mul_sum, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [this]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun (p : {p : Fin (m + 1) // (p : ℕ).Prime})
    (t : unitInterval) ↦ ((((p.val : ℕ) : ℂ) / (2 * Real.pi * Complex.I) *
        (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℕ)) - 1))⁻¹) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * (k * (((t : ℝ) : ℂ) / (p.val : ℕ)))))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, integral_exp_mul_div p.property.ne_zero hk]

/-- Property (i): `∫_Q r_m = 1`. -/
theorem integral_averagingFun (m : ℕ) : ∫ t, averagingFun m t = 1 := by
  have h := integral_averagingFun_pow_eq_prod m 1 one_ne_zero
  simp only [pow_one, Nat.cast_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one fun p _ ↦ inv_mul_cancel₀ fun h0 ↦ ?_
  have := norm_sinc_factor p.property.ne_zero
  rw [h0, norm_zero, eq_comm, abs_eq_zero] at this
  exact (sinc_pi_div_prime_pos ⟨_, p.property⟩).ne' this

/-- Property (ii): `∫_Q r_m^k = 0` for `k = 2, …, m`. -/
theorem integral_averagingFun_pow {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∫ t, averagingFun m t ^ k = 0 := by
  rw [integral_averagingFun_pow_eq_prod m k (by omega)]
  have hp := Nat.minFac_prime (n := k) (by omega)
  have hle := Nat.minFac_le (n := k) (by omega)
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨⟨k.minFac, by omega⟩, hp⟩) ?_
  obtain ⟨d, hd⟩ := k.minFac_dvd
  have hp0 : ((k.minFac : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : Complex.exp (2 * Real.pi * Complex.I * k / (k.minFac : ℕ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨d, ?_⟩
    have hkc : (k : ℂ) = (k.minFac : ℕ) * (d : ℕ) := by exact_mod_cast hd
    rw [Int.cast_natCast, div_eq_iff hp0]
    linear_combination (2 * Real.pi * Complex.I) * hkc
  simp only [this, sub_self, mul_zero]

/-- Property (iii): `|r_m(t)| ≤ κ`. -/
theorem norm_averagingFun_le (m : ℕ) (t : {p : Fin (m + 1) // (p : ℕ).Prime} → unitInterval) :
    ‖averagingFun m t‖ ≤ kappa := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ p, ((t p : ℝ) : ℂ) / (p.val : ℕ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * ∑ p, ((t p : ℝ) : ℂ) / (p.val : ℕ) =
      ((2 * Real.pi * ∑ p, (t p : ℝ) / (p.val : ℕ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [averagingFun, norm_mul, h1, mul_one, norm_prod]
  let f : {p : Fin (m + 1) // (p : ℕ).Prime} ↪ Nat.Primes :=
    ⟨fun p ↦ ⟨p.val, p.property⟩,
      fun p q h ↦ Subtype.ext (Fin.ext (congrArg Subtype.val h))⟩
  refine le_trans (le_of_eq ?_) (inv_prod_sinc_le_kappa (Finset.univ.map f))
  rw [Finset.prod_map, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [norm_inv, norm_sinc_factor p.property.ne_zero]
  exact congrArg _ (abs_of_pos (sinc_pi_div_prime_pos (f p)))

/-- **Lemma 1.** `‖T(P)‖_∞ ≤ κ^m ‖P‖_∞` for every `m`-homogeneous polynomial `P`. -/
theorem supNorm_tetrahedralPart_le [Finite σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    supNorm (tetrahedralPart P) ≤ kappa ^ m * supNorm P := by
  have := Fintype.ofFinite σ
  have := nonempty_polydisc σ
  have hκ : 0 < kappa := lt_of_lt_of_le one_pos one_le_kappa
  refine ciSup_le fun z ↦ ?_
  rw [eval_tetrahedralPart_eq_integral (norm_averagingFun_le m) (integral_averagingFun m)
    (fun k h2 hk ↦ integral_averagingFun_pow h2 hk) hP]
  refine (norm_integral_le_of_norm_le_const (C := kappa ^ m * supNorm P)
    (.of_forall fun t ↦ ?_)).trans (by simp)
  refine norm_eval_le_pow_mul_supNorm hP hκ fun i ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (z.property i).le).trans
    (norm_averagingFun_le _ _)

end SidonConstant
