/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Kappa
public import SidonConstant.Polarization

/-!
# The tetrahedral part of a homogeneous polynomial

Section 3 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455. **Lemma 1**: `‖T(P)‖_∞ ≤ κ^m ‖P‖_∞` for every
`m`-homogeneous polynomial `P` (`supNorm_tetrahedralPart_le`). The proof averages `P` over the
functions `r_m(t) = c_m exp(2πi ∑ t_k / p_k)`, which have mean `1` and whose powers of exponents
`2, …, m` have mean `0`.
-/

open MvPolynomial BohnenblustHille MeasureTheory

@[expose] public noncomputable section

namespace SidonConstant

variable {σ : Type*} {m : ℕ}

/-- The coefficients of the tetrahedral part. -/
theorem coeff_tetrahedralPart (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    (tetrahedralPart P).coeff α = if ∀ i ∈ α.support, α i ≤ 1 then P.coeff α else 0 := by
  sorry

/-- The tetrahedral part of an `m`-homogeneous polynomial is `m`-homogeneous. -/
theorem isHomogeneous_tetrahedralPart {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    (tetrahedralPart P).IsHomogeneous m := by
  sorry

/-- `|||P|||₁ = |||R(P)|||₁ + |||T(P)|||₁`. -/
theorem coeffSum_eq_add (P : MvPolynomial σ ℂ) :
    coeffSum P = coeffSum (remainderPart P) + coeffSum (tetrahedralPart P) := by
  sorry

/-- The multilinear form that corresponds to `T(P)` is `T(B)`. -/
theorem polarCoeff_tetrahedralPart (P : MvPolynomial σ ℂ) :
    polarCoeff (m := m) (tetrahedralPart P) = formTetrahedral (polarCoeff P) := by
  sorry

/-- The averaging argument of Lemma 1: if `r` is a bounded function on a probability space with
`∫ r = 1` and `∫ r^k = 0` for `k = 2, …, m`, then
`T(P)(z) = ∫ P(z_1 r(t¹), …, z_n r(tⁿ)) dμ(t¹) ⋯ dμ(tⁿ)`. -/
theorem eval_tetrahedralPart_eq_integral [Fintype σ] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → ℂ} (hr : AEStronglyMeasurable r μ) {K : ℝ}
    (hK : ∀ t, ‖r t‖ ≤ K) (h1 : ∫ t, r t ∂μ = 1) (h0 : ∀ k, 2 ≤ k → k ≤ m → ∫ t, r t ^ k ∂μ = 0)
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : σ → ℂ) :
    eval z (tetrahedralPart P) =
      ∫ t : σ → Ω, eval (fun i ↦ z i * r (t i)) P ∂(Measure.pi fun _ ↦ μ) := by
  sorry

/-- The function `r_m` on the cube `Q = [0, 1]^{ϖ(m)}`, whose coordinates are indexed by the primes
`p ≤ m`: `r_m(t) = c_m exp(2πi ∑ t_p / p)`, `c_m = ∏ ((p / (2πi)) (e^{2πi/p} - 1))⁻¹`. -/
def averagingFun (m : ℕ) (t : {p : Fin (m + 1) // (p : ℕ).Prime} → unitInterval) : ℂ :=
  (∏ p : {p : Fin (m + 1) // (p : ℕ).Prime},
    ((p.val : ℕ) / (2 * Real.pi * Complex.I) *
      (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℕ)) - 1))⁻¹) *
  Complex.exp (2 * Real.pi * Complex.I * ∑ p, ((t p : ℝ) : ℂ) / (p.val : ℕ))

/-- Property (i): `∫_Q r_m = 1`. -/
theorem integral_averagingFun (m : ℕ) : ∫ t, averagingFun m t = 1 := by
  sorry

/-- Property (ii): `∫_Q r_m^k = 0` for `k = 2, …, m`. -/
theorem integral_averagingFun_pow {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∫ t, averagingFun m t ^ k = 0 := by
  sorry

/-- Property (iii): `|r_m(t)| ≤ κ`. -/
theorem norm_averagingFun_le (m : ℕ) (t : {p : Fin (m + 1) // (p : ℕ).Prime} → unitInterval) :
    ‖averagingFun m t‖ ≤ kappa := by
  sorry

/-- **Lemma 1.** `‖T(P)‖_∞ ≤ κ^m ‖P‖_∞` for every `m`-homogeneous polynomial `P`. -/
theorem supNorm_tetrahedralPart_le [Finite σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    supNorm (tetrahedralPart P) ≤ kappa ^ m * supNorm P := by
  sorry

end SidonConstant
