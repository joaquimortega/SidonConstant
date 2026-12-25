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

The proof is the logarithmic Sobolev inequality of Gross on the discrete cube, `Ent(f²) ≤ 2 𝓔(f,
f)`, applied to `f = |X|`, for which `𝓔(f, f) ≤ m 𝔼|X|²`, and the inequality `log t ≤ t - 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public noncomputable section

namespace SidonConstant

/-- **The logarithmic Sobolev inequality for two points**: for `a, b ≥ 0` and `s = (a² + b²)/2`,
`(a² log a² + b² log b²)/2 - s log s ≤ (a - b)²/2`. -/
theorem two_point_logSobolev {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      (a ^ 2 + b ^ 2) / 2 * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  sorry

/-- **The logarithmic Sobolev inequality of Gross on the discrete cube** `{±1}^n` with the uniform
probability: `𝔼 f² log f² - 𝔼 f² log 𝔼 f² ≤ (1/2) ∑_i 𝔼 |f(ε) - f(ε^{(i)})|²`, where `ε^{(i)}` is
`ε` with the sign of the coordinate `i` changed. -/
theorem logSobolev_cube {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (𝔼 ε, f ε ^ 2 * Real.log (f ε ^ 2)) - (𝔼 ε, f ε ^ 2) * Real.log (𝔼 ε, f ε ^ 2) ≤
      1 / 2 * ∑ i, 𝔼 ε, (f ε - f (Function.update ε i (-ε i))) ^ 2 := by
  sorry

/-- Theorem 3 for the average over the discrete cube. -/
theorem hypercontractivity_cube {n : ℕ} (m : ℕ) (x : Finset (Fin n) → ℂ) :
    √(𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun i ↦ ((ε i : ℤ) : ℝ)‖ ^ 2) ≤
      Real.exp 1 ^ m * 𝔼 ε : Fin n → ℤˣ, ‖chaos m x fun i ↦ ((ε i : ℤ) : ℝ)‖ := by
  sorry

/-- **Theorem 3 (hypercontractivity).** Let `ε_i` be independent random variables with `ℙ(ε_i = 1) =
ℙ(ε_i = -1) = 1/2`, and let `X = ∑_{i_1 < ⋯ < i_m} x_{i_1, …, i_m} ε_{i_1} ⋯ ε_{i_m}` be a
homogeneous chaos of order `m` with complex coefficients. Then `(𝔼|X|²)^{1/2} ≤ e^m 𝔼|X|`. -/
theorem hypercontractivity {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ} (hε : ∀ i, AEMeasurable (ε i) μ)
    (hind : iIndepFun ε μ) (h1 : ∀ i, μ {ω | ε i ω = 1} = 1 / 2)
    (h2 : ∀ i, μ {ω | ε i ω = -1} = 1 / 2) (m : ℕ) (x : Finset ι → ℂ) :
    √(∫ ω, ‖chaos m x fun i ↦ ε i ω‖ ^ 2 ∂μ) ≤
      Real.exp 1 ^ m * ∫ ω, ‖chaos m x fun i ↦ ε i ω‖ ∂μ := by
  sorry

end SidonConstant
