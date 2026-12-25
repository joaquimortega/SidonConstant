/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs
public import BohnenblustHille.Polar

/-!
# Homogeneous polynomials and symmetric multilinear forms

Section 2 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: the polarization formula (5), the correspondence between
homogeneous polynomials and symmetric multilinear forms, `‖P‖_∞ ≤ ‖B‖_∞` and `|||P|||₁ = |||B|||₁`.
The inequality (6) of Harris is `BohnenblustHille.harris`.
-/

open MvPolynomial BohnenblustHille
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

variable {σ : Type*} [Fintype σ] {m : ℕ}

/-- `polarForm P` is the `m`-linear form with coefficients `b_β = c_α / h(β)`. -/
theorem polarForm_eq_multiForm (P : MvPolynomial σ ℂ) (z : Fin m → σ → ℂ) :
    polarForm P z = multiForm (polarCoeff P) z :=
  rfl

/-- `b_β = B(e^{β_1}, …, e^{β_m})`, where `e^i` is the canonical basis. -/
theorem multiForm_single [DecidableEq σ] (b : (Fin m → σ) → ℂ) (β : Fin m → σ) :
    multiForm b (fun k ↦ Pi.single (β k) 1) = b β := by
  sorry

/-- **The polarization formula (5)**:
`B(z⁽¹⁾, …, z⁽ᵐ⁾) = (2^m m!)⁻¹ ∑_{ε_i = ±1} ε_1 ⋯ ε_m P(∑ ε_i z⁽ⁱ⁾)`. -/
theorem polarization {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : Fin m → σ → ℂ) :
    polarForm P z = (1 / (2 ^ m * m ! : ℂ)) * ∑ ε : Fin m → ℤˣ,
      (∏ i, ((ε i : ℤ) : ℂ)) * eval (fun a ↦ ∑ i, ((ε i : ℤ) : ℂ) * z i a) P := by
  sorry

/-- Restricted to the diagonal, a symmetric `m`-linear form is an `m`-homogeneous polynomial, whose
associated symmetric form is the given one. -/
theorem exists_polarCoeff_eq (b : (Fin m → σ) → ℂ)
    (hb : ∀ (τ : Equiv.Perm (Fin m)) (β : Fin m → σ), b (β ∘ τ) = b β) :
    ∃ P : MvPolynomial σ ℂ, P.IsHomogeneous m ∧ polarCoeff P = b ∧
      ∀ z : σ → ℂ, eval z P = multiForm b fun _ ↦ z := by
  sorry

/-- `‖P‖_∞ ≤ ‖B‖_∞`. -/
theorem supNorm_le_formSupNorm {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    supNorm P ≤ formSupNorm (polarCoeff (m := m) P) := by
  sorry

/-- `|||P|||₁ = |||B|||₁`. -/
theorem coeffSum_eq_formCoeffSum {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    coeffSum P = formCoeffSum (polarCoeff (m := m) P) := by
  sorry

end SidonConstant
