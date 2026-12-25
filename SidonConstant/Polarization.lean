/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs
public import BohnenblustHille.Polar
public import TauCeti.Data.Fintype.Card.Embedding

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
  rw [multiForm, Finset.sum_eq_single β]
  · simp
  · intro γ _ h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · simp

/-- Expansion of `P(∑ᵢ cᵢ z⁽ⁱ⁾)` by the multilinearity of the form of `P`. -/
private lemma eval_sum_eq_sum_polarForm {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m)
    (c : Fin m → ℂ) (z : Fin m → σ → ℂ) :
    eval (fun a ↦ ∑ i, c i * z i a) P =
      ∑ g : Fin m → Fin m, (∏ k, c (g k)) * polarForm P (fun k ↦ z (g k)) := by
  rw [← polarForm_diag hP, polarForm]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [polarForm, Finset.mul_sum, Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- The sum over the signs of `∏ᵢ εᵢ ∏ₖ ε_{g k}` is `2^m` if `g` is injective and `0` otherwise. -/
private lemma sum_prod_sign_mul_prod_sign_comp (g : Fin m → Fin m) :
    ∑ ε : Fin m → ℤˣ, (∏ i, ((ε i : ℤ) : ℂ)) * ∏ k, ((ε (g k) : ℤ) : ℂ) =
      if Function.Injective g then 2 ^ m else 0 := by
  split_ifs with hg
  · have hb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
    have h1 (ε : Fin m → ℤˣ) :
        (∏ i, ((ε i : ℤ) : ℂ)) * ∏ k, ((ε (g k) : ℤ) : ℂ) = 1 := by
      have h : ∏ k, ((ε (g k) : ℤ) : ℂ) = ∏ i, ((ε i : ℤ) : ℂ) :=
        Fintype.prod_bijective g hb _ _ fun _ ↦ rfl
      rw [h, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp [h1]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ k, g k ≠ i₀ := by
      by_contra! h
      exact hg (Finite.injective_iff_surjective.mpr h)
    set δ : Fin m → ℤˣ := Pi.mulSingle i₀ (-1) with hδ
    set f : (Fin m → ℤˣ) → ℂ := fun ε ↦
      (∏ i, ((ε i : ℤ) : ℂ)) * ∏ k, ((ε (g k) : ℤ) : ℂ) with hf
    have hneg (ε : Fin m → ℤˣ) : f (δ * ε) = -f ε := by
      have h1 : ∏ i, (((δ * ε) i : ℤ) : ℂ) = -∏ i, ((ε i : ℤ) : ℂ) := by
        have h2 : ∏ i, ((δ i : ℤ) : ℂ) = -1 := by
          rw [Fintype.prod_eq_single i₀ fun i hi ↦ by simp [hδ, hi]]
          simp [hδ]
        simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul, Finset.prod_mul_distrib, h2,
          neg_one_mul]
      have h3 : ∏ k, (((δ * ε) (g k) : ℤ) : ℂ) = ∏ k, ((ε (g k) : ℤ) : ℂ) :=
        Finset.prod_congr rfl fun k _ ↦ by simp [hδ, hi₀ k]
      simp only [hf, h1, h3, neg_mul]
    have h : ∑ ε, f ε = -∑ ε, f ε := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft δ) f]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ε _ ↦ hneg ε
    exact CharZero.eq_neg_self_iff.mp h

/-- **The polarization formula (5)**:
`B(z⁽¹⁾, …, z⁽ᵐ⁾) = (2^m m!)⁻¹ ∑_{ε_i = ±1} ε_1 ⋯ ε_m P(∑ ε_i z⁽ⁱ⁾)`. -/
theorem polarization {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : Fin m → σ → ℂ) :
    polarForm P z = (1 / (2 ^ m * m ! : ℂ)) * ∑ ε : Fin m → ℤˣ,
      (∏ i, ((ε i : ℤ) : ℂ)) * eval (fun a ↦ ∑ i, ((ε i : ℤ) : ℂ) * z i a) P := by
  have hterm (g : Fin m → Fin m) :
      (∑ ε : Fin m → ℤˣ, (∏ i, ((ε i : ℤ) : ℂ)) *
        ((∏ k, ((ε (g k) : ℤ) : ℂ)) * polarForm P (fun k ↦ z (g k)))) =
      if Function.Injective g then 2 ^ m * polarForm P z else 0 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, sum_prod_sign_mul_prod_sign_comp]
    split_ifs with hg
    · have hb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
      exact congrArg _ (polarForm_comp_perm P z (Equiv.ofBijective g hb))
    · exact zero_mul _
  have hcard : (Finset.univ.filter fun g : Fin m → Fin m ↦ Function.Injective g).card = m ! := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_injective, Fintype.card_fin,
      Nat.descFactorial_self]
  simp_rw [eval_sum_eq_sum_polarForm hP, Finset.mul_sum (Finset.univ : Finset (Fin m → Fin m))]
  rw [Finset.sum_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  have : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp

/-- Restricted to the diagonal, a symmetric `m`-linear form is an `m`-homogeneous polynomial, whose
associated symmetric form is the given one. -/
theorem exists_polarCoeff_eq (b : (Fin m → σ) → ℂ)
    (hb : ∀ (τ : Equiv.Perm (Fin m)) (β : Fin m → σ), b (β ∘ τ) = b β) :
    ∃ P : MvPolynomial σ ℂ, P.IsHomogeneous m ∧ polarCoeff P = b ∧
      ∀ z : σ → ℂ, eval z P = multiForm b fun _ ↦ z := by
  classical
  refine ⟨∑ β, monomial (indexExponent β) (b β),
    IsHomogeneous.sum _ _ _ fun β _ ↦ isHomogeneous_monomial _ (degree_indexExponent β), ?_, ?_⟩
  · funext β
    have hc : (∑ γ, monomial (indexExponent γ) (b γ) : MvPolynomial σ ℂ).coeff (indexExponent β) =
        classCard β * b β := by
      rw [coeff_sum]
      simp only [coeff_monomial]
      rw [← Finset.sum_filter, ← card_fiber, ← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun γ hγ ↦ ?_
      obtain ⟨τ, hτ⟩ := (exists_perm_comp_eq_iff β γ).mpr (Finset.mem_filter.mp hγ).2.symm
      rw [← hτ, hb]
    have h0 : (classCard β : ℂ) ≠ 0 := by exact_mod_cast (classCard_pos β).ne'
    rw [polarCoeff, hc, mul_div_cancel_left₀ _ h0]
  · intro z
    rw [map_sum, multiForm]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [eval_monomial, prod_apply_eq]

/-- On the polydisc `|B(z⁽¹⁾, …, z⁽ᵐ⁾)| ≤ |||B|||₁`, so the supremum `‖B‖_∞` is finite. -/
private lemma norm_multiForm_le_formCoeffSum (b : (Fin m → σ) → ℂ) (z : Fin m → σ → ℂ)
    (hz : ∀ k i, ‖z k i‖ ≤ 1) : ‖multiForm b z‖ ≤ formCoeffSum b := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hz k _)

/-- The polydisc is not empty, since it contains `0`. -/
theorem nonempty_polydisc (σ : Type*) : Nonempty (polydisc σ) :=
  ⟨⟨0, by simp [polydisc]⟩⟩

/-- `‖P‖_∞ ≤ ‖B‖_∞`. -/
theorem supNorm_le_formSupNorm {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    supNorm P ≤ formSupNorm (polarCoeff (m := m) P) := by
  have := nonempty_polydisc σ
  refine ciSup_le fun z ↦ ?_
  rw [← polarForm_diag hP]
  refine le_ciSup (f := fun z : Fin m → polydisc σ ↦
    ‖multiForm (polarCoeff P) fun k ↦ (z k : σ → ℂ)‖) ⟨formCoeffSum (polarCoeff (m := m) P), ?_⟩
    (fun _ ↦ z)
  rintro _ ⟨w, rfl⟩
  exact norm_multiForm_le_formCoeffSum _ _ fun k i ↦ ((w k).property i).le

/-- `|||P|||₁ = |||B|||₁`. -/
theorem coeffSum_eq_formCoeffSum {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) :
    coeffSum P = formCoeffSum (polarCoeff (m := m) P) := by
  rw [coeffSum, sum_support_eq_sum_index hP (fun α ↦ ‖P.coeff α‖) (by simp), formCoeffSum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp [polarCoeff, div_eq_inv_mul]

end SidonConstant
