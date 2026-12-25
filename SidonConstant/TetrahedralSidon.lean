/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Hypercontractivity
public import SidonConstant.Tetrahedral

/-!
# The coefficients of the tetrahedral part

**Lemma 3** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `|||T(B)|||₁ ≤ (eκ)^m binom(n-1, m-1)^{1/2} ‖P‖_∞`
(`formCoeffSum_tetrahedral_le`). The coefficients are grouped by the first index; the Cauchy–Schwarz
inequality and Theorem 3 are applied in the other `m - 1`, and then the inequality (6) of Harris and
Lemma 1.
-/

open MvPolynomial BohnenblustHille
open scoped BigOperators

@[expose] public noncomputable section

namespace SidonConstant

section Grouping

variable {k n : ℕ}

/-- The sum of the coefficients `a (i, γ)` over the injective enumerations `γ` of the set `s`. -/
private def groupedCoeff (a : (Fin (k + 1) → Fin n) → ℂ) (i : Fin n) (s : Finset (Fin n)) : ℂ :=
  ∑ γ : Fin k → Fin n with Function.Injective γ ∧ Finset.univ.image γ = s, a (Fin.cons i γ)

/-- Step 1: a sum over all `γ` of terms which vanish for non-injective `γ` is grouped by the image
of `γ`. -/
private lemma sum_eq_sum_powersetCard_fiber {M : Type*} [AddCommMonoid M]
    (f : (Fin k → Fin n) → M) (hf : ∀ γ, ¬ Function.Injective γ → f γ = 0) :
    ∑ γ, f γ = ∑ s ∈ Finset.univ.powersetCard k,
      ∑ γ : Fin k → Fin n with Function.Injective γ ∧ Finset.univ.image γ = s, f γ := by
  rw [← Finset.sum_filter_of_ne (p := Function.Injective)
      fun γ _ h ↦ by_contra fun hγ ↦ h (hf γ hγ),
    ← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin k → Fin n ↦ Finset.univ.image γ)
      (t := Finset.univ.powersetCard k)]
  · simp_rw [Finset.filter_filter]
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    rw [Finset.mem_powersetCard_univ, Finset.card_image_of_injective _ hγ.2, Finset.card_univ,
      Fintype.card_fin]

/-- A coefficient which vanishes outside the injective indices vanishes at `(i, γ)` if `γ` is not
injective. -/
private lemma apply_cons_of_not_injective {a : (Fin (k + 1) → Fin n) → ℂ}
    (h0 : ∀ β, ¬ Function.Injective β → a β = 0) (i : Fin n) {γ : Fin k → Fin n}
    (hγ : ¬ Function.Injective γ) : a (Fin.cons i γ) = 0 :=
  h0 _ fun h ↦ hγ (Fin.cons_injective_iff.1 h).2

/-- Step 1: the chaos with coefficients `groupedCoeff a i` is the form with first index `i`. -/
private lemma chaos_groupedCoeff {a : (Fin (k + 1) → Fin n) → ℂ}
    (h0 : ∀ β, ¬ Function.Injective β → a β = 0) (i : Fin n) (ε : Fin n → ℝ) :
    chaos k (groupedCoeff a i) ε = ∑ γ : Fin k → Fin n, a (Fin.cons i γ) * ∏ l, (ε (γ l) : ℂ) := by
  rw [sum_eq_sum_powersetCard_fiber]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [groupedCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hinj, rfl⟩ := (Finset.mem_filter.1 hγ).2
    rw [Finset.prod_image hinj.injOn]
  · intro γ hγ
    rw [apply_cons_of_not_injective h0 i hγ, zero_mul]

/-- Step 1: if `a (i, γ)` depends only on the image of `γ`, the norms of the grouped coefficients
add up to the sum of the norms of the coefficients. -/
private lemma sum_norm_cons_eq {a : (Fin (k + 1) → Fin n) → ℂ}
    (h0 : ∀ β, ¬ Function.Injective β → a β = 0)
    (hsym : ∀ i (γ γ' : Fin k → Fin n), Function.Injective γ → Function.Injective γ' →
      Finset.univ.image γ = Finset.univ.image γ' → a (Fin.cons i γ) = a (Fin.cons i γ'))
    (i : Fin n) :
    ∑ γ : Fin k → Fin n, ‖a (Fin.cons i γ)‖ =
      ∑ s ∈ Finset.univ.powersetCard k, ‖groupedCoeff a i s‖ := by
  rw [sum_eq_sum_powersetCard_fiber]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [groupedCoeff]
    set F := Finset.univ.filter
      fun γ : Fin k → Fin n ↦ Function.Injective γ ∧ Finset.univ.image γ = s with hF
    rcases F.eq_empty_or_nonempty with h | ⟨γ₀, hγ₀⟩
    · simp [h]
    have h : ∀ γ ∈ F, a (Fin.cons i γ) = a (Fin.cons i γ₀) := by
      intro γ hγ
      rw [hF, Finset.mem_filter] at hγ hγ₀
      exact hsym i γ γ₀ hγ.2.1 hγ₀.2.1 (hγ.2.2.trans hγ₀.2.2.symm)
    rw [Finset.sum_congr rfl h, Finset.sum_congr rfl fun γ hγ ↦ congrArg norm (h γ hγ),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast]
  · intro γ hγ
    rw [apply_cons_of_not_injective h0 i hγ, norm_zero]

/-- Step 2: the Cauchy-Schwarz inequality over the `binom(n - 1, k)` sets which do not contain
`i`. -/
private lemma sum_norm_groupedCoeff_le {a : (Fin (k + 1) → Fin n) → ℂ}
    (h0 : ∀ β, ¬ Function.Injective β → a β = 0) (i : Fin n) :
    ∑ s ∈ Finset.univ.powersetCard k, ‖groupedCoeff a i s‖ ≤
      √((n - 1).choose k) * √(∑ s ∈ Finset.univ.powersetCard k, ‖groupedCoeff a i s‖ ^ 2) := by
  set S := (Finset.univ.erase i).powersetCard k with hS
  have hsub : S ⊆ Finset.univ.powersetCard k :=
    Finset.powersetCard_mono (Finset.erase_subset _ _)
  have hzero : ∀ s ∈ Finset.univ.powersetCard k, s ∉ S → ‖groupedCoeff a i s‖ = 0 := by
    intro s hs hsS
    have hi : i ∈ s := by
      by_contra hi
      refine hsS (Finset.mem_powersetCard.2 ⟨fun x hx ↦ ?_, (Finset.mem_powersetCard.1 hs).2⟩)
      exact Finset.mem_erase.2 ⟨fun h ↦ hi (h ▸ hx), Finset.mem_univ x⟩
    rw [norm_eq_zero, groupedCoeff]
    refine Finset.sum_eq_zero fun γ hγ ↦ h0 _ fun h ↦ ?_
    obtain ⟨-, hs⟩ := (Finset.mem_filter.1 hγ).2
    rw [← hs, Finset.mem_image] at hi
    obtain ⟨l, -, hl⟩ := hi
    exact (Fin.cons_injective_iff.1 h).1 ⟨l, hl⟩
  have hcard : S.card = (n - 1).choose k := by
    rw [hS, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_subset hsub hzero, ← hcard]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _))
    (Real.sqrt_nonneg _))
  simpa using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ 1) fun s ↦ ‖groupedCoeff a i s‖

/-- Step 3: orthogonality and Theorem 3. -/
private lemma sqrt_sum_sq_groupedCoeff_le (a : (Fin (k + 1) → Fin n) → ℂ) (i : Fin n) :
    √(∑ s ∈ Finset.univ.powersetCard k, ‖groupedCoeff a i s‖ ^ 2) ≤
      Real.exp 1 ^ k *
        𝔼 ε : Fin n → ℤˣ, ‖chaos k (groupedCoeff a i) fun j ↦ ((ε j : ℤ) : ℝ)‖ := by
  rw [← expect_norm_chaos_sq]
  exact hypercontractivity_cube _ _

end Grouping

/-- The coefficients of `T(B)` vanish outside the injective indices. -/
private lemma formTetrahedral_apply_of_not_injective {σ : Type*} {m : ℕ} (b : (Fin m → σ) → ℂ)
    (β : Fin m → σ) (hβ : ¬ Function.Injective β) : formTetrahedral b β = 0 :=
  Set.indicator_of_notMem (s := {β | Function.Injective β}) hβ _

/-- The coefficients of `T(B)` at `(i, γ)` depend only on the image of the injective `γ`. -/
private lemma formTetrahedral_polarCoeff_cons_congr {k n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) (γ γ' : Fin k → Fin n) (hγ : Function.Injective γ) (hγ' : Function.Injective γ')
    (h : Finset.univ.image γ = Finset.univ.image γ') :
    formTetrahedral (polarCoeff P) (Fin.cons i γ) =
      formTetrahedral (polarCoeff P) (Fin.cons i γ') := by
  have hexp : indexExponent (Fin.cons i γ : Fin (k + 1) → Fin n) =
      indexExponent (Fin.cons i γ' : Fin (k + 1) → Fin n) := by
    simp only [indexExponent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.sum_image (f := fun x ↦ Finsupp.single x 1) hγ.injOn, h,
      Finset.sum_image hγ'.injOn]
  have hrange : Set.range γ = Set.range γ' := by
    simpa using congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) h
  have hmem : Function.Injective (Fin.cons i γ : Fin (k + 1) → Fin n) ↔
      Function.Injective (Fin.cons i γ' : Fin (k + 1) → Fin n) := by
    simp only [Fin.cons_injective_iff, hrange, hγ, hγ']
  simp only [formTetrahedral, Set.indicator_apply, Set.mem_ofPred_eq, hmem,
    polarCoeff_congr P hexp]

/-- Step 4: for every point `ε` of the cube there is `λ` in the polydisc such that
`∑_i |chaos| = T(B)(λ, ε, …, ε)`. -/
private lemma exists_sum_norm_chaos_eq_norm_polarForm {k n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (ε : Fin n → ℤˣ) :
    ∃ lam : Fin n → ℂ, (∀ i, ‖lam i‖ ≤ 1) ∧
      ∑ i, ‖chaos k (groupedCoeff (formTetrahedral (polarCoeff (m := k + 1) P)) i)
          fun j ↦ ((ε j : ℤ) : ℝ)‖ =
        ‖polarForm (tetrahedralPart P) (Function.update
          (fun (_ : Fin (k + 1)) j ↦ (((ε j : ℤ) : ℝ) : ℂ)) 0 lam)‖ := by
  set a := formTetrahedral (polarCoeff (m := k + 1) P) with ha
  set X : Fin n → ℂ := fun i ↦ chaos k (groupedCoeff a i) fun j ↦ ((ε j : ℤ) : ℝ) with hX
  change ∃ lam : Fin n → ℂ, _ ∧ ∑ i, ‖X i‖ = _
  set lam : Fin n → ℂ := fun i ↦ starRingEnd ℂ (X i) / ‖X i‖ with hlam
  have h0 : ∀ β, ¬ Function.Injective β → a β = 0 := formTetrahedral_apply_of_not_injective _
  have hlamX : ∀ i, lam i * X i = ‖X i‖ := by
    intro i
    rcases eq_or_ne (X i) 0 with h | h
    · simp [h]
    have h' : (‖X i‖ : ℂ) ≠ 0 := by simpa using h
    rw [hlam, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h', mul_one]
  refine ⟨lam, fun i ↦ by simpa [hlam] using div_self_le_one ‖X i‖, ?_⟩
  have hsum : polarForm (tetrahedralPart P) (Function.update
      (fun (_ : Fin (k + 1)) j ↦ (((ε j : ℤ) : ℝ) : ℂ)) 0 lam) = ((∑ i, ‖X i‖ : ℝ) : ℂ) := by
    rw [polarForm, polarCoeff_tetrahedralPart, ← ha, ← (Fin.consEquiv fun _ ↦ Fin n).sum_comp,
      Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hlamX, hX]
    dsimp only
    rw [chaos_groupedCoeff h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
    ring
  rw [hsum, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- Step 5: the factor in the inequality of Harris is at most `e`. -/
private lemma harris_factor_le_exp_one (k : ℕ) :
    (1 + 1 / (((k + 1 : ℕ) : ℝ) - 1)) ^ (k + 1 - 1) ≤ Real.exp 1 := by
  rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel_right]
  refine (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / (k : ℝ)))) k).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, one_div]
  exact mul_inv_le_one

/-- Steps 5 and 6: the inequality of Harris and Lemma 1 bound the sum of Step 4. -/
private lemma sum_norm_chaos_groupedCoeff_le {k n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous (k + 1)) (ε : Fin n → ℤˣ) :
    ∑ i, ‖chaos k (groupedCoeff (formTetrahedral (polarCoeff (m := k + 1) P)) i)
        fun j ↦ ((ε j : ℤ) : ℝ)‖ ≤
      Real.exp 1 * (kappa ^ (k + 1) * supNorm P) := by
  obtain ⟨lam, hlam, h⟩ := exists_sum_norm_chaos_eq_norm_polarForm (k := k) P ε
  have hε : ∀ j, ‖(((ε j : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
    intro j
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  rw [h]
  exact (norm_polarForm_update_le (isHomogeneous_tetrahedralPart hP) 0 hε hlam).trans
    (mul_le_mul (harris_factor_le_exp_one k) (supNorm_tetrahedralPart_le hP)
      (supNorm_nonneg _) (Real.exp_pos 1).le)

/-- Lemma 3 for `m = 0`: the form is a constant. -/
private lemma formCoeffSum_tetrahedral_zero_le {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    formCoeffSum (formTetrahedral (polarCoeff (m := 0) P)) ≤ supNorm P := by
  have hcard (β : Fin 0 → Fin n) : classCard β = 1 := by
    have : Nonempty {j : Fin 0 → Fin n // ∃ τ : Equiv.Perm (Fin 0), β ∘ τ = j} :=
      ⟨⟨β, 1, rfl⟩⟩
    exact Nat.card_of_subsingleton (Classical.arbitrary _)
  have hβ : Function.Injective (default : Fin 0 → Fin n) := Function.injective_of_subsingleton _
  rw [formCoeffSum, Fintype.sum_unique, formTetrahedral,
    Set.indicator_of_mem (s := {β | Function.Injective β}) hβ, polarCoeff, hcard]
  simpa using norm_coeff_le_supNorm P (indexExponent (default : Fin 0 → Fin n))

/-- **Lemma 3.** `|||T(B)|||₁ ≤ (eκ)^m binom(n-1, m-1)^{1/2} ‖P‖_∞` for every homogeneous polynomial
`P` of degree `m` in `n` variables with associated form `B` (the paper supposes `m < n`, which is
not needed). -/
theorem formCoeffSum_tetrahedral_le {m n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    formCoeffSum (formTetrahedral (polarCoeff (m := m) P)) ≤
      (Real.exp 1 * kappa) ^ m * √((n - 1).choose (m - 1)) * supNorm P := by
  obtain _ | k := m
  · simpa using formCoeffSum_tetrahedral_zero_le P
  set a := formTetrahedral (polarCoeff (m := k + 1) P)
  have h0 : ∀ β, ¬ Function.Injective β → a β = 0 := formTetrahedral_apply_of_not_injective _
  have hi : ∀ i, ∑ γ : Fin k → Fin n, ‖a (Fin.cons i γ)‖ ≤
      √((n - 1).choose k) * (Real.exp 1 ^ k *
        𝔼 ε : Fin n → ℤˣ, ‖chaos k (groupedCoeff a i) fun j ↦ ((ε j : ℤ) : ℝ)‖) := by
    intro i
    rw [sum_norm_cons_eq h0 (formTetrahedral_polarCoeff_cons_congr P)]
    exact (sum_norm_groupedCoeff_le h0 i).trans
      (mul_le_mul_of_nonneg_left (sqrt_sum_sq_groupedCoeff_le a i) (Real.sqrt_nonneg _))
  rw [formCoeffSum, ← (Fin.consEquiv fun _ ↦ Fin n).sum_comp, Fintype.sum_prod_type,
    Nat.add_sub_cancel]
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun ε _ ↦ sum_norm_chaos_groupedCoeff_le hP ε)
    (by positivity)) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [mul_pow, pow_succ (Real.exp 1)]
  ring

end SidonConstant
