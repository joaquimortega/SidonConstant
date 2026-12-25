/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polydisc
public import TauCeti.Data.Sym.Basic
public import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# The symmetric multilinear form of a homogeneous polynomial

Section 2 of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The
Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2)
**174** (2011), 485–497: index sets, the symmetric `m`-linear form `B` of an `m`-homogeneous
polynomial `P` (`polarForm`), and the inequality (13) of L. A. Harris (`harris`).

Sums over the monomials are rewritten as sums over the indices (`sum_support_eq_sum_index`), from
which `B(z, …, z) = P(z)` follows. For (13), the polynomial `t ↦ P(∑ r_j t_j z⁽ʲ⁾)` with the
weights `r_j = m_j / m` is bounded by `‖P‖_∞` on the torus, and the wanted value of `B` is read
from one of its coefficients.
-/

open MvPolynomial
open scoped Nat

@[expose] public noncomputable section

namespace BohnenblustHille

variable {σ : Type*} {m : ℕ}

/-- Two indices are equivalent, `i ∼ j`, if and only if they give the same monomial. -/
theorem exists_perm_comp_eq_iff (i j : Fin m → σ) :
    (∃ τ : Equiv.Perm (Fin m), i ∘ τ = j) ↔ indexExponent i = indexExponent j :=
  Sym.ofFn_eq_ofFn_iff.symm.trans Sym.sum_single_eq_sum_single_iff.symm

/-- The set of rearrangements of an index is finite. -/
private instance finite_class (i : Fin m → σ) :
    Finite {j : Fin m → σ // ∃ τ : Equiv.Perm (Fin m), i ∘ τ = j} :=
  Set.finite_range (fun τ : Equiv.Perm (Fin m) ↦ i ∘ τ)

/-- The number `|i|` of rearrangements of an index is positive. -/
theorem classCard_pos (i : Fin m → σ) : 0 < classCard i :=
  haveI : Nonempty {j : Fin m → σ // ∃ τ : Equiv.Perm (Fin m), i ∘ τ = j} := ⟨⟨i, 1, rfl⟩⟩
  Nat.card_pos

/-- `|i|` depends only on the monomial of `i`. -/
theorem classCard_congr {i j : Fin m → σ} (h : indexExponent i = indexExponent j) :
    classCard i = classCard j :=
  Nat.card_congr (Equiv.subtypeEquivRight fun l ↦ by
    rw [exists_perm_comp_eq_iff, exists_perm_comp_eq_iff, h])

/-- The monomial of `i` is `z_{i_k}` times the monomial of `i^k`. -/
theorem indexExponent_eq_single_add (i : Fin (m + 1) → σ) (k : Fin (m + 1)) :
    indexExponent i = Finsupp.single (i k) 1 + indexExponent (k.removeNth i) := by
  simp only [indexExponent, Fin.sum_univ_succAbove _ k, Fin.removeNth]

/-- The monomial of an index of length `m` has degree `m`. -/
theorem degree_indexExponent (i : Fin m → σ) : (indexExponent i).degree = m := by
  simp [indexExponent, map_sum]

/-- `z_{i_1} ⋯ z_{i_m}` is the value at `z` of the monomial of `i`. -/
theorem prod_apply_eq (z : σ → ℂ) (i : Fin m → σ) :
    ∏ k, z (i k) = (indexExponent i).prod fun a n ↦ z a ^ n := by
  rw [indexExponent, ← Finsupp.prod_finsetSum_index (by simp) (by simp [pow_add])]
  simp

/-- `|i| ≤ m |i^k|`, where `i^k` is the index `i` without its `k`-th entry. -/
theorem classCard_le_mul_classCard_removeNth (i : Fin (m + 1) → σ) (k : Fin (m + 1)) :
    classCard i ≤ (m + 1) * classCard (k.removeNth i) := by
  have hex (j : {j : Fin (m + 1) → σ // ∃ τ : Equiv.Perm (Fin (m + 1)), i ∘ τ = j}) :
      ∃ l, j.val l = i k := by
    obtain ⟨j, τ, rfl⟩ := j
    exact ⟨τ.symm k, by simp⟩
  choose l hl using hex
  have hcl (j) : ∃ τ : Equiv.Perm (Fin m), k.removeNth i ∘ τ = (l j).removeNth j.val := by
    rw [exists_perm_comp_eq_iff]
    have h := (exists_perm_comp_eq_iff i j.val).1 j.property
    rw [indexExponent_eq_single_add i k, indexExponent_eq_single_add j.val (l j), hl] at h
    exact add_left_cancel h
  let F : {j : Fin (m + 1) → σ // ∃ τ : Equiv.Perm (Fin (m + 1)), i ∘ τ = j} →
      Fin (m + 1) × {j : Fin m → σ // ∃ τ : Equiv.Perm (Fin m), k.removeNth i ∘ τ = j} :=
    fun j ↦ (l j, ⟨(l j).removeNth j.val, hcl j⟩)
  have hF : Function.Injective F := by
    intro j j' h
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
    refine Subtype.ext ?_
    rw [← Fin.insertNth_self_removeNth (l j) j.val, ← Fin.insertNth_self_removeNth (l j') j'.val,
      hl, hl, h.2, h.1]
  calc classCard i ≤ _ := Nat.card_le_card_of_injective F hF
    _ = _ := by rw [Nat.card_prod, Nat.card_fin]; rfl

/-- `|i| ∏ μ_j! = m!`. -/
private lemma classCard_mul_prod_factorial {k : ℕ} (g : Fin m → Fin k) :
    classCard g * ∏ j, (Fintype.card {l // g l = j})! = m ! := by
  have h := TauCeti.natCard_orbit_mul_natCard_fiberSubgroup g
  rw [TauCeti.natCard_fiberSubgroup, Nat.card_fin] at h
  rw [← h]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun l ↦
      TauCeti.mem_orbit_domMulAct_iff.symm)
  · simp only [Fintype.card_subtype]

/-- `b_i` depends only on the monomial of `i`. -/
theorem polarCoeff_congr (P : MvPolynomial σ ℂ) {i j : Fin m → σ}
    (h : indexExponent i = indexExponent j) : polarCoeff P i = polarCoeff P j := by
  rw [polarCoeff, polarCoeff, h, classCard_congr h]

/-- Every monomial of degree `m` is the monomial of an index of length `m`. -/
private lemma exists_indexExponent_eq {α : σ →₀ ℕ} (h : α.degree = m) :
    ∃ i : Fin m → σ, indexExponent i = α := by
  classical
  have hc : (Finsupp.toMultiset α).card = m := by
    rw [Finsupp.card_toMultiset]; exact h
  obtain ⟨i, hi⟩ := Sym.ofFn_surjective (⟨Finsupp.toMultiset α, hc⟩ : Sym σ m)
  refine ⟨i, Finsupp.ext fun a ↦ ?_⟩
  have h2 := congrArg (Multiset.count a) (congrArg Subtype.val hi)
  rw [Finsupp.count_toMultiset] at h2
  rw [← h2]
  refine Eq.trans ?_ (Sym.count_coe_ofFn i a).symm
  rw [indexExponent, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ ↦ Finsupp.single_apply

/-- There are `|i|` indices with the same monomial as `i`. -/
theorem card_fiber [Fintype σ] [DecidableEq σ] (i : Fin m → σ) :
    (Finset.univ.filter fun j : Fin m → σ ↦ indexExponent j = indexExponent i).card =
      classCard i := by
  rw [classCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, exists_perm_comp_eq_iff, eq_comm]

/-- The monomials of an `m`-homogeneous polynomial are those of the indices of length `m`: a sum
over the exponents becomes a sum over the indices, divided by `|i|`. -/
theorem sum_support_eq_sum_index [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (F : (σ →₀ ℕ) → E)
    (hF : ∀ α, P.coeff α = 0 → F α = 0) :
    ∑ α ∈ P.support, F α =
      ∑ i : Fin m → σ, (classCard i : ℝ)⁻¹ • F (indexExponent i) := by
  classical
  have hfib (α : σ →₀ ℕ) (hα : α ∈ P.support) :
      ∑ i : Fin m → σ with indexExponent i = α, (classCard i : ℝ)⁻¹ • F (indexExponent i) =
        F α := by
    have hd : α.degree = m := (hP.degree_eq_sum_deg_support hα).symm
    obtain ⟨i, rfl⟩ := exists_indexExponent_eq hd
    rw [Finset.sum_congr rfl (g := fun _ ↦ (classCard i : ℝ)⁻¹ • F (indexExponent i))
      fun j hj ↦ by rw [classCard_congr (Finset.mem_filter.1 hj).2, (Finset.mem_filter.1 hj).2],
      Finset.sum_const, card_fiber, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast (classCard_pos i).ne'), one_smul]
  rw [← Finset.sum_congr rfl hfib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m → σ ↦ indexExponent i ∈ P.support), Finset.sum_eq_zero (s := Finset.univ.filter
      fun i : Fin m → σ ↦ indexExponent i ∉ P.support), add_zero,
    ← Finset.sum_fiberwise_of_maps_to (t := P.support) (g := indexExponent)
      (fun i hi ↦ (Finset.mem_filter.1 hi).2)]
  · refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ hα, h⟩, fun h ↦ h.2⟩
  · intro i hi
    rw [hF _ (notMem_support_iff.1 (Finset.mem_filter.1 hi).2), smul_zero]

/-- The form `B` is symmetric. -/
theorem polarForm_comp_perm [Fintype σ] (P : MvPolynomial σ ℂ) (z : Fin m → σ → ℂ)
    (τ : Equiv.Perm (Fin m)) : polarForm P (z ∘ τ) = polarForm P z := by
  rw [polarForm, polarForm, ← (Equiv.arrowCongr τ.symm (Equiv.refl σ)).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (Equiv.arrowCongr τ.symm (Equiv.refl σ)) i = i ∘ τ := by ext; simp
  rw [h, ← polarCoeff_congr P ((exists_perm_comp_eq_iff i (i ∘ τ)).1 ⟨τ, rfl⟩)]
  congr 1
  exact Equiv.prod_comp τ fun k ↦ z k (i k)

/-- The form `B` restricted to the diagonal is `P`. -/
theorem polarForm_diag [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (z : σ → ℂ) :
    polarForm P (fun _ : Fin m ↦ z) = eval z P := by
  rw [eval_eq, polarForm]
  have h := sum_support_eq_sum_index hP
    (fun α ↦ P.coeff α * ∏ i ∈ α.support, z i ^ α i) (fun α h ↦ by simp [h])
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_apply_eq, polarCoeff, Complex.real_smul, Finsupp.prod]
  push_cast
  ring

/-- **The inequality (13) of Harris.** Let `g` distribute the `m` entries of `B` among the points
`z⁽¹⁾, …, z⁽ᵏ⁾` of the closed polydisc, `m_j` of them to `z⁽ʲ⁾`. Then
`|B| ≤ (m_1! ⋯ m_k!) / (m_1^{m_1} ⋯ m_k^{m_k}) * m^m / m! * ‖P‖_∞`. -/
theorem harris [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) {k : ℕ}
    (g : Fin m → Fin k) (μ : Fin k → ℕ) (hμ : ∀ j, μ j = Fintype.card {l // g l = j})
    (z : Fin k → σ → ℂ) (hz : ∀ j i, ‖z j i‖ ≤ 1) :
    ‖polarForm P (fun l ↦ z (g l))‖ ≤
      (∏ j, ((μ j)! : ℝ) / (μ j : ℝ) ^ μ j) * ((m : ℝ) ^ m / (m ! : ℝ)) * supNorm P := by
  -- the weights
  have hsum : ∑ j, μ j = m := by
    simp_rw [hμ]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv g), Fintype.card_fin]
  let r : Fin k → ℝ := fun j ↦ μ j / m
  have hr0 (j) : 0 ≤ r j := by positivity
  have hr1 : ∑ j, r j ≤ 1 := by
    simp only [r, ← Finset.sum_div, ← Nat.cast_sum, hsum]
    exact div_self_le_one _
  let B : (Fin m → Fin k) → ℂ := fun h ↦ polarForm P fun l ↦ z (h l)
  let Q : MvPolynomial (Fin k) ℂ :=
    ∑ h : Fin m → Fin k, monomial (indexExponent h) (B h * ∏ l, (r (h l) : ℂ))
  have hQ (t : Fin k → ℂ) : eval t Q = eval (fun i ↦ ∑ j, r j * t j * z j i) P := by
    rw [← polarForm_diag hP, polarForm]
    simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [eval_monomial, ← prod_apply_eq]
    simp only [B, polarForm, Finset.sum_mul, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQn : supNorm Q ≤ supNorm P := by
    refine supNorm_le_of_forall_torus Q fun t ht ↦ ?_
    rw [hQ]
    refine norm_eval_le_supNorm P fun i ↦ (norm_sum_le _ _).trans (le_trans ?_ hr1)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_mul, ht, Complex.norm_real, Real.norm_of_nonneg (hr0 j), mul_one]
    exact mul_le_of_le_one_right (hr0 j) (hz j i)
  have hprod : ∏ l, (r (g l) : ℂ) = ∏ j, (r j : ℂ) ^ μ j := by
    rw [← Fintype.prod_fiberwise' g fun j ↦ (r j : ℂ)]
    simp [hμ]
  have hcoeff : Q.coeff (indexExponent g) = classCard g * (B g * ∏ j, (r j : ℂ) ^ μ j) := by
    simp only [Q, coeff_sum, coeff_monomial]
    rw [← Finset.sum_filter, Finset.sum_congr rfl
      (g := fun _ ↦ B g * ∏ j, (r j : ℂ) ^ μ j), Finset.sum_const, card_fiber, nsmul_eq_mul]
    intro h hh
    obtain ⟨τ, rfl⟩ := (exists_perm_comp_eq_iff g h).2 (Finset.mem_filter.1 hh).2.symm
    rw [← hprod, ← Equiv.prod_comp τ fun l ↦ (r (g l) : ℂ)]
    congr 1
    exact polarForm_comp_perm P (fun l ↦ z (g l)) τ
  have hmain : (classCard g : ℝ) * (‖B g‖ * ∏ j, r j ^ μ j) ≤ supNorm P := by
    refine le_trans (le_of_eq ?_) ((norm_coeff_le_supNorm Q (indexExponent g)).trans hQn)
    rw [hcoeff]
    simp [abs_of_nonneg, hr0]
  have hfac : (classCard g : ℝ) * ∏ j, ((μ j)! : ℝ) = m ! := by
    simp_rw [hμ]; exact_mod_cast classCard_mul_prod_factorial g
  have hrp : ∏ j, r j ^ μ j = (∏ j, (μ j : ℝ) ^ μ j) / (m : ℝ) ^ m := by
    simp only [r, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hpos : 0 < ∏ j, (μ j : ℝ) ^ μ j := Finset.prod_pos fun j _ ↦ by
    rcases (μ j).eq_zero_or_pos with h | h
    · simp [h]
    · positivity
  have hmp : (0 : ℝ) < (m : ℝ) ^ m := by
    rcases m.eq_zero_or_pos with h | h
    · simp [h]
    · positivity
  have hfp : 0 < ∏ j, ((μ j)! : ℝ) := Finset.prod_pos fun j _ ↦ by positivity
  rw [hrp] at hmain
  rw [Finset.prod_div_distrib, ← hfac]
  have hc : (0 : ℝ) < classCard g := by exact_mod_cast classCard_pos g
  change ‖B g‖ ≤ _
  calc ‖B g‖ = (∏ j, ((μ j)! : ℝ)) / (∏ j, (μ j : ℝ) ^ μ j) *
        ((m : ℝ) ^ m / (classCard g * ∏ j, ((μ j)! : ℝ))) *
        (classCard g * (‖B g‖ * ((∏ j, (μ j : ℝ) ^ μ j) / (m : ℝ) ^ m))) := by
        field_simp
    _ ≤ _ := by gcongr

/-- The case of (13) used in the proof of Theorem 1: all the entries of `B` but one are equal. -/
theorem norm_polarForm_update_le [Fintype σ] {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous m) (k : Fin m) {z w : σ → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖polarForm P (Function.update (fun _ : Fin m ↦ z) k w)‖ ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * supNorm P := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := k.isLt; omega⟩
  have h := harris hP (k := 2) (fun l ↦ if l = k then 1 else 0) ![n, 1] ?_ ![z, w] ?_
  · have he : (fun l ↦ ![z, w] (if l = k then 1 else 0)) =
        Function.update (fun _ : Fin (n + 1) ↦ z) k w := by
      ext l i
      by_cases hl : l = k <;> simp [hl]
    rw [he] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by positivity
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_one, one_pow, div_one, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_zero,
        Nat.cast_mul, Nat.cast_add, add_sub_cancel_right, Nat.add_sub_cancel]
      have h1 : (1 + 1 / (n : ℝ)) = (n + 1) / n := by field_simp
      rw [h1, div_pow]
      field_simp
      ring
  · intro j
    rw [Fintype.card_subtype]
    fin_cases j
    · simp [Finset.filter_ne']
    · simp [Finset.filter_eq']
  · intro j i
    fin_cases j
    · exact hz i
    · exact hw i

end BohnenblustHille
