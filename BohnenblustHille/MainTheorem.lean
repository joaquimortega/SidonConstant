/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polar
public import BohnenblustHille.Blei
public import BohnenblustHille.Bayart
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The Bohnenblust–Hille inequality is hypercontractive

Theorem 1 of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The
Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2)
**174** (2011), 485–497 (`theorem1`, and `bohnenblustHille` for any finite set of variables),
Corollary 1 (`corollary1`) and the statements on the Sidon constant `S(m, n)`: (6), (7), (8) and
its equality with the unconditional basis constant of the monomials.

Theorem 1 follows from Blei's inequality (Lemma 1), applied to the family `|c_{[i]}| / |i|^{1/2}`,
where each factor is estimated by (14), `sum_sqrt_sum_classCard_mul_le`; (14) follows from
Bayart's inequality (Lemma 2) and the inequality (13) of Harris.
-/

open MvPolynomial

@[expose] public noncomputable section

namespace BohnenblustHille

section Helpers

variable {σ : Type*}

/-- The monomial of `(a, i^k)`. -/
private lemma indexExponent_insertNth {m : ℕ} (k : Fin (m + 1)) (a : σ) (i : Fin m → σ) :
    indexExponent (k.insertNth (α := fun _ ↦ σ) a i) = Finsupp.single a 1 + indexExponent i := by
  rw [indexExponent_eq_single_add _ k]; simp

/-- The polynomial `P_a(z) = B(z, …, z, e^{(a)}, z, …, z)`, with `e^{(a)}` in the `k`-th
place. -/
private def slice [Fintype σ] {m : ℕ} (P : MvPolynomial σ ℂ) (k : Fin (m + 1)) (a : σ) :
    MvPolynomial σ ℂ :=
  ∑ i : Fin m → σ, monomial (indexExponent i)
    (polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i))

/-- `P_a` is `m`-homogeneous. -/
private lemma slice_isHomogeneous [Fintype σ] {m : ℕ} (P : MvPolynomial σ ℂ) (k : Fin (m + 1))
    (a : σ) :
    (slice P k a).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_monomial _ (degree_indexExponent i)

/-- The coefficient of `P_a` at the monomial of `i` is `|i| b_{(a, i)}`. -/
private lemma coeff_slice [Fintype σ] {m : ℕ} (P : MvPolynomial σ ℂ) (k : Fin (m + 1)) (a : σ)
    (i : Fin m → σ) : (slice P k a).coeff (indexExponent i) =
      classCard i * polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i) := by
  classical
  simp only [slice, coeff_sum, coeff_monomial]
  rw [← Finset.sum_filter, Finset.sum_congr rfl
    (g := fun _ ↦ polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i)), Finset.sum_const,
    card_fiber, nsmul_eq_mul]
  intro j hj
  have h : indexExponent (k.insertNth (α := fun _ ↦ σ) a j) =
      indexExponent (k.insertNth (α := fun _ ↦ σ) a i) := by
    rw [indexExponent_insertNth, indexExponent_insertNth, (Finset.mem_filter.1 hj).2]
  exact polarCoeff_congr P h

/-- `∑_a w_a P_a(z) = B(z, …, w, …, z)`. -/
private lemma sum_mul_eval_slice [Fintype σ] {m : ℕ} (P : MvPolynomial σ ℂ) (k : Fin (m + 1))
    (z w : σ → ℂ) : ∑ a, w a * eval z (slice P k a) =
      polarForm P (Function.update (fun _ ↦ z) k w) := by
  rw [polarForm, sum_insertNth k]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [slice, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_monomial, ← prod_apply_eq, Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Function.update_self, Fin.insertNth_apply_succAbove, ne_eq,
    Fin.succAbove_ne, not_false_eq_true, Function.update_of_ne]
  ring

end Helpers

/-- The inequality (14) in the proof of Theorem 1, with `|i^k| |b_i|²`, `b_i = c_{[i]} / |i|`.
The sum over `i_k` and `i^k` is written with `i = k.insertNth i_k i^k`. -/
theorem sum_sqrt_sum_classCard_mul_le {σ : Type*} [Fintype σ] {m : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous (m + 1)) (k : Fin (m + 1)) :
    ∑ a : σ, √(∑ i : Fin m → σ,
        (classCard i : ℝ) * ‖polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i)‖ ^ 2) ≤
      (1 + 1 / (m : ℝ)) ^ m * √2 ^ m * supNorm P := by
  have h1 (a : σ) : √(∑ i : Fin m → σ,
        (classCard i : ℝ) * ‖polarCoeff P (k.insertNth (α := fun _ ↦ σ) a i)‖ ^ 2) =
      √(∑ α ∈ (slice P k a).support, ‖(slice P k a).coeff α‖ ^ 2) := by
    rw [sum_support_eq_sum_index (slice_isHomogeneous P k a) (fun α ↦ ‖(slice P k a).coeff α‖ ^ 2)
      (fun α h ↦ by simp [h])]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := classCard_pos i
    rw [coeff_slice, norm_mul, Complex.norm_natCast, smul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a, mul_comm ((1 + 1 / (m : ℝ)) ^ m), mul_assoc]
  refine sum_sqrt_sum_sq_norm_coeff_le (slice_isHomogeneous P k) fun x l hl ↦ ?_
  rw [sum_mul_eval_slice]
  simpa using norm_polarForm_update_le hP k (z := torusPoint x) (w := l)
    (fun i ↦ (norm_torusPoint x i).le) (fun i ↦ (hl i).le)

/-- **Theorem 1** for a finite set of variables, and also for `m = 1`, where the constant is `1`. -/
theorem bohnenblustHille {σ : Type*} [Finite σ] {m : ℕ} {P : MvPolynomial σ ℂ} (hm : 1 ≤ m)
    (hP : P.IsHomogeneous m) :
    (∑ α ∈ P.support, ‖P.coeff α‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) * supNorm P := by
  have : DecidableEq σ := Classical.decEq σ
  cases nonempty_fintype σ
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set K : ℝ := (1 + 1 / (n : ℝ)) ^ n * √2 ^ n * supNorm P with hK
  have hm0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let c : (Fin (n + 1) → σ) → ℂ := fun i ↦ P.coeff (indexExponent i) / √(classCard i)
  have h1 : ∑ α ∈ P.support, ‖P.coeff α‖ ^ (2 * (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) : ℝ) ≤
      ∑ i, ‖c i‖ ^ (2 * (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) : ℝ) := by
    rw [sum_support_eq_sum_index hP
      (fun α ↦ ‖P.coeff α‖ ^ (2 * (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) : ℝ))
      (fun α h ↦ by rw [h, norm_zero, Real.zero_rpow (by positivity)])]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc : (1 : ℝ) ≤ classCard i := by exact_mod_cast classCard_pos i
    have hc0 : (0 : ℝ) < classCard i := by linarith
    simp only [c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.div_rpow (norm_nonneg _) (Real.sqrt_nonneg _), smul_eq_mul, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]
    refine (Real.rpow_le_rpow_of_exponent_le hc ?_).trans (Real.rpow_one _).le
    rw [div_mul_div_comm, div_le_one (by positivity)]
    linarith
  have h3 (k : Fin (n + 1)) : ∑ a, √(∑ i with i k = a, ‖c i‖ ^ 2) ≤ √(n + 1 : ℕ) * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_sqrt_sum_classCard_mul_le hP k) (Real.sqrt_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Real.sqrt_mul hm0.le, sum_filter_apply_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set I := k.insertNth (α := fun _ ↦ σ) a i
    have hc0 : (0 : ℝ) < classCard I := by exact_mod_cast classCard_pos I
    have hle : (classCard I : ℝ) ≤ (n + 1 : ℕ) * classCard i := by
      have := classCard_le_mul_classCard_removeNth I k
      simp only [I, Fin.removeNth_insertNth] at this
      exact_mod_cast this
    simp only [c, polarCoeff, norm_div, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hc0.le]
    rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ hc0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle
      (mul_nonneg (sq_nonneg ‖P.coeff (indexExponent I)‖) hc0.le)]
  calc _ ≤ (∑ i, ‖c i‖ ^ (2 * (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) : ℝ)) ^
        (((n + 1 : ℕ) + 1) / (2 * (n + 1 : ℕ)) : ℝ) := by
        gcongr
    _ ≤ √(n + 1 : ℕ) * K := blei_le_of_forall_sum_le (Nat.le_add_left 1 n) c h3
    _ = _ := by
        rw [hK]; push_cast; simp only [add_sub_cancel_right]; ring

/-- **Theorem 1.** Let `m > 1` (the paper supposes also `n > 1`, which is not needed). For every
`m`-homogeneous polynomial `∑ a_α z^α` on `ℂⁿ`,
`(∑ |a_α|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (1 + 1/(m-1))^{m-1} √m (√2)^{m-1} sup_{𝔻ⁿ} |∑ a_α z^α|`. -/
theorem theorem1 {m n : ℕ} (hm : 1 < m) (P : MvPolynomial (Fin n) ℂ)
    (hP : P.IsHomogeneous m) :
    (∑ α ∈ P.support, ‖P.coeff α‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) * supNorm P  :=
  bohnenblustHille hm.le hP

/-- Inequality (8), for one polynomial. -/
private lemma coeffSum_le_sqrt_choose_mul {m n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) : coeffSum P ≤ √((n + m - 1).choose m) * supNorm P := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq P.support (fun _ ↦ (1 : ℝ)) fun α ↦ ‖P.coeff α‖
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine Real.le_sqrt_of_sq_le h |>.trans ?_
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg P)), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul (by exact_mod_cast card_support_le_choose hP)
    (sum_sq_norm_coeff_le_supNorm_sq P) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- The infimum in the definition of `S(m, n)` is attained: `|||P|||₁ ≤ S(m, n) ‖P‖_∞`. -/
theorem isLeast_sidonConst (m n : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      coeffSum P ≤ C * supNorm P} (sidonConst m n) := by
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      coeffSum P ≤ C * supNorm P}.Nonempty :=
    ⟨_, Real.sqrt_nonneg _, fun _ hP ↦ coeffSum_le_sqrt_choose_mul hP⟩
  refine ⟨⟨le_csInf hne fun C hC ↦ hC.1, fun P hP ↦ ?_⟩,
    fun C hC ↦ csInf_le ⟨0, fun C hC ↦ hC.1⟩ hC⟩
  rcases (supNorm_nonneg P).eq_or_lt with h | h
  · rw [← h, (supNorm_eq_zero_iff P).1 h.symm]; simp [coeffSum]
  · rw [← div_le_iff₀ h]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ h).2 (hC.2 P hP)

/-- The Sidon constant is nonnegative. -/
theorem sidonConst_nonneg (m n : ℕ) : 0 ≤ sidonConst m n  :=
  (isLeast_sidonConst m n).1.1

/-- `|||P|||₁ ≤ S(m, n) ‖P‖_∞` for every `m`-homogeneous polynomial `P` in `n` variables. -/
theorem coeffSum_le_sidonConst_mul {m n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) : coeffSum P ≤ sidonConst m n * supNorm P  :=
  (isLeast_sidonConst m n).1.2 P hP

private lemma sidonConst_le {m n : ℕ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ P : MvPolynomial (Fin n) ℂ,
    P.IsHomogeneous m → coeffSum P ≤ C * supNorm P) : sidonConst m n ≤ C :=
  (isLeast_sidonConst m n).2 ⟨h0, h⟩

private lemma bohnenblustHilleConst_nonneg {m : ℕ} (hm : 1 ≤ m) :
    (0 : ℝ) ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  positivity

/-- Hölder: the estimate of the sum of the coefficients, for `1 ≤ m` and any `N ≥ #supp P`. -/
private lemma coeffSum_le_of_card_le {σ : Type*} [Finite σ] {m N : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous m) (hN : P.support.card ≤ N) :
    coeffSum P ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) *
      (N : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) * supNorm P := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set p : ℝ := 2 * m / (m + 1) with hp
  have hp1 : 1 ≤ p := by rw [hp, one_le_div (by positivity)]; linarith
  have hp0 : 0 < p := by linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow P.support (fun α ↦ ‖P.coeff α‖) hp1
  simp only [abs_norm] at h
  have h2 := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ p⁻¹ by positivity)
  rw [Real.rpow_rpow_inv (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hp0.ne',
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Real.rpow_mul (by positivity)] at h2
  have e1 : p⁻¹ = (m + 1) / (2 * m) := by rw [hp, inv_div]
  have e2 : (p - 1) * p⁻¹ = ((m : ℝ) - 1) / (2 * m) := by rw [hp]; field_simp; ring
  rw [e2, e1] at h2
  calc coeffSum P ≤ _ := h2
    _ ≤ (N : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) *
        ((1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) * supNorm P) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN)
        (div_nonneg (by linarith) (by positivity))) (bohnenblustHille hm hP)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Corollary 1, including `m = 1`. -/
private lemma sidonConst_le_of_one_le {m : ℕ} (n : ℕ) (hm : 1 ≤ m) :
    sidonConst m n ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) *
      ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) :=
  sidonConst_le (mul_nonneg (bohnenblustHilleConst_nonneg hm) (by positivity)) fun _ hP ↦
    coeffSum_le_of_card_le hm hP (card_support_le_choose hP)

/-- `1 ≤ S(m, n)` for `n ≥ 1`, as the monomial `z_1^m` shows. -/
theorem one_le_sidonConst {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 1 ≤ sidonConst m n := by
  let P : MvPolynomial (Fin n) ℂ := monomial (Finsupp.single ⟨0, hn⟩ m) 1
  have hP : P.IsHomogeneous m := isHomogeneous_monomial _ (by simp)
  have h1 : coeffSum P = 1 := by simp [P, coeffSum, support_monomial]
  have h2 : supNorm P ≤ 1 := h1 ▸ supNorm_le_coeffSum P
  have h3 := (isLeast_sidonConst m n).1.2 P hP
  have h4 := (isLeast_sidonConst m n).1.1
  rw [h1] at h3
  nlinarith

/-- `S(1, n) = 1`. -/
theorem sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1 :=
  le_antisymm (by simpa using sidonConst_le_of_one_le n le_rfl) (one_le_sidonConst hn 1)

/-- **Corollary 1**, inequality (6):
`S(m, n) ≤ (1 + 1/(m-1))^{m-1} √m (√2)^{m-1} binom(n+m-1, m)^{(m-1)/(2m)}` for `m > 1`
(the paper supposes also `n > 1`, which is not needed). -/
theorem corollary1 {m n : ℕ} (hm : 1 < m) :
    sidonConst m n ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * √m * √2 ^ (m - 1) *
      ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m))  :=
  sidonConst_le_of_one_le n hm.le

/-- Inequality (8), the trivial estimate `S(m, n) ≤ binom(n+m-1, m)^{1/2}`. -/
theorem sidonConst_le_sqrt_choose (m n : ℕ) : sidonConst m n ≤ √((n + m - 1).choose m) :=
  sidonConst_le (Real.sqrt_nonneg _) fun _ hP ↦ coeffSum_le_sqrt_choose_mul hP

/-- Inequality (7): `S(m, n) ≤ C^m n^{(m-1)/2}` with an absolute constant `C`. -/
theorem exists_sidonConst_le_pow_mul :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m →
      sidonConst m n ≤ C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  refine ⟨6, by norm_num, fun m n hm ↦ sidonConst_le (by positivity) fun P hP ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := coeffSum_le_of_card_le hm hP
    (MvPolynomial.card_support_le_pow_of_isHomogeneous hP)
  rw [Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) m,
    ← Real.rpow_mul (by positivity),
    show (m : ℝ) * (((m : ℝ) - 1) / (2 * m)) = ((m : ℝ) - 1) / 2 by field_simp] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (supNorm_nonneg P))
  -- `(1 + 1/(m-1))^(m-1) ≤ e ≤ 3`, `√m ≤ m ≤ 2 ^ (m - 1)`, `√2 ≤ 3/2`
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have a1 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    rcases k.eq_zero_or_pos with rfl | hk
    · norm_num
    · refine (pow_le_pow_left₀ (by positivity)
        ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / (k : ℝ)))) k).trans ?_
      rw [← Real.exp_natCast_mul, mul_one_div_cancel (by positivity)]
      exact Real.exp_one_lt_three.le
  have a2 : √((k : ℝ) + 1) ≤ 2 ^ k := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)]
  have a3 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc _ ≤ (3 : ℝ) * 2 ^ k * (3 / 2) ^ k := by rw [Nat.add_sub_cancel]; gcongr
    _ = 3 * 3 ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ 6 * 6 ^ k := by gcongr <;> norm_num
    _ = 6 ^ (k + 1) := by ring

/-- The Sidon constant `S(m, n)` is the unconditional basis constant of the monomials of degree `m`
in `H^∞(𝔻ⁿ)`. -/
theorem sidonConst_eq_unconditionalConst {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    sidonConst m n = unconditionalConst m n := by
  rw [sidonConst, unconditionalConst]
  congr 1
  ext C
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨(one_le_sidonConst hn m).trans ((isLeast_sidonConst m n).2 ⟨h0, h⟩),
      fun P hP ε hε ↦ le_trans ?_ (h P hP)⟩
    refine supNorm_le_of_forall_torus _ fun z hz ↦ ?_
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [eval_monomial, Finsupp.prod, norm_mul, norm_mul, norm_prod]
    simp only [norm_pow, hz, one_pow, Finset.prod_const_one, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε α)
  · rintro ⟨h1, h⟩
    refine ⟨zero_le_one.trans h1, fun P hP ↦ le_trans ?_
      (h P hP (fun α ↦ (starRingEnd ℂ) (P.coeff α) / ‖P.coeff α‖) fun α ↦ ?_)⟩
    · refine le_trans ?_ (norm_eval_le_supNorm _ (z := fun _ ↦ 1) (by simp))
      rw [map_sum]
      have : ∑ α ∈ P.support, eval (fun _ ↦ (1 : ℂ)) (monomial α
          ((starRingEnd ℂ) (P.coeff α) / ‖P.coeff α‖ * P.coeff α)) = (coeffSum P : ℂ) := by
        rw [coeffSum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have h0 : (‖P.coeff α‖ : ℂ) ≠ 0 := by simpa using hα
        rw [eval_monomial, div_mul_eq_mul_div, Complex.conj_mul']
        simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
        field_simp
      rw [this, Complex.norm_real]
      exact le_abs_self _
    · rw [norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj]
      exact div_self_le_one _

end BohnenblustHille
