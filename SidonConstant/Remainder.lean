/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Tetrahedral

/-!
# The remainder `R(P)`

**Lemma 2** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `|||R(P)|||₁ ≤ (2me n^{m-1}/(m-1)!)^{1/2} ‖P‖_∞` when `n > m²`
(`coeffSum_remainderPart_le`), by the Cauchy–Schwarz inequality and the number of monomials that are
not tetrahedral, `binom(n+m-1, m) - binom(n, m)`.

## Implementation notes

* Both estimates are proved for `n ≥ m²` and without the factor `2` (the private lemmas
  `choose_sub_choose_le_of_sq_le` and `coeffSum_remainderPart_le_of_sq_le`); the public statements
  are those of the paper.
* NOTEBOOK: the printed proof uses `(1 - m/n)^m ≥ e^{-m²/n}`, which is false. We use Bernoulli's
  inequality `(1 - m/n)^m ≥ 1 - m²/n` and `e^x - 1 + x ≤ ex` on `[0, 1]`.
* NOTEBOOK: the number of monomials that are not tetrahedral is `binom(n+m-1, m) - binom(n, m)`;
  the paper has `n + m + 1`.
-/

open MvPolynomial BohnenblustHille
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- The number of monomials `z^α` of degree `m` in `n` variables with `max_j α_j > 1` is
`binom(n+m-1, m) - binom(n, m)` (the paper has `n + m + 1`, a misprint). -/
theorem card_not_tetrahedral (m n : ℕ) :
    ((Finset.univ : Finset (Fin n)).finsuppAntidiag m |>.filter fun α ↦ ∃ i, 1 < α i).card =
      (n + m - 1).choose m - n.choose m := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).finsuppAntidiag m) (fun α ↦ ∃ i, 1 < α i)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin] at h
  have h2 : ((Finset.univ : Finset (Fin n)).finsuppAntidiag m |>.filter
      fun α ↦ ¬ ∃ i, 1 < α i).card = n.choose m := by
    rw [show n.choose m = ((Finset.univ : Finset (Fin n)).powersetCard m).card by simp]
    refine Finset.card_nbij' (fun α ↦ α.support)
      (fun s ↦ Finsupp.indicator s fun _ _ ↦ 1) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.coe_filter, Finset.mem_finsuppAntidiag, not_exists, not_lt,
        Set.mem_ofPred_eq] at hα
      rw [Finset.mem_coe, Finset.mem_powersetCard_univ, ← hα.1.1, Finset.card_eq_sum_ones,
        ← Finset.sum_subset (Finset.subset_univ α.support) (fun i _ hi ↦ by simpa using hi)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := hα.2 i; have := Finsupp.mem_support_iff.mp hi; omega
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_powersetCard_univ] at hs
      simp only [Finset.coe_filter, Finset.mem_finsuppAntidiag, not_exists, not_lt,
        Set.mem_ofPred_eq, Finset.subset_univ, and_true]
      refine ⟨?_, fun i ↦ ?_⟩
      · simp [Finsupp.indicator_apply, hs]
      · simp only [Finsupp.indicator_apply]; split_ifs <;> simp
    · intro α hα
      simp only [Finset.coe_filter, Finset.mem_finsuppAntidiag, not_exists, not_lt,
        Set.mem_ofPred_eq] at hα
      ext i
      have := hα.2 i
      simp only [Finsupp.indicator_apply, Finsupp.mem_support_iff]
      split_ifs <;> omega
    · intro s _
      ext i; simp [Finsupp.indicator_apply]
  omega

/-- `binom(n+m-1, m) - binom(n, m) ≤ em n^{m-1}/(m-1)!` for `n ≥ m²`: the estimate of
`choose_sub_choose_le` without the factor `2`. -/
private lemma choose_sub_choose_le_of_sq_le {m n : ℕ} (hn : m ^ 2 ≤ n) :
    ((n + m - 1).choose m - n.choose m : ℝ) ≤
      Real.exp 1 * m * ((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmn : m ≤ n := le_trans (by nlinarith) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x : ℝ := (m : ℝ) ^ 2 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hn0]; exact_mod_cast hn
  have h1 : ((n + m - 1).choose m : ℝ) ≤ (n : ℝ) ^ m / m ! * Real.exp x := by
    calc ((n + m - 1).choose m : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) ^ m / m ! := Nat.choose_le_pow_div _ _
      _ ≤ ((n : ℝ) * (1 + m / n)) ^ m / m ! := by
          gcongr
          rw [mul_add, mul_div_cancel₀ _ hn0.ne', mul_one]
          exact_mod_cast (by omega : n + m - 1 ≤ n + m)
      _ = (n : ℝ) ^ m / m ! * (1 + m / n) ^ m := by rw [mul_pow]; ring
      _ ≤ (n : ℝ) ^ m / m ! * (Real.exp (m / n)) ^ m := by
          gcongr; linarith [Real.add_one_le_exp ((m : ℝ) / n)]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 2; rw [hx]; ring
  have h2 : (n : ℝ) ^ m / m ! * (1 - x) ≤ (n.choose m : ℝ) := by
    have hb := one_add_mul_le_pow (a := -((m : ℝ) / n)) (by
      have : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hmn
      linarith) m
    have hd : ((n : ℝ) - m) ^ m ≤ (n.descFactorial m : ℝ) := by
      have := Nat.pow_sub_le_descFactorial n m
      have h' : ((n - m : ℕ) : ℝ) ^ m ≤ ((n + 1 - m : ℕ) : ℝ) ^ m := by
        gcongr; omega
      rw [← Nat.cast_sub hmn]
      exact h'.trans (by exact_mod_cast this)
    calc (n : ℝ) ^ m / m ! * (1 - x) ≤ (n : ℝ) ^ m / m ! * (1 + -((m : ℝ) / n)) ^ m := by
          gcongr
          refine le_trans (le_of_eq ?_) hb
          rw [hx]; ring
      _ = ((n : ℝ) - m) ^ m / m ! := by
          rw [show (n : ℝ) - m = n * (1 + -((m : ℝ) / n)) by field_simp; ring, mul_pow]; ring
      _ ≤ (n.descFactorial m : ℝ) / m ! := by gcongr
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  have h3 : Real.exp x - 1 + x ≤ Real.exp 1 * x := by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr hx1) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at this
    linarith
  calc _ ≤ (n : ℝ) ^ m / m ! * (Real.exp x - 1 + x) := by linarith
    _ ≤ (n : ℝ) ^ m / m ! * (Real.exp 1 * x) := by gcongr
    _ = _ := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      field_simp

/-- `binom(n+m-1, m) - binom(n, m) ≤ 2em n^{m-1}/(m-1)!` for `n > m²`. -/
theorem choose_sub_choose_le {m n : ℕ} (hn : m ^ 2 < n) :
    ((n + m - 1).choose m - n.choose m : ℝ) ≤
      2 * Real.exp 1 * m * ((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  refine (choose_sub_choose_le_of_sq_le hn.le).trans ?_
  gcongr
  linarith [Real.exp_pos 1]

/-- Lemma 2 for `n ≥ m²` and without the factor `2`. -/
private lemma coeffSum_remainderPart_le_of_sq_le {m n : ℕ} (hn : m ^ 2 ≤ n)
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous m) :
    coeffSum (remainderPart P) ≤
      √(m * Real.exp 1 * ((n : ℝ) ^ (m - 1) / (m - 1)!)) * supNorm P := by
  classical
  have hc : ∀ α, (remainderPart P).coeff α =
      if ∀ i ∈ α.support, α i ≤ 1 then 0 else P.coeff α := by
    intro α
    rw [remainderPart, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_tetrahedralPart]
    split_ifs <;> simp
  have hsub : (remainderPart P).support ⊆
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag m |>.filter fun α ↦ ∃ i, 1 < α i) := by
    intro α hα
    rw [mem_support_iff, hc] at hα
    split_ifs at hα with h
    · exact absurd rfl hα
    push Not at h
    obtain ⟨i, _, hi⟩ := h
    refine Finset.mem_filter.mpr ⟨?_, i, hi⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have hd : α.degree = m := by
      by_contra hne
      exact hα (hP.coeff_eq_zero hne)
    rwa [Finsupp.degree_eq_sum] at hd
  have hcard : ((remainderPart P).support.card : ℝ) ≤
      m * Real.exp 1 * ((n : ℝ) ^ (m - 1) / (m - 1)!) := by
    have h1 := Finset.card_le_card hsub
    rw [card_not_tetrahedral] at h1
    have h2 : n.choose m ≤ (n + m - 1).choose m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Nat.choose_le_choose m (by omega)
    have h3 : ((remainderPart P).support.card : ℝ) ≤ (n + m - 1).choose m - n.choose m := by
      rw [← Nat.cast_sub h2]; exact_mod_cast h1
    exact h3.trans ((choose_sub_choose_le_of_sq_le hn).trans (le_of_eq (by ring)))
  have hsq : ∑ α ∈ (remainderPart P).support, ‖(remainderPart P).coeff α‖ ^ 2 ≤ supNorm P ^ 2 := by
    refine le_trans ?_ (sum_sq_norm_coeff_le_supNorm_sq P)
    have : (remainderPart P).support ⊆ P.support := by
      intro α; simp only [mem_support_iff, hc]; split_ifs <;> simp
    refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ ↦ by positivity)
    rw [hc]; split_ifs <;> simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := (remainderPart P).support)
    (f := fun α ↦ ‖(remainderPart P).coeff α‖)
  have hS := supNorm_nonneg P
  rw [coeffSum, ← Real.sqrt_sq hS, ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
  exact mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- **Lemma 2.** `|||R(P)|||₁ ≤ (2me n^{m-1}/(m-1)!)^{1/2} ‖P‖_∞` for every homogeneous polynomial
`P` of degree `m` in `n > m²` variables. -/
theorem coeffSum_remainderPart_le {m n : ℕ} (hn : m ^ 2 < n) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    coeffSum (remainderPart P) ≤
      √(2 * m * Real.exp 1 * ((n : ℝ) ^ (m - 1) / (m - 1)!)) * supNorm P := by
  refine (coeffSum_remainderPart_le_of_sq_le hn.le hP).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (supNorm_nonneg P))
  gcongr ?_ * _ * _
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two

end SidonConstant
