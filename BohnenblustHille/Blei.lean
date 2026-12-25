/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Blei's inequality

Lemma 1 of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Bohnenblust–Hille
inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2) **174** (2011),
485–497, quoted there from R. C. Blei, *Fractional Cartesian products of sets*, Lemma 5.3:
`blei`.

The proof is by induction on `m`, for nonnegative families and in the power form. The first index
is split off. For each value of that index one interpolates between the exponents `2m/(m+1)` and
`2` (Hölder) and applies the induction hypothesis; then one uses Hölder's inequality in the first
index and Minkowski's inequality in `ℓ²`.
-/

@[expose] public noncomputable section

namespace BohnenblustHille

/-- Separation of the `k`-th index in a sum over `Fin (m + 1) → ι`. -/
theorem sum_insertNth {ι E : Type*} [Fintype ι] [AddCommMonoid E] {m : ℕ} (k : Fin (m + 1))
    (F : (Fin (m + 1) → ι) → E) :
    ∑ i, F i = ∑ a, ∑ i : Fin m → ι, F (k.insertNth (α := fun _ ↦ ι) a i) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ι) k).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the indices whose `k`-th entry is `a`, as a sum over the other entries. -/
theorem sum_filter_apply_eq {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E] {m : ℕ}
    (k : Fin (m + 1)) (a : ι) (F : (Fin (m + 1) → ι) → E) :
    ∑ i with i k = a, F i = ∑ i : Fin m → ι, F (k.insertNth (α := fun _ ↦ ι) a i) := by
  rw [Finset.sum_filter, sum_insertNth k, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

section Helpers

open Finset

/-- Hölder's inequality with finitely many factors. -/
private lemma sum_prod_rpow_le {κ ι : Type*} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    ∑ j, ∏ i, f i j ^ w i ≤ ∏ i, (∑ j, f i j) ^ w i := by
  have hF (i) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ ↦ hf i j
  by_cases h : ∃ i, ∑ j, f i j = 0
  · obtain ⟨i, hi⟩ := h
    have h0 (j) : f i j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hf i j).1 hi j (mem_univ j)
    rw [sum_eq_zero fun j _ ↦ prod_eq_zero (mem_univ i) (by
      rw [h0, Real.zero_rpow (hw i).ne'])]
    exact prod_nonneg fun i _ ↦ Real.rpow_nonneg (hF i) _
  · have hpos (i) : 0 < ∑ j, f i j := (hF i).lt_of_ne' fun h' ↦ h ⟨i, h'⟩
    have key (j) : ∏ i, f i j ^ w i ≤
        (∏ i, (∑ j, f i j) ^ w i) * ∑ i, w i * (f i j / ∑ j, f i j) := by
      have := Real.geom_mean_le_arith_mean_weighted univ w (fun i ↦ f i j / ∑ j, f i j)
        (fun i _ ↦ (hw i).le) hw1 fun i _ ↦ div_nonneg (hf i j) (hF i)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this
        (prod_nonneg fun i _ ↦ Real.rpow_nonneg (hF i) _))
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← Real.mul_rpow (hF i) (div_nonneg (hf i j) (hF i)), mul_div_cancel₀ _ (hpos i).ne']
    refine (sum_le_sum fun j _ ↦ key j).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    simp_rw [← mul_sum, ← sum_div, div_self (hpos _).ne', mul_one, hw1]
    ring

/-- Minkowski's inequality in `ℓ²` for finite sums. -/
private lemma sum_sq_sum_le {κ ι : Type*} [Fintype κ] [Fintype ι] (x : κ → ι → ℝ) :
    ∑ j, (∑ a, x a j) ^ 2 ≤ (∑ a, √(∑ j, x a j ^ 2)) ^ 2 := by
  have h := norm_sum_le univ fun a ↦ (WithLp.toLp 2 (x a) : EuclideanSpace ℝ ι)
  simp only [EuclideanSpace.norm_eq, WithLp.ofLp_sum, Finset.sum_apply, Real.norm_eq_abs,
    sq_abs] at h
  exact (Real.sqrt_le_left (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).1 h

variable {ι : Type*} [Fintype ι]

/-- Separation of the first index in a sum over `Fin (m + 1) → ι`. -/
private lemma sum_cons {m : ℕ} (F : (Fin (m + 1) → ι) → ℝ) :
    ∑ i, F i = ∑ j, ∑ i : Fin m → ι, F (Fin.cons j i) := by
  simpa only [Fin.insertNth_zero'] using sum_insertNth 0 F

/-- Hölder's inequality between the exponents `2M/(M+1)` and `2`, giving `2(M+1)/(M+2)`. -/
private lemma sum_rpow_le_interpolate (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {M : ℝ} (hM : 0 < M) :
    ∑ i, d i ^ (2 * (M + 1) / (M + 2)) ≤
      (∑ i, d i ^ (2 * M / (M + 1))) ^ ((M + 1) / (M + 2)) * (∑ i, d i ^ 2) ^ (1 / (M + 2)) := by
  have h := sum_prod_rpow_le (κ := Fin 2) ![fun i ↦ d i ^ (2 * M / (M + 1)), fun i ↦ d i ^ 2]
    (by intro k i; fin_cases k
        · exact Real.rpow_nonneg (hd i) _
        · exact sq_nonneg _)
    ![(M + 1) / (M + 2), 1 / (M + 2)]
    (by intro k; fin_cases k <;> exact div_pos (by positivity) (by positivity))
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp
        ring)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i), ← Real.rpow_mul (hd i),
    ← Real.rpow_add_of_nonneg (hd i) (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp

variable [DecidableEq ι]

/-- The inductive step for a fixed value of the first index: interpolation, then the induction
hypothesis. -/
private lemma sum_rpow_le_of_blei {m : ℕ} (d : (Fin (m + 1) → ι) → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ih : ∑ i, d i ^ (2 * (m + 1) / (m + 2) : ℝ) ≤
      ∏ k, (∑ a, √(∑ i with i k = a, d i ^ 2)) ^ (2 / (m + 2) : ℝ)) :
    ∑ i, d i ^ (2 * (m + 2) / (m + 3) : ℝ) ≤
      √(∑ i, d i ^ 2) ^ (2 / (m + 3) : ℝ) *
        ∏ k, ((∑ a, √(∑ i with i k = a, d i ^ 2)) ^ 2) ^ (1 / (m + 3) : ℝ) := by
  set M : ℝ := (m : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  set A : Fin (m + 1) → ℝ := fun k ↦ ∑ a, √(∑ i with i k = a, d i ^ 2)
  have hA (k) : 0 ≤ A k := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  rw [show (m : ℝ) + 2 = M + 1 by rw [hM]; ring, show (m : ℝ) + 3 = M + 2 by rw [hM]; ring]
    at *
  refine (sum_rpow_le_interpolate d hd hM0).trans ?_
  calc _ ≤ (∏ k, A k ^ (2 / (M + 1))) ^ ((M + 1) / (M + 2)) * (∑ i, d i ^ 2) ^ (1 / (M + 2)) := by
        gcongr
        exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) _
    _ = _ := by
        rw [mul_comm, ← Real.finsetProd_rpow _ _ fun k _ ↦ Real.rpow_nonneg (hA k) _]
        congr 1
        · conv_lhs => rw [← Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
            sq_nonneg (d i))]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
          congr 1
          push_cast
          ring
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hA k), ← Real.rpow_mul (hA k)]
          congr 1
          push_cast
          field_simp

/-- The Minkowski step: the factors of the families `c (j, ·)` are bounded in `ℓ²` by a factor of
`c`. -/
private lemma sum_sq_factor_le {m : ℕ} (c : (Fin (m + 2) → ι) → ℝ) (k : Fin (m + 1)) :
    ∑ j, (∑ a, √(∑ i : Fin (m + 1) → ι with i k = a, c (Fin.cons j i) ^ 2)) ^ 2 ≤
      (∑ a, √(∑ i : Fin (m + 2) → ι with i k.succ = a, c i ^ 2)) ^ 2 := by
  refine (sum_sq_sum_le _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [sum_filter, sum_cons]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), sum_filter]
  simp

/-- The power form of Blei's inequality for nonnegative families, by induction on `m`. -/
private lemma sum_rpow_le_prod_of_nonneg (m : ℕ) (c : (Fin (m + 1) → ι) → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i ^ (2 * (m + 1) / (m + 2) : ℝ) ≤
      ∏ k, (∑ a, √(∑ i with i k = a, c i ^ 2)) ^ (2 / (m + 2) : ℝ) := by
  induction m with
  | zero =>
    rw [sum_cons, Fin.prod_univ_one,
      show (2 * ((0 : ℕ) + 1) / ((0 : ℕ) + 2) : ℝ) = 1 by norm_num,
      show (2 / ((0 : ℕ) + 2) : ℝ) = 1 by norm_num]
    simp only [Real.rpow_one, Finset.univ_unique, Finset.sum_singleton]
    refine sum_le_sum fun j _ ↦ ?_
    rw [sum_filter, sum_cons]
    simp [Real.sqrt_sq (hc _)]
  | succ m ih =>
    let A : Fin (m + 1) → ι → ℝ := fun k j ↦
      ∑ a, √(∑ i : Fin (m + 1) → ι with i k = a, c (Fin.cons j i) ^ 2)
    let Y : ι → ℝ := fun j ↦ √(∑ i : Fin (m + 1) → ι, c (Fin.cons j i) ^ 2)
    have hY (j) : 0 ≤ Y j := Real.sqrt_nonneg _
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 1 + 2 = m + 3 by ring]
    -- interpolation and induction, for fixed `j`
    have h12 (j : ι) : ∑ i : Fin (m + 1) → ι, c (Fin.cons j i) ^ (2 * (m + 2) / (m + 3) : ℝ) ≤
        ∏ o : Option (Fin (m + 1)), (o.elim (Y j) fun k ↦ A k j ^ 2) ^
          (o.elim (2 / (m + 3) : ℝ) fun _ ↦ 1 / (m + 3)) := by
      rw [Fintype.prod_option]
      exact sum_rpow_le_of_blei _ (fun _ ↦ hc _) (ih _ fun _ ↦ hc _)
    have h0 : ∑ j, Y j = ∑ a, √(∑ i : Fin (m + 2) → ι with i 0 = a, c i ^ 2) := by
      simp only [Y, sum_filter_apply_eq 0, Fin.insertNth_zero']
    -- Hölder in `j`, then Minkowski
    rw [sum_cons]
    refine (sum_le_sum fun j _ ↦ h12 j).trans ((sum_prod_rpow_le
      (fun (o : Option (Fin (m + 1))) j ↦ o.elim (Y j) fun k ↦ A k j ^ 2) ?_ _ ?_ ?_).trans ?_)
    · rintro (_ | k) j
      · exact hY j
      · exact sq_nonneg _
    · rintro (_ | k) <;> simp only [Option.elim] <;> positivity
    · rw [Fintype.sum_option]
      simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [Fintype.prod_option, Fin.prod_univ_succ (n := m + 1)]
      simp only [Option.elim]
      rw [h0]
      gcongr with k _
      refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_sq_factor_le c k)
        (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
      congr 1
      push_cast
      ring

end Helpers

/-- **Lemma 1** (Blei). For every family `(c_i)`, `i ∈ M(m, n)`,
`(∑_i |c_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ ∏_k (∑_{i_k} (∑_{i^k} |c_i|²)^{1/2})^{1/m}`. -/
theorem blei {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : (Fin m → ι) → ℂ) :
    (∑ i, ‖c i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      ∏ k : Fin m, (∑ a : ι, √(∑ i with i k = a, ‖c i‖ ^ 2)) ^ (1 / m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := sum_rpow_le_prod_of_nonneg m (fun i ↦ ‖c i‖) fun _ ↦ norm_nonneg _
    have h' := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h
      (show (0 : ℝ) ≤ ((m + 1 : ℕ) + 1) / (2 * (m + 1 : ℕ)) by positivity)
    rw [← Real.finsetProd_rpow _ _ fun k _ ↦ by positivity] at h'
    push_cast at h' ⊢
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at h' ⊢
    refine h'.trans (le_of_eq (Finset.prod_congr rfl fun k _ ↦ ?_))
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    congr 1
    field_simp

/-- Lemma 1 in the form in which it is applied: if each of the `m` factors of the right-hand side
is at most `K`, then so is the left-hand side. -/
theorem blei_le_of_forall_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (c : (Fin m → ι) → ℂ) {K : ℝ} (hK : ∀ k : Fin m, ∑ a, √(∑ i with i k = a, ‖c i‖ ^ 2) ≤ K) :
    (∑ i, ‖c i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤ K := by
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _).trans (hK ⟨0, hm⟩)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  calc _ ≤ _ := blei c
    _ ≤ ∏ _k : Fin m, K ^ (1 / m : ℝ) := by
        gcongr with k _
        exact hK k
    _ = K := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hK0, one_div_mul_cancel hm0, Real.rpow_one]

end BohnenblustHille
