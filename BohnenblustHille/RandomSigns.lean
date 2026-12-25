/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Random signs

The two tools for the random polynomials of Section 4 of the paper (and the random Dirichlet
polynomials of Section 3): signs `ε_a` with `∑_a ε_a v_w(a) ≤ √(2 V log #s)` for finitely many
vectors `v_w` with `∑_a v_w(a)² ≤ V`, and the distance `π/G` from a point of the unit circle to the
`G`-th roots of unity. The first is the probabilistic argument of the inequality of Salem and
Zygmund: the average over all signs of `∑_w exp (l ∑_a ε_a v_w(a))` is at most `#s exp (l² V / 2)`.
-/

@[expose] public noncomputable section

namespace BohnenblustHille

open Finset

/-- The average over all signs: for every `l` there is a choice of signs for which
`∑_w exp(l ∑_a ε_a v_w(a)) ≤ #s exp(l² V / 2)`. -/
private lemma exists_signs_sum_exp_le {A W : Type*} [Fintype A] {s : Finset W}
    (v : W → A → ℝ) {V : ℝ} (hV : ∀ w ∈ s, ∑ a, v w a ^ 2 ≤ V) (l : ℝ) :
    ∃ ε : A → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∑ w ∈ s, Real.exp (l * ∑ a, ε a * v w a) ≤ s.card * Real.exp (l ^ 2 * V / 2) := by
  classical
  let E : Finset (A → ℝ) := Fintype.piFinset fun _ ↦ {1, -1}
  have hE : E.Nonempty := ⟨fun _ ↦ 1, by simp [E]⟩
  have hEc : (E.card : ℝ) = 2 ^ Fintype.card A := by
    simp [E, card_pair (show (1 : ℝ) ≠ -1 by norm_num)]
  have h1 : ∀ w ∈ s, ∑ ε ∈ E, Real.exp (l * ∑ a, ε a * v w a) ≤
      E.card * Real.exp (l ^ 2 * V / 2) := by
    intro w hw
    have e1 : ∑ ε ∈ E, Real.exp (l * ∑ a, ε a * v w a) =
        ∏ a, ∑ t ∈ ({1, -1} : Finset ℝ), Real.exp (l * (t * v w a)) := by
      rw [prod_univ_sum]
      refine sum_congr rfl fun ε _ ↦ ?_
      rw [mul_sum, Real.exp_sum]
    have e2 : ∀ a, ∑ t ∈ ({1, -1} : Finset ℝ), Real.exp (l * (t * v w a)) =
        2 * Real.cosh (l * v w a) := by
      intro a
      rw [sum_pair (by norm_num), Real.cosh_eq]
      ring_nf
    rw [e1, hEc]
    simp_rw [e2]
    rw [prod_mul_distrib]
    simp only [prod_const, card_univ]
    gcongr
    calc ∏ a, Real.cosh (l * v w a) ≤ ∏ a, Real.exp ((l * v w a) ^ 2 / 2) :=
          prod_le_prod₀ (fun a _ ↦ (Real.cosh_pos _).le) fun a _ ↦ Real.cosh_le_exp_half_sq _
      _ = Real.exp (l ^ 2 * (∑ a, v w a ^ 2) / 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [mul_sum, sum_div]
          exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ _ := by
          have := hV w hw
          gcongr
  have h2 : ∑ ε ∈ E, ∑ w ∈ s, Real.exp (l * ∑ a, ε a * v w a) ≤
      ∑ ε ∈ E, (s.card * Real.exp (l ^ 2 * V / 2)) := by
    rw [sum_comm]
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    simp only [sum_const, nsmul_eq_mul]
    ring
  obtain ⟨ε, hε, h⟩ := exists_le_of_sum_le hE h2
  exact ⟨ε, fun a ↦ by simpa using Fintype.mem_piFinset.1 hε a, h⟩

/-- If `∑_a v_w(a)² ≤ V` for the vectors `v_w` of a finite family, there are
signs `ε_a` with `∑_a ε_a v_w(a) ≤ √(2 V log #s)` for all of them. -/
theorem exists_signs_sum_le {A W : Type*} [Fintype A] {s : Finset W}
    (v : W → A → ℝ) {V : ℝ} (hV : ∀ w ∈ s, ∑ a, v w a ^ 2 ≤ V) :
    ∃ ε : A → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ w ∈ s, ∑ a, ε a * v w a ≤ √(2 * V * Real.log s.card) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 1, by simp, by simp⟩
  have hV0 : 0 ≤ V := by
    obtain ⟨w, hw⟩ := hne
    exact (sum_nonneg fun a _ ↦ sq_nonneg _).trans (hV w hw)
  have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hne.card_pos
  have hL : 0 ≤ Real.log s.card := Real.log_nonneg hc
  have key2 : ∀ l : ℝ, ∃ ε : A → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ w ∈ s, l * ∑ a, ε a * v w a ≤ Real.log s.card + l ^ 2 * V / 2 := by
    intro l
    obtain ⟨ε, h1, h2⟩ := exists_signs_sum_exp_le v hV l
    refine ⟨ε, h1, fun w hw ↦ ?_⟩
    have h3 : Real.exp (l * ∑ a, ε a * v w a) ≤ _ :=
      (single_le_sum (f := fun w ↦ Real.exp (l * ∑ a, ε a * v w a))
        (fun _ _ ↦ (Real.exp_pos _).le) hw).trans h2
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
  rcases hV0.eq_or_lt with h0 | hV0
  · refine ⟨fun _ ↦ 1, by simp, fun w hw ↦ ?_⟩
    have h5 : ∑ a, v w a ^ 2 = 0 := le_antisymm (h0 ▸ hV w hw) (sum_nonneg fun a _ ↦ sq_nonneg _)
    have h6 : ∀ a, v w a = 0 := fun a ↦ by
      simpa using (sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg (v w a)).1 h5 a (mem_univ a)
    simp [h6, Real.sqrt_nonneg]
  rcases hL.eq_or_lt with hL0 | hL0
  · -- one vector
    have hs1 : s.card = 1 := by
      have : (s.card : ℝ) = 1 := by
        by_contra hne1
        exact (Real.log_pos (lt_of_le_of_ne hc (Ne.symm hne1))).ne hL0
      exact_mod_cast this
    obtain ⟨w, rfl⟩ := card_eq_one.1 hs1
    refine ⟨fun a ↦ if 0 ≤ v w a then -1 else 1, fun a ↦ by dsimp only; split_ifs <;> simp,
      fun w' hw' ↦ ?_⟩
    rw [mem_singleton.1 hw']
    refine le_trans (sum_nonpos fun a _ ↦ ?_) (Real.sqrt_nonneg _)
    dsimp only
    split_ifs with h <;> [linarith; linarith [not_le.1 h]]
  set S := √(2 * V * Real.log s.card)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = 2 * V * Real.log s.card := Real.sq_sqrt (by positivity)
  obtain ⟨ε, h1, h2⟩ := key2 (S / V)
  refine ⟨ε, h1, fun w hw ↦ ?_⟩
  have h3 := h2 w hw
  have h4 : Real.log s.card + (S / V) ^ 2 * V / 2 = S / V * S := by
    have : Real.log s.card = S ^ 2 / (2 * V) := by rw [hS2]; field_simp
    rw [this]; field_simp; ring
  rw [h4] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The roots of unity have modulus `1`. -/
theorem norm_exp_two_pi_mul_I_div (G k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k / G)‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * k / G =
    ((2 * Real.pi * k / G : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- A point of the unit circle is at distance at most `π / G` from a `G`-th root of unity. -/
theorem exists_norm_sub_exp_le {G : ℕ} (hG : 0 < G) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ k : Fin G, ‖z - Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / G)‖ ≤ Real.pi / G := by
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  obtain ⟨θ, hzθ⟩ : ∃ θ : ℝ, z = Complex.exp (θ * Complex.I) := ⟨Complex.arg z, by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this.symm⟩
  set r : ℤ := round (θ * G / (2 * Real.pi))
  have hr : |θ * G / (2 * Real.pi) - r| ≤ 1 / 2 := abs_sub_round _
  have hGz : (0 : ℤ) < G := by exact_mod_cast hG
  have hm0 := Int.emod_nonneg r hGz.ne'
  have hm1 := Int.emod_lt_of_pos r hGz
  refine ⟨⟨(r % G).toNat, by omega⟩, ?_⟩
  have e1 : (((r % G).toNat : ℕ) : ℂ) = (r : ℂ) - G * ((r / G : ℤ) : ℂ) := by
    have h1 : (((r % G).toNat : ℕ) : ℤ) = r - G * (r / G) := by
      rw [Int.toNat_of_nonneg hm0, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
  have e2 : Complex.exp (2 * Real.pi * Complex.I * (((r % G).toNat : ℕ) : ℂ) / G) =
      Complex.exp (((2 * Real.pi * r / G : ℝ) : ℂ) * Complex.I) := by
    rw [e1, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(r / G), ?_⟩
    push_cast
    field_simp
    ring
  rw [hzθ]
  simp only
  rw [e2]
  have e3 : Complex.exp (θ * Complex.I) - Complex.exp (((2 * Real.pi * r / G : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * r / G : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((θ - 2 * Real.pi * r / G : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs]
  have e4 : θ - 2 * Real.pi * r / G = (2 * Real.pi / G) * (θ * G / (2 * Real.pi) - r) := by
    field_simp
  rw [e4, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 * Real.pi / G * (1 / 2) := by gcongr
    _ = _ := by ring

end BohnenblustHille
