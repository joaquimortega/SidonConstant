/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.BohrRadiusLower
public import BohnenblustHille.RandomSigns

/-!
# The Bohr radius of the polydisc: upper estimates

Section 4 of the paper and the remark after (8). For every `m`-homogeneous polynomial there is a
choice of signs of its coefficients with `‖∑ ε_α c_α z^α‖_∞ ≤ 2 (2 n log(35 m) ∑ |c_α|²)^{1/2}`
(the inequality of Salem–Zygmund and Kahane), proved with the signs of `RandomSigns.lean` on the net
of the `35m`-th roots of unity and Schwarz's lemma. Consequences: the right inequality in (9), of
Boas and Khavinson, formula (10), the optimality of Corollary 1 and of the exponent `2m/(m+1)`
in (3).
-/

open MvPolynomial Finset Filter

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The support and the coefficients of a sum of monomials with nonzero coefficients. -/
private lemma support_and_coeff_sum_monomial {σ : Type*} (s : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℂ) (hc : ∀ α ∈ s, c α ≠ 0) :
    (∑ α ∈ s, monomial α (c α)).support = s ∧
      ∀ α ∈ s, (∑ α ∈ s, monomial α (c α)).coeff α = c α := by
  classical
  have h : ∀ β, (∑ α ∈ s, monomial α (c α)).coeff β = if β ∈ s then c β else 0 := fun β ↦ by
    simp only [coeff_sum, coeff_monomial, sum_ite_eq']
  refine ⟨?_, fun α hα ↦ by rw [h, ite_eq_left hα]⟩
  ext β
  rw [mem_support_iff, h]
  by_cases hβ : β ∈ s
  · simp [hβ, hc β hβ]
  · simp [hβ]

/-- Changing the signs of the coefficients of an `m`-homogeneous polynomial keeps the degree, the
support and the moduli of the coefficients. -/
private lemma signed_sum_monomial {σ : Type*} {m : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous m) {ε : (σ →₀ ℕ) → ℂ} (hε : ∀ α, ε α = 1 ∨ ε α = -1) :
    (∑ α ∈ P.support, monomial α (ε α * P.coeff α)).IsHomogeneous m ∧
      (∑ α ∈ P.support, monomial α (ε α * P.coeff α)).support = P.support ∧
      ∀ α ∈ P.support,
        ‖(∑ α ∈ P.support, monomial α (ε α * P.coeff α)).coeff α‖ = ‖P.coeff α‖ := by
  have hε1 : ∀ α, ‖ε α‖ = 1 := fun α ↦ by rcases hε α with h | h <;> simp [h]
  obtain ⟨hs, hc⟩ := support_and_coeff_sum_monomial P.support (fun α ↦ ε α * P.coeff α)
    fun α hα ↦ mul_ne_zero (norm_ne_zero_iff.1 (by rw [hε1]; exact one_ne_zero))
      (mem_support_iff.1 hα)
  refine ⟨IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _
    (hP.degree_eq_sum_deg_support hα).symm, hs, fun α hα ↦ ?_⟩
  rw [hc α hα, norm_mul, hε1, one_mul]

/-- The point of the net given by `w`: its coordinates are the `G`-th roots of unity `e^{2πiw_j/G}`.
-/
private def netPoint {n G : ℕ} (w : Fin n → Fin G) (i : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((w i : ℕ) : ℂ) / G)

private lemma norm_netPoint {n G : ℕ} (w : Fin n → Fin G) (i : Fin n) : ‖netPoint w i‖ = 1 :=
  norm_exp_two_pi_mul_I_div G (w i)

/-- The net of the `35m`-th roots of unity is fine enough for `m`-homogeneous polynomials: there is
a point `w` of the net with `‖Q‖_∞ ≤ 2 Re Q(w)`, by Schwarz's lemma on a line through a maximum. -/
private lemma exists_netPoint_supNorm_le {m n : ℕ} (hm : 1 ≤ m) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous m) :
    ∃ w : Fin n → Fin (35 * m), supNorm Q ≤ 2 * (eval (netPoint w) Q).re := by
  have hG : 0 < 35 * m := by omega
  set N := supNorm Q with hN
  have hN0 : 0 ≤ N := supNorm_nonneg Q
  obtain ⟨z, hz1, hz⟩ := exists_torus_eval_eq_supNorm (by omega) hQ
  choose w hw using fun i ↦ exists_norm_sub_exp_le hG (hz1 i)
  have hw' : ∀ i, ‖z i - netPoint w i‖ ≤ Real.pi / (35 * m : ℕ) := hw
  refine ⟨w, ?_⟩
  set R : ℝ := 35 / Real.pi with hR
  have hpi := Real.pi_pos
  have hR1 : 1 < R := by rw [hR, one_lt_div hpi]; linarith [Real.pi_lt_four]
  let f : ℂ → ℂ := fun s ↦ eval (fun i ↦ netPoint w i + s * (z i - netPoint w i)) Q
  have hfd : Differentiable ℂ f := by
    simp only [f, eval_eq']; fun_prop
  have hfb : ∀ s ∈ Metric.ball (0 : ℂ) R, ‖f s‖ ≤ Real.exp 1 * N := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    refine (norm_eval_le_pow_mul_supNorm hQ (r := 1 + 1 / m) (by positivity) fun i ↦ ?_).trans ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_netPoint, norm_mul]
      gcongr
      calc ‖s‖ * ‖z i - netPoint w i‖ ≤ R * (Real.pi / (35 * m : ℕ)) := by
            gcongr; exact hw' i
        _ = 1 / m := by rw [hR]; push_cast; field_simp
    · rw [← hN]
      gcongr
      have := Real.add_one_le_exp (1 / (m : ℝ))
      calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / m) ^ m := by gcongr; linarith
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := 0) (R₁ := R)
    (R₂ := 2 * (Real.exp 1 * N)) (z := 1) hfd.differentiableOn (fun s hs ↦ by
      rw [mem_closedBall_iff_norm]
      refine (norm_sub_le _ _).trans ?_
      have := hfb s hs
      have := hfb 0 (by simpa using by linarith)
      linarith) (by simpa using hR1)
  have e1 : f 1 = N := by simp only [f]; rw [← hz]; congr 1; congr; funext i; ring
  have e0 : f 0 = eval (netPoint w) Q := by simp only [f]; congr 1; congr; funext i; ring
  rw [e1, e0, dist_eq_norm, dist_zero_right, norm_one, mul_one] at hS
  have hre := (Complex.re_le_norm _).trans hS
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have hnum : 2 * (Real.exp 1 * N) / R ≤ N / 2 := by
    have h1 : 2 * (Real.exp 1 * N) / R = (2 * Real.exp 1 * Real.pi / 35) * N := by
      rw [hR]; field_simp
    have h2 : 2 * Real.exp 1 * Real.pi / 35 ≤ 1 / 2 := by
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.pi_lt_d2
      have : Real.exp 1 * Real.pi ≤ 2.7182818286 * 3.15 := by gcongr
      linarith
    rw [h1]; calc _ ≤ 1 / 2 * N := by gcongr
      _ = _ := by ring
  linarith

/-- **Random homogeneous polynomials**: for every family `(c_α)` of coefficients, `|α| = m`, there
are signs such that `‖∑ ε_α c_α z^α‖_∞ ≤ 2 (2 n log(35 m) ∑ |c_α|²)^{1/2}`. -/
theorem exists_signs_supNorm_le {m n : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous m) :
    ∃ ε : (Fin n →₀ ℕ) → ℂ, (∀ α, ε α = 1 ∨ ε α = -1) ∧
      supNorm (∑ α ∈ P.support, monomial α (ε α * P.coeff α)) ≤
        2 * √(2 * n * Real.log (35 * m) * ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) := by
  let v : (Fin n → Fin (35 * m)) → P.support → ℝ := fun w α ↦
    (P.coeff α * ∏ i, netPoint w i ^ (α : Fin n →₀ ℕ) i).re
  set V := ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 with hV
  obtain ⟨ε, hε, h⟩ := exists_signs_sum_le (s := univ) v (V := V) (fun w _ ↦ by
    rw [hV, ← sum_coe_sort P.support]
    refine sum_le_sum fun α _ ↦ ?_
    rw [← sq_abs]
    gcongr
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_prod]
    simp [norm_netPoint])
  let ε' : (Fin n →₀ ℕ) → ℂ := fun α ↦ if hα : α ∈ P.support then (ε ⟨α, hα⟩ : ℂ) else 1
  have hε' : ∀ α, ε' α = 1 ∨ ε' α = -1 := fun α ↦ by
    simp only [ε']
    split_ifs with hα
    · rcases hε ⟨α, hα⟩ with h | h <;> simp [h]
    · simp
  refine ⟨ε', hε', ?_⟩
  obtain ⟨w, hw⟩ := exists_netPoint_supNorm_le hm (signed_sum_monomial hP hε').1
  have hQe : (eval (netPoint w) (∑ α ∈ P.support, monomial α (ε' α * P.coeff α))).re =
      ∑ α, ε α * v w α := by
    rw [map_sum, Complex.re_sum, ← sum_coe_sort P.support]
    refine sum_congr rfl fun α _ ↦ ?_
    simp only [eval_monomial, ε', v, α.property, dite_eq_left,
      Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hfin := h w (mem_univ w)
  have hcard : (univ : Finset (Fin n → Fin (35 * m))).card = (35 * m) ^ n := by simp
  have e : 2 * V * Real.log (((35 * m) ^ n : ℕ) : ℝ) = 2 * n * Real.log (35 * m) * V := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [hcard, e, ← hQe] at hfin
  linarith

/-- The estimate for the Bohr radius given by random polynomials with the coefficients
`m! / α!`. -/
theorem bohrRadius_pow_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bohrRadius n * n) ^ m ≤
      2 * √(2 * n * Real.log (35 * m) * (m.factorial * (n : ℝ) ^ m)) := by
  set P : MvPolynomial (Fin n) ℂ := (∑ i, X i) ^ m with hPdef
  have hP : P.IsHomogeneous m := by
    have := (IsHomogeneous.sum univ (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℂ)) 1
      fun i _ ↦ isHomogeneous_X ℂ i).pow m
    simpa using this
  have hc : ∀ α ∈ P.support, P.coeff α = (α.multinomial : ℂ) := by
    intro α hα
    have h := hP (mem_support_iff.1 hα)
    rw [hPdef, coeff_sum_X_pow_of_fintype, ite_eq_left]
    rw [← h, Finsupp.weight_apply]; simp
  have hcn : ∀ α ∈ P.support, ‖P.coeff α‖ = α.multinomial := fun α hα ↦ by
    rw [hc α hα, Complex.norm_natCast]
  have hsum : ∑ α ∈ P.support, ‖P.coeff α‖ = (n : ℝ) ^ m := by
    have h1 : eval (fun _ ↦ (1 : ℂ)) P = (n : ℂ) ^ m := by simp [hPdef]
    rw [eval_eq'] at h1
    simp only [one_pow, prod_const_one, mul_one] at h1
    have h2 : ((∑ α ∈ P.support, ‖P.coeff α‖ : ℝ) : ℂ) = ((n : ℝ) ^ m : ℝ) := by
      push_cast; rw [← h1]
      exact sum_congr rfl fun α hα ↦ by rw [hcn α hα, hc α hα]; simp
    exact_mod_cast h2
  have hsq : ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 ≤ m.factorial * (n : ℝ) ^ m := by
    rw [← hsum, mul_sum]
    refine sum_le_sum fun α hα ↦ ?_
    rw [sq, hcn α hα]
    gcongr
    have h := hP (mem_support_iff.1 hα)
    have : (α.sum fun _ k ↦ k) = m := by rw [← h, Finsupp.weight_apply]; simp
    rw [Finsupp.multinomial_eq, Nat.multinomial, ← this, Finsupp.sum]
    exact Nat.div_le_self _ _
  obtain ⟨ε, hε, h⟩ := exists_signs_supNorm_le hm hP
  set Q := ∑ α ∈ P.support, monomial α (ε α * P.coeff α) with hQ
  obtain ⟨-, hQs, hQc⟩ := signed_sum_monomial hP hε
  rw [← hQ] at hQs hQc
  have hK := sum_norm_coeff_mul_pow_le hn (isGreatest_bohrRadius hn).1.1 le_rfl Q
  have e : ∑ α ∈ Q.support, ‖Q.coeff α‖ * bohrRadius n ^ α.degree = (bohrRadius n * n) ^ m := by
    rw [hQs, mul_pow, ← hsum, mul_sum]
    refine sum_congr rfl fun α hα ↦ ?_
    rw [hQc α hα, show α.degree = m from (hP.degree_eq_sum_deg_support hα).symm, mul_comm]
  rw [e] at hK
  refine hK.trans (h.trans ?_)
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  gcongr

/-- `8 e^m m m! ≤ (4 (m - 1))^m` for `m = k + 6`. -/
private lemma eight_mul_exp_pow_mul_factorial_le (k : ℕ) :
    8 * Real.exp 1 ^ (k + 6) * ((k + 6 : ℕ) * (k + 6).factorial) ≤
      (4 * ((k : ℝ) + 5)) ^ (k + 6) := by
  have he := Real.exp_one_lt_d9
  have := Real.exp_pos 1
  induction k with
  | zero =>
    have h6 : Real.exp 1 ^ 6 ≤ 404 := by
      calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
        _ ≤ 404 := by norm_num
    have e : 8 * Real.exp 1 ^ (0 + 6) * (((0 + 6 : ℕ) : ℝ) * (0 + 6).factorial) =
        34560 * Real.exp 1 ^ 6 := by norm_num [Nat.factorial]; ring
    rw [e]
    have : (34560 : ℝ) * 404 ≤ (4 * (((0 : ℕ) : ℝ) + 5)) ^ (0 + 6) := by norm_num
    linarith
  | succ k ih =>
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : 2 * (4 * ((k : ℝ) + 5)) ^ (k + 6) ≤ (4 * ((k : ℝ) + 6)) ^ (k + 6) := by
      have hb := one_add_mul_le_pow (a := 1 / ((k : ℝ) + 5)) (by
        have : 0 ≤ 1 / ((k : ℝ) + 5) := by positivity
        linarith) (k + 6)
      have h2 : (2 : ℝ) ≤ (1 + 1 / ((k : ℝ) + 5)) ^ (k + 6) := by
        refine le_trans ?_ hb
        rw [mul_one_div]; push_cast
        have : 1 ≤ ((k : ℝ) + 6) / (k + 5) := by rw [one_le_div (by positivity)]; linarith
        linarith
      calc 2 * (4 * ((k : ℝ) + 5)) ^ (k + 6)
          ≤ (1 + 1 / ((k : ℝ) + 5)) ^ (k + 6) * (4 * ((k : ℝ) + 5)) ^ (k + 6) := by gcongr
        _ = _ := by rw [← mul_pow]; congr 1; field_simp; ring
    have h3 : Real.exp 1 * ((k : ℝ) + 7) ^ 2 ≤ 8 * (k + 6) ^ 2 := by
      nlinarith
    have hL : 8 * Real.exp 1 ^ (k + 1 + 6) * ((k + 1 + 6 : ℕ) * (k + 1 + 6).factorial) * (k + 6) =
        (Real.exp 1 * ((k : ℝ) + 7) ^ 2) *
          (8 * Real.exp 1 ^ (k + 6) * ((k + 6 : ℕ) * (k + 6).factorial)) := by
      rw [show k + 1 + 6 = (k + 6) + 1 by ring, Nat.factorial_succ, pow_succ (Real.exp 1)]
      push_cast; ring
    have hR : (4 * (((k + 1 : ℕ) : ℝ) + 5)) ^ (k + 1 + 6) =
        4 * ((k : ℝ) + 6) * (4 * ((k : ℝ) + 6)) ^ (k + 6) := by
      rw [show k + 1 + 6 = (k + 6) + 1 by ring, pow_succ]; push_cast; ring
    rw [hR]
    have h6 : (0 : ℝ) < k + 6 := by positivity
    refine le_of_mul_le_mul_right ?_ h6
    rw [hL]
    calc _ ≤ (8 * ((k : ℝ) + 6) ^ 2) * (4 * ((k : ℝ) + 5)) ^ (k + 6) := by gcongr
      _ = 4 * ((k : ℝ) + 6) ^ 2 * (2 * (4 * ((k : ℝ) + 5)) ^ (k + 6)) := by ring
      _ ≤ 4 * ((k : ℝ) + 6) ^ 2 * (4 * ((k : ℝ) + 6)) ^ (k + 6) := by gcongr
      _ = _ := by ring

/-- `log (35 m) ≤ m` for `m ≥ 6`. -/
private lemma log_thirtyFive_mul_le (m : ℕ) (hm : 6 ≤ m) : Real.log (35 * m) ≤ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he := Real.exp_one_gt_d9
  have h : ∀ k : ℕ, 35 * ((k : ℝ) + 6) ≤ Real.exp 1 ^ (k + 6) := by
    intro k
    have h6 : (210 : ℝ) ≤ Real.exp 1 ^ 6 := by
      calc (210 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
        _ ≤ _ := by gcongr
    have hb := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) k
    have h2 : 1 + (k : ℝ) ≤ Real.exp 1 ^ k := by
      refine le_trans (by linarith) (hb.trans ?_)
      gcongr; linarith
    rw [pow_add]
    calc 35 * ((k : ℝ) + 6) ≤ (1 + k) * 210 := by have := k.cast_nonneg (α := ℝ); linarith
      _ ≤ _ := by gcongr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := h k
  rw [← Real.exp_natCast_mul, mul_one] at this
  push_cast at this ⊢
  exact this

private lemma exp_natCast_le_pow (k : ℕ) : Real.exp k ≤ 2.7182818286 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  gcongr
  exact Real.exp_one_lt_d9.le

/-- `n / 36 ≤ log n` for `1 < n < 149`; then `1/3 ≤ 2 √(log n / n)`. -/
private lemma div_thirtySix_le_log {n : ℕ} (hn : 1 < n) (h : n < 149) :
    (n : ℝ) / 36 ≤ Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.lt_or_ge n 25 with h1 | h1
  · have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : (n : ℝ) ≤ 24 := by exact_mod_cast (by omega : n ≤ 24)
    linarith [Real.log_two_gt_d9]
  rcases Nat.lt_or_ge n 109 with h2 | h2
  · have h3 : (n : ℝ) ≤ 108 := by exact_mod_cast (by omega : n ≤ 108)
    have h4 : (25 : ℝ) ≤ n := by exact_mod_cast h1
    have : (3 : ℝ) ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le hn0]
      have := exp_natCast_le_pow 3; norm_num at this; linarith
    linarith
  · have h3 : (n : ℝ) ≤ 148 := by exact_mod_cast (by omega : n ≤ 148)
    have h4 : (109 : ℝ) ≤ n := by exact_mod_cast h2
    have : (9 : ℝ) ≤ 2 * Real.log n := by
      rw [← Real.log_rpow hn0, Real.le_log_iff_exp_le (by positivity)]
      have := exp_natCast_le_pow 9; norm_num at this ⊢; nlinarith
    linarith

/-- `8 n log(35 m) m! ≤ (4 x)^m` if `m ≥ 6`, `n ≤ e^m` and `m - 1 ≤ x`; used with `x = log n` and
`m = ⌈x⌉`. -/
private lemma eight_mul_log_mul_factorial_le {m : ℕ} {n x : ℝ} (hm : 6 ≤ m)
    (hnm : n ≤ Real.exp 1 ^ m) (hmx : (m : ℝ) - 1 ≤ x) :
    8 * n * Real.log (35 * m) * m.factorial ≤ (4 * x) ^ m := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by linarith)
  calc _ ≤ 8 * Real.exp 1 ^ m * m * m.factorial := by
        have := log_thirtyFive_mul_le m hm; gcongr
    _ ≤ (4 * ((m : ℝ) - 1)) ^ m := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
        have := eight_mul_exp_pow_mul_factorial_le k
        rw [← hk] at this
        have e : (m : ℝ) - 1 = k + 5 := by rw [hk]; push_cast; ring
        rw [e]; linarith
    _ ≤ _ := by
        gcongr
        linarith

/-- The right inequality in (9), of Boas and Khavinson: `K_n ≤ 2 √(log n / n)` for `n > 1`. -/
theorem bohrRadius_le_two_mul_sqrt {n : ℕ} (hn : 1 < n) :
    bohrRadius n ≤ 2 * √(Real.log n / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK0 : 0 < bohrRadius n := (isGreatest_bohrRadius hn.le).1.1
  rcases Nat.lt_or_ge n 149 with h | h
  · refine (bohrRadius_le_one_third hn.le).trans ?_
    have hlog := div_thirtySix_le_log hn h
    have : (1 / 6 : ℝ) ≤ √(Real.log n / n) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hn0]; linarith
    linarith
  set x := Real.log n with hx
  have hn149 : (149 : ℝ) ≤ n := by exact_mod_cast h
  have hx5 : 5 < x := by
    rw [hx, Real.lt_log_iff_exp_lt hn0]
    have := exp_natCast_le_pow 5
    norm_num at this; linarith
  set m := ⌈x⌉₊
  have hm6 : 6 ≤ m := by
    have : 5 < m := Nat.lt_ceil.2 (by exact_mod_cast hx5)
    omega
  have hxm : x ≤ m := Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmain := bohrRadius_pow_le (n := n) (m := m) (by omega) hn.le
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by
    have : (6 : ℝ) ≤ m := by exact_mod_cast hm6
    linarith)
  have hsq : ((bohrRadius n * n) ^ m) ^ 2 ≤
      8 * n * Real.log (35 * m) * (m.factorial * (n : ℝ) ^ m) := by
    calc _ ≤ (2 * √(2 * n * Real.log (35 * m) * (m.factorial * (n : ℝ) ^ m))) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : (bohrRadius n ^ 2 * n) ^ m ≤ 8 * n * Real.log (35 * m) * m.factorial := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hn0 m)
    calc _ = ((bohrRadius n * n) ^ m) ^ 2 := by
          rw [← mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
          ring
      _ ≤ _ := hsq.trans (le_of_eq (by ring))
  have hnexp : (n : ℝ) ≤ Real.exp 1 ^ m := by
    rw [← Real.exp_natCast_mul, mul_one, ← Real.log_le_iff_le_exp hn0]; exact hxm
  have h2 := eight_mul_log_mul_factorial_le hm6 hnexp (x := x) (by linarith)
  have h3 : bohrRadius n ^ 2 * n ≤ 4 * x :=
    le_of_pow_le_pow_left₀ (by omega) (by linarith) (h1.trans h2)
  have h4 : (bohrRadius n / 2) ≤ √(x / n) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn0]; linarith
  linarith

/-- **Formula (10)**: `K_n = b(n) √(log n / n)` with `γ ≤ b(n) ≤ 2`, `γ > 0` an absolute
constant. -/
theorem formula10 :
    ∃ γ : ℝ, 0 < γ ∧ ∃ b : ℕ → ℝ, ∀ n : ℕ, 1 < n →
      bohrRadius n = b n * √(Real.log n / n) ∧ γ ≤ b n ∧ b n ≤ 2 := by
  obtain ⟨γ, hγ, h⟩ := theorem2
  refine ⟨γ, hγ, fun n ↦ bohrRadius n / √(Real.log n / n), fun n hn ↦ ?_⟩
  have hpos : 0 < √(Real.log n / n) := by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    positivity
  exact ⟨(div_mul_cancel₀ _ hpos.ne').symm, (le_div_iff₀ hpos).2 (h n hn.le),
    (div_le_iff₀ hpos).2 (bohrRadius_le_two_mul_sqrt hn)⟩

/-- A random `m`-homogeneous polynomial with all the `D = binom(n+m-1, m)` coefficients of modulus
one and norm at most `2 (2 n log(35 m) D)^{1/2}`. -/
private lemma exists_unimodular_supNorm_le {m n : ℕ} (hm : 1 ≤ m) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q.IsHomogeneous m ∧
      Q.support.card = (n + m - 1).choose m ∧ (∀ α ∈ Q.support, ‖Q.coeff α‖ = 1) ∧
      supNorm Q ≤ 2 * √(2 * n * Real.log (35 * m) * (n + m - 1).choose m) := by
  set A : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ m with hA
  have hcard : A.card = (n + m - 1).choose m := by
    rw [hA, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  set P : MvPolynomial (Fin n) ℂ := ∑ α ∈ A, monomial α 1 with hPdef
  obtain ⟨hPs, hPc⟩ := support_and_coeff_sum_monomial A (fun _ ↦ 1) fun _ _ ↦ one_ne_zero
  rw [← hPdef] at hPs hPc
  have hP : P.IsHomogeneous m := by
    refine IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum]
    exact (mem_finsuppAntidiag.1 hα).1
  obtain ⟨ε, hε, h⟩ := exists_signs_supNorm_le hm hP
  obtain ⟨hQ, hQs, hQc⟩ := signed_sum_monomial hP hε
  have hsq : ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 = (n + m - 1).choose m := by
    rw [← hcard, hPs, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun α hα ↦ by rw [hPc α hα, norm_one, one_pow, Nat.cast_one]
  rw [hsq] at h
  refine ⟨_, hQ, by rw [hQs, hPs, hcard], fun α hα ↦ ?_, h⟩
  rw [hQs] at hα
  rw [hQc α hα, hPc α (hPs ▸ hα), norm_one]

/-- Corollary 1 gives the right value of `S(m, n)` up to a factor less than `c^m`:
`binom(n+m-1, m)^{(m-1)/(2m)} ≤ c^m S(m, n)` for an absolute constant `c > 1`. -/
theorem exists_choose_rpow_le_pow_mul_sidonConst :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 < m → 1 < n →
      ((n + m - 1).choose m : ℝ) ^ (((m : ℝ) - 1) / (2 * m)) ≤ c ^ m * sidonConst m n := by
  refine ⟨34, by norm_num, fun m n hm hn ↦ ?_⟩
  have hm1 : 1 ≤ m := hm.le
  have hn1 : 1 ≤ n := hn.le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set D : ℝ := ((n + m - 1).choose m : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]
    exact_mod_cast Nat.choose_pos (by omega)
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by linarith)
  have hS0 := sidonConst_nonneg m n
  obtain ⟨Q, hQ, hQcard, hQc, hQn⟩ := exists_unimodular_supNorm_le (n := n) hm1
  rw [← hD] at hQn
  have hsum : coeffSum Q = D := by
    rw [coeffSum, sum_congr rfl hQc, sum_const, nsmul_eq_mul, mul_one, hQcard]
  have h1 : √D ≤ sidonConst m n * (2 * √(2 * n * Real.log (35 * m))) := by
    have h := (coeffSum_le_sidonConst_mul hQ).trans (mul_le_mul_of_nonneg_left hQn hS0)
    rw [hsum, Real.sqrt_mul (by positivity)] at h
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hD0)
    rw [Real.mul_self_sqrt hD0.le]
    linear_combination h
  have h4 : 0 < √((n : ℝ) / m) := Real.sqrt_pos.2 (by positivity)
  have h5 : √(2 * n * Real.log (35 * m)) ≤ √70 * m * √((n : ℝ) / m) := by
    have hlog : Real.log (35 * m) ≤ 35 * m := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 35 * m by positivity)
      linarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc 2 * (n : ℝ) * Real.log (35 * m) ≤ 2 * n * (35 * m) := by gcongr
      _ = 70 * (m : ℝ) ^ 2 * (n / m) := by
          field_simp
          ring
  have h70 : √70 ≤ 17 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h6 : 17 * (m : ℝ) ≤ 34 ^ m := by
    have h7 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h8 : (17 : ℝ) ≤ 17 ^ m := le_self_pow₀ (by norm_num) (by omega)
    calc _ ≤ (17 : ℝ) ^ m * 2 ^ m := by gcongr
      _ = _ := by
        rw [← mul_pow]
        norm_num
  refine le_of_mul_le_mul_right ?_ h4
  calc _ ≤ √D := rpow_choose_mul_sqrt_div_le hm1 hn1
    _ ≤ sidonConst m n * (2 * (17 / 2 * m * √((n : ℝ) / m))) := by
        refine h1.trans ?_
        gcongr
        exact h5.trans (by gcongr)
    _ = 17 * m * sidonConst m n * √((n : ℝ) / m) := by ring
    _ ≤ _ := by gcongr

/-- The estimate `S(m, n) ≥ c^{-m} (n/m)^{(m-1)/2}`: for fixed `m` the order of growth in (7) is
the right one. -/
theorem exists_rpow_le_pow_mul_sidonConst :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 < m → 1 < n →
      ((n : ℝ) / m) ^ (((m : ℝ) - 1) / 2) ≤ c ^ m * sidonConst m n := by
  obtain ⟨c, hc, h⟩ := exists_choose_rpow_le_pow_mul_sidonConst
  refine ⟨c, hc, fun m n hm hn ↦ le_trans ?_ (h m n hm hn)⟩
  have hm1 : (0 : ℝ) ≤ m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm.le
    linarith
  have e : ((n : ℝ) / m) ^ (((m : ℝ) - 1) / 2) =
      (((n : ℝ) / m) ^ m) ^ (((m : ℝ) - 1) / (2 * m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  rw [e]
  exact Real.rpow_le_rpow (by positivity) (div_pow_le_choose hn.le) (by positivity)

/-- **The exponent `2m/(m+1)` in (3) cannot be improved**: for `0 < q < 2m/(m+1)` there is no
constant `C`, independent of `n`, with `(∑ |a_α|^q)^{1/q} ≤ C ‖P‖_∞` for all `m`-homogeneous
polynomials. -/
theorem exists_mul_supNorm_lt_of_lt {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q)
    (hqm : q < 2 * m / (m + 1)) (C : ℝ) :
    ∃ n : ℕ, ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧
      C * supNorm P < (∑ α ∈ P.support, ‖P.coeff α‖ ^ q) ^ (1 / q) := by
  by_contra hcon
  push Not at hcon
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set e : ℝ := 1 / q - 1 / 2 with he
  have hme : 0 < m * e - 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hqm
    have h1 : ((m : ℝ) + 1) / (2 * m) < 1 / q := by
      rw [div_lt_div_iff₀ (by positivity) hq]
      linarith
    have h2 : (m : ℝ) * ((m + 1) / (2 * m)) = (m + 1) / 2 := by field_simp
    have h3 := mul_lt_mul_of_pos_left h1 hm0
    rw [he]
    linarith
  have he0 : 0 ≤ e := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.1 h).le
    linarith
  set K : ℝ := max C 1 * (2 * √(2 * Real.log (35 * m))) with hK
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  obtain ⟨n, hn, hn1⟩ :=
    (((tendsto_rpow_atTop hme).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (K * (m : ℝ) ^ (m * e)) |>.and (eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set D : ℝ := ((n + m - 1).choose m : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]
    exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨Q, hQ, hQcard, hQc, hQn⟩ := exists_unimodular_supNorm_le (n := n) hm
  rw [← hD] at hQn
  have hsum : ∑ α ∈ Q.support, ‖Q.coeff α‖ ^ q = D := by
    rw [sum_congr rfl fun α hα ↦ by rw [hQc α hα, Real.one_rpow], sum_const, nsmul_eq_mul, mul_one,
      hQcard]
  have h1 : D ^ (1 / q) ≤ K * √n * √D := by
    have h := (hcon n Q hQ).trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (supNorm_nonneg Q))
    rw [hsum] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hQn (by positivity)).trans (le_of_eq ?_))
    rw [hK, show 2 * (n : ℝ) * Real.log (35 * m) * D = 2 * Real.log (35 * m) * n * D by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have h2 : D ^ e ≤ K * √n := by
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hD0)
    rwa [Real.sqrt_eq_rpow D, ← Real.rpow_add hD0, he, sub_add_cancel, ← Real.sqrt_eq_rpow]
  have h3 : ((n : ℝ) / m) ^ (m * e) ≤ K * √n := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (div_pow_le_choose hn1) he0).trans h2
  rw [Real.div_rpow hn0.le hm0.le, div_le_iff₀ (by positivity), Real.sqrt_eq_rpow] at h3
  have h4 : (n : ℝ) ^ (m * e - 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (m * e) := by
    rw [← Real.rpow_add hn0, sub_add_cancel]
  refine hn.not_ge (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hn0 (1 / 2)))
  rw [Function.comp_apply, h4]
  exact h3.trans_eq (by ring)

end BohnenblustHille
