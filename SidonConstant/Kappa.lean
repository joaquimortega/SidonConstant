/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs

/-!
# The constant `κ`

The product `∏_p sinc(π / p)` over the prime numbers converges to a positive number, and `κ = (∏_p
sinc(π / p))⁻¹ = 2.209…` (Lemma 1 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant
for homogeneous polynomials*, arXiv:0903.1455).

For the numerical value, `sinc(π / p)` is compared with `(1 - p⁻²)^{π²/6}`: the product of the
latter over all primes is `(6/π²)^{π²/6}`, by Euler's product for `ζ(2)`, and the quotients differ
from `1` by `O(p⁻⁴)`, so that a few primes are enough.

## Implementation notes

The primes up to `13` are computed (`π` to six decimals, Taylor polynomials of `sin` of degree `5`
and `7`); for `p ≥ 17` one has `0 ≤ log sinc(π / p) - (π²/6) log (1 - p⁻²) ≤ 0.33 p⁻⁴`. The
logarithmic form of the two inequalities is used, so that no real powers occur.
This differs from step 5 of the blueprint only in that form: logarithms replace the real powers
`(1 - t²)^{π²/6}` and the bound `1 - y + y²/2`.
-/

open Real

@[expose] public noncomputable section

namespace SidonConstant

/-! ### Taylor bounds -/

/-- A function that vanishes at `0` and has a nonnegative derivative on `[0, ∞)` is nonnegative
there. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ (hd y).hasDerivWithinAt)
      fun y hy ↦ h y (interior_subset (s := Set.Ici (0 : ℝ)) hy)
  simpa [h0] using hm Set.self_mem_Ici hx hx

/-- Upper Taylor bound of degree `4` for `cos`. -/
private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (f' := fun y ↦ sin y - (y - y ^ 3 / 6)) (by simp)
    (fun y ↦ by
      have := ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
      exact this.congr_deriv (by push_cast; ring))
    (fun y hy ↦ by
      rcases hy.eq_or_lt with rfl | hy
      · simp
      · linarith [sin_gt_sub_cube hy]) hx
  linarith

/-- Upper Taylor bound of degree `5` for `sin`. -/
private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (by simp)
    (fun y ↦ by
      have := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
      exact this.congr_deriv (by push_cast; ring))
    (fun y hy ↦ by linarith [cos_le_taylor4 hy]) hx
  linarith

/-- Lower Taylor bound of degree `6` for `cos`. -/
private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun y ↦ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (by simp)
    (fun y ↦ by
      have := (hasDerivAt_cos y).sub ((((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 y).div_const 24))).sub ((hasDerivAt_pow 6 y).div_const 720))
      exact this.congr_deriv (by push_cast; ring))
    (fun y hy ↦ by linarith [sin_le_taylor5 hy]) hx
  linarith

/-- Lower Taylor bound of degree `7` for `sin`. -/
private lemma taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun y ↦ sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (f' := fun y ↦ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (by simp)
    (fun y ↦ by
      have := (hasDerivAt_sin y).sub ((((hasDerivAt_id' y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub
          ((hasDerivAt_pow 7 y).div_const 5040))
      exact this.congr_deriv (by push_cast; ring))
    (fun y hy ↦ by linarith [taylor6_le_cos hy]) hx
  linarith

/-- Upper Taylor bound of degree `4` for `sinc`. -/
private lemma sinc_le_taylor {x : ℝ} (hx : 0 < x) : sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  rw [sinc_of_ne_zero hx.ne', div_le_iff₀ hx]
  linarith [sin_le_taylor5 hx.le]

/-- Lower Taylor bound of degree `6` for `sinc`. -/
private lemma taylor_le_sinc {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ sinc x := by
  rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
  linarith [taylor7_le_sin hx.le]

/-! ### Comparison of `sinc(π t)` with `(1 - t²)^{π²/6}` -/

/-- `log (1 - u) = -u - u²/2` up to an error of order `u³`, for small `u ≥ 0`. -/
private lemma abs_log_one_sub_add_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    |u + u ^ 2 / 2 + log (1 - u)| ≤ 102 / 100 * u ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg h0]; linarith) 2
  rw [abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 1 / 51 - u by linarith)]

/-- For `0 < t ≤ 1/17`:
`0 ≤ log sinc(π t) - (π²/6) log (1 - t²) ≤ 0.33 t⁴`. -/
private lemma log_sinc_sub_bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 17) :
    0 ≤ log (sinc (π * t)) - π ^ 2 / 6 * log (1 - t ^ 2) ∧
      log (sinc (π * t)) - π ^ 2 / 6 * log (1 - t ^ 2) ≤ 33 / 100 * t ^ 4 := by
  have ha0 : 1.644 ≤ π ^ 2 / 6 := by nlinarith [pi_gt_d6]
  have ha1 : π ^ 2 / 6 ≤ 1.645 := by nlinarith [pi_lt_d6, pi_pos]
  have hx : 0 < π * t := mul_pos pi_pos ht
  have hlo := taylor_le_sinc hx
  have hhi := sinc_le_taylor hx
  obtain ⟨a, ha⟩ : ∃ a, a = π ^ 2 / 6 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t ^ 2 := ⟨_, rfl⟩
  have h2 : (π * t) ^ 2 = 6 * (a * u) := by rw [ha, hu]; ring
  have h4 : (π * t) ^ 4 = 36 * (a * u) ^ 2 := by
    rw [show (π * t) ^ 4 = ((π * t) ^ 2) ^ 2 by ring, h2]; ring
  have h6 : (π * t) ^ 6 = 216 * (a * u) ^ 3 := by
    rw [show (π * t) ^ 6 = ((π * t) ^ 2) ^ 3 by ring, h2]; ring
  rw [h2, h4, h6] at hlo
  rw [h2, h4] at hhi
  rw [← ha] at ha0 ha1 ⊢
  rw [show t ^ 4 = u ^ 2 by rw [hu]; ring, ← hu]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 289 := by rw [hu]; nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = a * u - 3 / 10 * (a * u) ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v + 3 / 70 * (a * u) ^ 3 := ⟨_, rfl⟩
  have hau0 : 0 ≤ a * u := mul_nonneg (by linarith) hu0
  have hau1 : a * u ≤ 1 / 100 := by nlinarith
  have hv0 : 0 ≤ v := by rw [hv]; nlinarith
  have hvw : v ≤ w := by rw [hw]; linarith [pow_nonneg hau0 3]
  have hwau : w ≤ a * u := by
    rw [hw, hv]; nlinarith [mul_nonneg (sq_nonneg (a * u)) (sub_nonneg.2 hau1)]
  have hws : 1 - w ≤ sinc (π * t) := by
    refine le_trans (le_of_eq ?_) hlo
    rw [hw, hv]; ring
  have hsv : sinc (π * t) ≤ 1 - v := by
    refine hhi.trans (le_of_eq ?_)
    rw [hv]; ring
  have hw1 : 0 < 1 - w := by linarith
  have hlow : log (1 - w) ≤ log (sinc (π * t)) := log_le_log hw1 hws
  have hupp : log (sinc (π * t)) ≤ log (1 - v) := log_le_log (hw1.trans_le hws) hsv
  have Lu := abs_le.1 (abs_log_one_sub_add_le hu0 (by linarith))
  have Lv := abs_le.1 (abs_log_one_sub_add_le hv0 (by linarith))
  have Lw := abs_le.1 (abs_log_one_sub_add_le (hv0.trans hvw) (by linarith))
  have hw2 : w ^ 2 ≤ (a * u) ^ 2 := pow_le_pow_left₀ (hv0.trans hvw) hwau 2
  have hw3 : w ^ 3 ≤ (a * u) ^ 3 := pow_le_pow_left₀ (hv0.trans hvw) hwau 3
  have hv3 : v ^ 3 ≤ (a * u) ^ 3 := pow_le_pow_left₀ hv0 (hvw.trans hwau) 3
  have hv2 : (a * u) ^ 2 - 3 / 5 * (a * u) ^ 3 ≤ v ^ 2 := by
    rw [hv]; nlinarith [sq_nonneg ((a * u) ^ 2)]
  have La0 := mul_le_mul_of_nonneg_left Lu.1 (show 0 ≤ a by linarith)
  have La1 := mul_le_mul_of_nonneg_left Lu.2 (show 0 ≤ a by linarith)
  have hc0 : 28 / 100 ≤ a / 2 - a ^ 2 / 5 := by nlinarith
  have hc1 : a / 2 - a ^ 2 / 5 ≤ 282 / 1000 := by nlinarith
  have ha3 : a ^ 3 ≤ 446 / 100 := (pow_le_pow_left₀ (by linarith) ha1 3).trans (by norm_num)
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  have hE : (132 / 100 * a ^ 3 + 102 / 100 * a) * u ^ 3 ≤ 8 * u ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hu3
  have huu : u ^ 3 ≤ u ^ 2 / 289 := by
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu1)]
  have hm0 := mul_le_mul_of_nonneg_right hc0 (sq_nonneg u)
  have hm1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg u)
  have hau3 : 0 ≤ (a * u) ^ 3 := pow_nonneg hau0 3
  have hu2 := sq_nonneg u
  constructor
  · linarith only [Lw.1, La1, hlow, hw, hv, hw2, hw3, hm0, hE, huu, hau3, hu2]
  · linarith only [Lv.2, La0, hupp, hv, hv2, hv3, hm1, hE, huu, hau3, hu2]

/-! ### Convergence and positivity -/

/-- `|π / p| < π` for a prime `p`. -/
private lemma abs_pi_div_prime_lt (p : Nat.Primes) : |π / (p : ℕ)| < π := by
  have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  rw [abs_of_pos (div_pos pi_pos (by linarith))]
  exact div_lt_self pi_pos (by linarith)

/-- `0 < sinc(π / p)` for every prime `p`. -/
theorem sinc_pi_div_prime_pos (p : Nat.Primes) : 0 < sinc (π / (p : ℕ)) :=
  sinc_pos (abs_pi_div_prime_lt p)

/-- `∑_p p^{-k}` converges for `k > 1`. -/
private lemma summable_prime_inv_pow {k : ℕ} (hk : 1 < k) :
    Summable fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ k :=
  (summable_one_div_nat_pow.2 hk).comp_injective (i := fun p : Nat.Primes ↦ (p : ℕ))
    Subtype.val_injective

/-- The series `∑_p log sinc(π / p)` converges. -/
private lemma summable_log_sinc :
    Summable fun p : Nat.Primes ↦ log (sinc (π / (p : ℕ))) := by
  have h : Summable fun p : Nat.Primes ↦ sinc (π / (p : ℕ)) - 1 := by
    refine Summable.of_norm_bounded ((summable_prime_inv_pow one_lt_two).mul_left (π ^ 2 / 6))
      fun p ↦ ?_
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.pos
    have hx : 0 < π / (p : ℕ) := div_pos pi_pos hp
    have h1 : 1 - (π / (p : ℕ)) ^ 2 / 6 ≤ sinc (π / (p : ℕ)) := by
      rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
      linarith [sin_gt_sub_cube hx]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [sinc_le_one (π / (p : ℕ))])]
    refine (show _ ≤ (π / (p : ℕ)) ^ 2 / 6 by linarith).trans_eq ?_
    ring
  exact (Real.summable_log_one_add_of_summable h).congr fun p ↦ by rw [add_sub_cancel]

/-- The product `∏_p sinc(π / p)` is the exponential of the sum of the logarithms. -/
private lemma hasProd_sinc :
    HasProd (fun p : Nat.Primes ↦ sinc (π / (p : ℕ)))
      (exp (∑' p : Nat.Primes, log (sinc (π / (p : ℕ))))) :=
  summable_log_sinc.hasSum.rexp.congr_fun fun p ↦ (exp_log (sinc_pi_div_prime_pos p)).symm

/-- The product `∏_p sinc(π / p)` converges. -/
theorem multipliable_sinc_pi_div_prime :
    Multipliable fun p : Nat.Primes ↦ sinc (π / (p : ℕ)) :=
  hasProd_sinc.multipliable

/-- The infinite product is positive, so that `κ` is a positive number. -/
theorem tprod_sinc_pi_div_prime_pos : 0 < ∏' p : Nat.Primes, sinc (π / (p : ℕ)) := by
  rw [hasProd_sinc.tprod_eq]
  exact exp_pos _

/-- The partial products are at most `κ`. -/
theorem inv_prod_sinc_le_kappa (s : Finset Nat.Primes) :
    (∏ p ∈ s, sinc (π / (p : ℕ)))⁻¹ ≤ kappa := by
  refine inv_anti₀ tprod_sinc_pi_div_prime_pos ?_
  have h : ∑' p : Nat.Primes, log (sinc (π / (p : ℕ))) ≤
      ∑ p ∈ s, log (sinc (π / (p : ℕ))) := by
    have := summable_log_sinc.neg.sum_le_tsum s fun p _ ↦
      neg_nonneg.2 (log_nonpos (sinc_pi_div_prime_pos p).le (sinc_le_one _))
    rw [tsum_neg, Finset.sum_neg_distrib] at this
    exact neg_le_neg_iff.1 this
  rw [hasProd_sinc.tprod_eq]
  refine (exp_le_exp.2 h).trans_eq ?_
  rw [exp_sum]
  exact Finset.prod_congr rfl fun p _ ↦ exp_log (sinc_pi_div_prime_pos p)

/-- `1 ≤ κ`. -/
theorem one_le_kappa : 1 ≤ kappa := by
  simpa using inv_prod_sinc_le_kappa ∅

/-! ### The value of `κ` -/

/-- `0 < 1 - p⁻²` for a prime `p`. -/
private lemma one_sub_inv_sq_pos (p : Nat.Primes) : (0 : ℝ) < 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith

/-- The series `∑_p log (1 - p⁻²)` converges. -/
private lemma summable_log_one_sub_inv_sq :
    Summable fun p : Nat.Primes ↦ log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) :=
  (Real.summable_log_one_add_of_summable (summable_prime_inv_pow one_lt_two).neg).congr
    fun p ↦ by rw [← sub_eq_add_neg]

/-- Euler's product for `ζ(2)`, in logarithmic form. -/
private lemma tsum_log_one_sub_inv_sq :
    ∑' p : Nat.Primes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) = log (6 / π ^ 2) := by
  have hP : HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℕ) : ℝ) ^ 2)
      (exp (∑' p : Nat.Primes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2))) :=
    summable_log_one_sub_inv_sq.hasSum.rexp.congr_fun fun p ↦
      (exp_log (one_sub_inv_sq_pos p)).symm
  have hC := hP.map Complex.ofRealHom Complex.continuous_ofReal
  have hE := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h1 := (hC.mul hE).unique (hasProd_one.congr_fun fun p ↦ by
    have h0 := Complex.ofReal_ne_zero.2 (one_sub_inv_sq_pos p).ne'
    push_cast at h0
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.cpow_neg,
      Complex.cpow_ofNat]
    push_cast
    rw [← one_div (((p : ℕ) : ℂ) ^ 2), mul_inv_cancel₀ h0])
  rw [riemannZeta_two, Complex.ofRealHom_eq_coe] at h1
  have h2 : exp (∑' p : Nat.Primes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) * (π ^ 2 / 6) = 1 := by
    exact_mod_cast h1
  rw [← log_exp (∑' p : Nat.Primes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2)),
    eq_inv_of_mul_eq_one_left h2, inv_div]

/-- Telescoping bound for `∑_{17 ≤ k < N} k⁻⁴`. -/
private lemma sum_Ico_inv_pow_four_le {N : ℕ} (hN : 17 ≤ N) :
    ∑ k ∈ Finset.Ico 17 N, 1 / (k : ℝ) ^ 4 ≤ 1 / (3 * 16 ^ 3) - 1 / (3 * ((N : ℝ) - 1) ^ 3) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN]
    have h : (17 : ℝ) ≤ N := by exact_mod_cast hN
    have key : 1 / (N : ℝ) ^ 4 ≤ 1 / (3 * ((N : ℝ) - 1) ^ 3) - 1 / (3 * (N : ℝ) ^ 3) := by
      have h1 : (0 : ℝ) < N - 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (N : ℝ) ^ 3 * (6 * (N : ℝ) ^ 2 - 8 * N + 3) :=
        mul_nonneg (by positivity) (by nlinarith)
      nlinarith
    push_cast
    rw [add_sub_cancel_right]
    linarith

/-- The primes up to `13`. -/
private def smallPrimes : Finset Nat.Primes := (Finset.range 14).subtype Nat.Prime

/-- A product over the primes up to `13`, written out. -/
private lemma prod_smallPrimes (f : ℕ → ℝ) :
    ∏ p ∈ smallPrimes, f (p : ℕ) = f 2 * f 3 * f 5 * f 7 * f 11 * f 13 := by
  have h : (Finset.range 14).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
  refine (Finset.prod_subtype_eq_prod_filter f).trans ?_
  simp [h, Finset.prod_insert, mul_assoc]

/-- A prime outside `smallPrimes` is at least `17`. -/
private lemma le_of_notMem_smallPrimes {p : Nat.Primes} (hp : p ∉ smallPrimes) :
    17 ≤ (p : ℕ) := by
  have h : 14 ≤ (p : ℕ) := by
    by_contra h
    exact hp (Finset.mem_subtype.2 (Finset.mem_range.2 (not_le.1 h)))
  have key : ∀ n, Nat.Prime n → 14 ≤ n → 17 ≤ n := by
    intro n hn h14
    by_contra h17
    interval_cases n <;> exact absurd hn (by decide)
  exact key _ p.property h

/-- `∑_{p ≥ 17} p⁻⁴ ≤ 1/(3·16³)`. -/
private lemma tsum_compl_inv_pow_four_le :
    ∑' p : {p : Nat.Primes // p ∉ smallPrimes}, 1 / (((p : Nat.Primes) : ℕ) : ℝ) ^ 4 ≤
      1 / (3 * 16 ^ 3) := by
  refine Real.tsum_le_of_sum_le (fun p ↦ by positivity) fun s ↦ ?_
  let val : {p : Nat.Primes // p ∉ smallPrimes} → ℕ := fun p ↦ ((p : Nat.Primes) : ℕ)
  have hinj : Function.Injective val := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨M, hM⟩ := (s.image val).bddAbove
  have hsub : s.image val ⊆ Finset.Ico 17 (M + 17) := by
    intro n hn
    have hnM : n ≤ M := hM hn
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_Ico.2 ⟨le_of_notMem_smallPrimes p.property, by omega⟩
  rw [← Finset.sum_image (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) hinj.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((sum_Ico_inv_pow_four_le (by omega)).trans (sub_le_self _ ?_))
  have : (17 : ℝ) ≤ ((M + 17 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 17 M
  have : (0 : ℝ) < ((M + 17 : ℕ) : ℝ) - 1 := by linarith
  positivity

/-- Bounds for the product of the six first factors. -/
private lemma prod_smallPrimes_sinc_bounds :
    0.46 < ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) ∧
      1.02759 * (1 - 0.00003) / 2.209 > ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) ∧
      1.02763 / 2.210 < ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) := by
  have h0 := pi_gt_d6
  have h1 := pi_lt_d6
  have h2 : sinc (π / (2 : ℕ)) ∈ Set.Icc (0.6366196 : ℝ) 0.6366200 := by
    have : sinc (π / (2 : ℕ)) = 2 / π := by
      rw [Nat.cast_ofNat, sinc_of_ne_zero (by positivity), sin_pi_div_two, one_div_div]
    rw [this, Set.mem_Icc, le_div_iff₀ pi_pos, div_le_iff₀ pi_pos]
    constructor <;> linarith
  have h3 : sinc (π / (3 : ℕ)) ∈ Set.Icc (0.8269930 : ℝ) 0.8269937 := by
    have : sinc (π / (3 : ℕ)) = 3 * √3 / 2 / π := by
      rw [Nat.cast_ofNat, sinc_of_ne_zero (by positivity), sin_pi_div_three]
      field_simp
    have hs0 : 1.7320508 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
    have hs1 : √3 ≤ 1.7320509 := (sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [this, Set.mem_Icc, le_div_iff₀ pi_pos, div_le_iff₀ pi_pos]
    constructor <;> linarith
  have taylor : ∀ (n : ℕ) (l r : ℝ), 0 < n →
      l ≤ 1 - (3.141593 / n) ^ 2 / 6 + (3.141592 / n) ^ 4 / 120 - (3.141593 / n) ^ 6 / 5040 →
      1 - (3.141592 / n) ^ 2 / 6 + (3.141593 / n) ^ 4 / 120 ≤ r →
      sinc (π / n) ∈ Set.Icc l r := by
    intro n l r hn hl hr
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 0 < π / n := div_pos pi_pos hn'
    have hx0 : 3.141592 / (n : ℝ) ≤ π / n := by gcongr
    have hx1 : π / n ≤ 3.141593 / (n : ℝ) := by gcongr
    have hp : ∀ k : ℕ, (3.141592 / (n : ℝ)) ^ k ≤ (π / n) ^ k ∧
        (π / n) ^ k ≤ (3.141593 / (n : ℝ)) ^ k := fun k ↦
      ⟨pow_le_pow_left₀ (by positivity) hx0 k, pow_le_pow_left₀ hx.le hx1 k⟩
    constructor
    · linarith [taylor_le_sinc hx, (hp 2).2, (hp 4).1, (hp 6).2]
    · linarith [sinc_le_taylor hx, (hp 2).1, (hp 4).2]
  have h5 := taylor 5 0.935489 0.935502 (by norm_num) (by norm_num) (by norm_num)
  have h7 := taylor 7 0.966766 0.966769 (by norm_num) (by norm_num) (by norm_num)
  have h11 := taylor 11 0.986460 0.986461 (by norm_num) (by norm_num) (by norm_num)
  have h13 := taylor 13 0.990295 0.990296 (by norm_num) (by norm_num) (by norm_num)
  rw [prod_smallPrimes fun n ↦ sinc (π / n)]
  have mul : ∀ {x y a b c d : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc c d → 0 ≤ a → 0 ≤ c →
      x * y ∈ Set.Icc (a * c) (b * d) := fun hx hy ha hc ↦
    ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
      mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩
  have h := mul (mul (mul (mul (mul h2 h3 (by norm_num) (by norm_num)) h5 (by norm_num)
    (by norm_num)) h7 (by norm_num) (by norm_num)) h11 (by norm_num) (by norm_num)) h13
    (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num),
    lt_of_lt_of_le (by norm_num) h.1⟩

/-- Bounds for the contribution `((∏_{p ≤ 13} (1 - p⁻²)) / (6/π²))^{π²/6}` of Euler's product. -/
private lemma exp_euler_bounds :
    let z := π ^ 2 / 6 * (∑ p ∈ smallPrimes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) - log (6 / π ^ 2))
    1.02759 ≤ exp z ∧ exp z ≤ 1.02763 := by
  intro z
  have h0 := pi_gt_d6
  have h1 := pi_lt_d6
  have ha0 : 1.644933 ≤ π ^ 2 / 6 := by nlinarith
  have ha1 : π ^ 2 / 6 ≤ 1.644935 := by nlinarith [pi_pos]
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - 1 / (2 : ℝ) ^ 2) * (1 - 1 / 3 ^ 2) * (1 - 1 / 5 ^ 2) *
      (1 - 1 / 7 ^ 2) * (1 - 1 / 11 ^ 2) * (1 - 1 / 13 ^ 2) * (π ^ 2 / 6) - 1 := ⟨_, rfl⟩
  have hz : z = π ^ 2 / 6 * log (1 - -d) := by
    have hs : ∑ p ∈ smallPrimes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) =
        log (∏ p ∈ smallPrimes, (1 - 1 / ((p : ℕ) : ℝ) ^ 2)) :=
      (log_prod fun p _ ↦ (one_sub_inv_sq_pos p).ne').symm
    have h6 : (0 : ℝ) < 6 / π ^ 2 := by positivity
    have hP := Finset.prod_pos (s := smallPrimes) fun p _ ↦ one_sub_inv_sq_pos p
    simp only [z]
    rw [hs, ← log_div hP.ne' h6.ne', prod_smallPrimes fun n ↦ 1 - 1 / (n : ℝ) ^ 2, hd,
      sub_neg_eq_add, add_sub_cancel]
    congr 2
    push_cast
    field_simp
  have hd0 : 0.016697 ≤ d := by rw [hd]; norm_num; linarith
  have hd1 : d ≤ 0.016699 := by rw [hd]; norm_num; linarith
  have hL := abs_log_sub_add_sum_range_le (x := -d) (by rw [abs_neg, abs_of_nonneg] <;> linarith) 2
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ d)] at hL
  norm_num [Finset.sum_range_succ, -sub_neg_eq_add] at hL
  have herr : d ^ (2 + 1) / (1 - d) ≤ 0.000005 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ (by linarith) hd1 (2 + 1)
    norm_num at this ⊢
    linarith
  have hL' := abs_le.1 (hL.trans herr)
  have hsq0 : (0.016697 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd0 2
  have hsq1 : d ^ 2 ≤ 0.016699 ^ 2 := pow_le_pow_left₀ (by linarith) hd1 2
  have hl0 : 0.016552 ≤ log (1 - -d) := by linarith [hL'.1]
  have hl1 : log (1 - -d) ≤ 0.016565 := by linarith [hL'.2]
  have hz0 : 0.027226 ≤ z := by
    rw [hz]
    exact le_trans (by norm_num) (mul_le_mul ha0 hl0 (by norm_num) (by positivity))
  have hz1 : z ≤ 0.02725 := by
    rw [hz]
    exact (mul_le_mul ha1 hl1 (by linarith) (by norm_num)).trans (by norm_num)
  have hz00 : 0 ≤ z := le_trans (by norm_num) hz0
  constructor
  · refine le_trans ?_ (quadratic_le_exp_of_nonneg hz00)
    nlinarith
  · refine (exp_bound' hz00 (by linarith) (n := 3) (by norm_num)).trans ?_
    have h2 := pow_le_pow_left₀ hz00 hz1 2
    have h3 := pow_le_pow_left₀ hz00 hz1 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2 h3 ⊢
    linarith

/-- **The value of `κ` in Lemma 1**: `κ = 2.209…`. -/
theorem kappa_bounds : 2.209 < kappa ∧ kappa < 2.210 := by
  set d : Nat.Primes → ℝ := fun p ↦
    log (sinc (π / (p : ℕ))) - π ^ 2 / 6 * log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) with hd
  have hds : Summable d := summable_log_sinc.sub (summable_log_one_sub_inv_sq.mul_left _)
  obtain ⟨R, hR⟩ : ∃ R, R = ∑' p : {p // p ∉ smallPrimes}, d p := ⟨_, rfl⟩
  have hdb : ∀ p : {p // p ∉ smallPrimes},
      0 ≤ d p ∧ d p ≤ 33 / 100 * (1 / (((p : Nat.Primes) : ℕ) : ℝ) ^ 4) := by
    intro p
    have h17 : (17 : ℝ) ≤ ((p : Nat.Primes) : ℕ) := by
      exact_mod_cast le_of_notMem_smallPrimes p.property
    have h := log_sinc_sub_bounds (t := 1 / (((p : Nat.Primes) : ℕ) : ℝ))
      (by apply one_div_pos.2; linarith) (one_div_le_one_div_of_le (by norm_num) h17)
    rwa [mul_one_div, div_pow, div_pow, one_pow, one_pow] at h
  have hR0 : 0 ≤ R := hR ▸ tsum_nonneg fun p ↦ (hdb p).1
  have hR1 : R ≤ 0.00003 := by
    have hs4 := ((summable_prime_inv_pow (k := 4) (by norm_num)).subtype
      fun p ↦ p ∉ smallPrimes).mul_left (33 / 100)
    refine hR ▸ (Summable.tsum_le_tsum (fun p ↦ (hdb p).2) (hds.subtype _) hs4).trans ?_
    refine tsum_mul_left.trans_le ?_
    exact (mul_le_mul_of_nonneg_left tsum_compl_inv_pow_four_le (by norm_num)).trans
      (by norm_num)
  obtain ⟨hQ, hQu, hQl⟩ := prod_smallPrimes_sinc_bounds
  obtain ⟨he0, he1⟩ := exp_euler_bounds
  set Q := ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) with hQdef
  set z := π ^ 2 / 6 * (∑ p ∈ smallPrimes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) - log (6 / π ^ 2))
    with hz
  have hQ0 : 0 < Q := lt_trans (by norm_num) hQ
  have hlogQ : ∑ p ∈ smallPrimes, log (sinc (π / (p : ℕ))) = log Q :=
    (log_prod fun p _ ↦ (sinc_pi_div_prime_pos p).ne').symm
  have htot : ∑' p : Nat.Primes, log (sinc (π / (p : ℕ))) = log Q - z + R := by
    have h1 := hds.sum_add_tsum_subtype_compl smallPrimes
    have h2 : ∑' p, d p = (∑' p : Nat.Primes, log (sinc (π / (p : ℕ)))) -
        π ^ 2 / 6 * log (6 / π ^ 2) := by
      rw [← tsum_log_one_sub_inv_sq, ← tsum_mul_left]
      exact summable_log_sinc.tsum_sub (summable_log_one_sub_inv_sq.mul_left _)
    rw [← hR, h2] at h1
    simp only [hd, Finset.sum_sub_distrib, ← Finset.mul_sum, hlogQ] at h1
    rw [hz]
    linear_combination -h1
  have hk : kappa = exp z * exp (-R) / Q := by
    rw [kappa, hasProd_sinc.tprod_eq, htot, ← exp_neg,
      show -(log Q - z + R) = z + -R - log Q by ring, exp_sub, exp_add, exp_log hQ0]
  have hE0 : 1 - 0.00003 ≤ exp (-R) := le_trans (by linarith) (add_one_le_exp (-R))
  have hE1 : exp (-R) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [hk, lt_div_iff₀ hQ0, div_lt_iff₀ hQ0]
  constructor
  · have : 1.02759 * (1 - 0.00003) ≤ exp z * exp (-R) :=
      mul_le_mul he0 hE0 (by norm_num) (exp_pos _).le
    rw [gt_iff_lt, lt_div_iff₀ (by norm_num)] at hQu
    linarith
  · have : exp z * exp (-R) ≤ 1.02763 :=
      (mul_le_of_le_one_right (exp_pos _).le hE1).trans he1
    rw [div_lt_iff₀ (by norm_num)] at hQl
    linarith

end SidonConstant
