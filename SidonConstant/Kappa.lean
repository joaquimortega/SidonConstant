/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The constant `κ`

The product `∏_p sinc(π / p)` over the prime numbers converges to a positive number, and `κ = (∏_p
sinc(π / p))⁻¹ = 2.209…` (Lemma 1 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant
for homogeneous polynomials*, arXiv:0903.1455).

For the numerical value, `sinc(π / p)` is compared with `(1 - p⁻²)^{π²/6}`, in logarithmic form:
the product of the latter over all primes is `(6/π²)^{π²/6}`, by Euler's product for `ζ(2)`, and
the logarithms of the quotients lie between `0` and `0.33 p⁻⁴` for `p ≥ 17`. So the primes up to
`13` are enough; their factors are estimated by interval arithmetic (`dyadic_interval`).
-/

open Real

@[expose] public noncomputable section

namespace SidonConstant

/-! ### Taylor bounds -/

/-- Upper Taylor bound of degree `4` for `sinc` on `(0, 1]`. -/
private lemma sinc_le_taylor {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  have h := (abs_le.1 (TauCeti.sin_bound_seven (abs_le.2 ⟨by linarith, hx1⟩))).2
  rw [abs_of_pos hx] at h
  have h9 : x ^ 9 ≤ x ^ 7 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  rw [sinc_of_ne_zero hx.ne', div_le_iff₀ hx]
  linarith [pow_nonneg hx.le 7]

/-- Lower Taylor bound of degree `6` for `sinc` on `(0, 1]`, with a slightly weakened last
coefficient that absorbs the error term of degree `8`. -/
private lemma taylor_le_sinc {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 4900 ≤ sinc x := by
  have h := (abs_le.1 (TauCeti.sin_bound_seven (abs_le.2 ⟨by linarith, hx1⟩))).1
  rw [abs_of_pos hx] at h
  have h9 : x ^ 9 ≤ x ^ 7 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
  linarith [pow_nonneg hx.le 7]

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
  have hx1 : π * t ≤ 1 := by nlinarith [pi_lt_d2]
  have hlo := taylor_le_sinc hx hx1
  have hhi := sinc_le_taylor hx hx1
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
  obtain ⟨w, hw⟩ : ∃ w, w = v + 54 / 1225 * (a * u) ^ 3 := ⟨_, rfl⟩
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
    exact (Real.abs_sinc_sub_one_le _).trans_eq (by ring)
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

/-- `sinc(π / n)`, written with a cosine for the interval arithmetic. -/
private lemma sinc_pi_div_eq_cos {n : ℕ} (hn : n ≠ 0) :
    sinc (π / n) = cos (π / 2 - π / n) / (π / n) := by
  rw [sinc_of_ne_zero (div_ne_zero pi_ne_zero (Nat.cast_ne_zero.2 hn)), cos_pi_div_two_sub]

/-- Bounds for the product of the six first factors. -/
private lemma prod_smallPrimes_sinc_bounds :
    ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) < 1.02759 * (1 - 0.00003) / 2.209 ∧
      1.02763 / 2.210 < ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) := by
  rw [prod_smallPrimes fun n ↦ sinc (π / n), sinc_pi_div_eq_cos two_ne_zero,
    sinc_pi_div_eq_cos three_ne_zero, sinc_pi_div_eq_cos (n := 5) (by norm_num),
    sinc_pi_div_eq_cos (n := 7) (by norm_num), sinc_pi_div_eq_cos (n := 11) (by norm_num),
    sinc_pi_div_eq_cos (n := 13) (by norm_num)]
  simp only [Nat.cast_ofNat]
  constructor <;> dyadic_interval [prec := 30]

/-- Bounds for the contribution `((∏_{p ≤ 13} (1 - p⁻²)) / (6/π²))^{π²/6}` of Euler's product. -/
private lemma exp_euler_bounds :
    let z := π ^ 2 / 6 * (∑ p ∈ smallPrimes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) - log (6 / π ^ 2))
    1.02759 ≤ exp z ∧ exp z ≤ 1.02763 := by
  intro z
  have h6 : (6 : ℝ) / π ^ 2 ≠ 0 := by positivity
  have hP := Finset.prod_pos (s := smallPrimes) fun p _ ↦ one_sub_inv_sq_pos p
  simp only [z]
  rw [← log_prod fun p _ ↦ (one_sub_inv_sq_pos p).ne', ← log_div hP.ne' h6,
    prod_smallPrimes fun n ↦ 1 - 1 / (n : ℝ) ^ 2]
  simp only [Nat.cast_ofNat]
  constructor <;> dyadic_interval [prec := 30]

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
  obtain ⟨hQu, hQl⟩ := prod_smallPrimes_sinc_bounds
  obtain ⟨he0, he1⟩ := exp_euler_bounds
  set Q := ∏ p ∈ smallPrimes, sinc (π / (p : ℕ)) with hQdef
  set z := π ^ 2 / 6 * (∑ p ∈ smallPrimes, log (1 - 1 / ((p : ℕ) : ℝ) ^ 2) - log (6 / π ^ 2))
    with hz
  have hQ0 : 0 < Q := Finset.prod_pos fun p _ ↦ sinc_pi_div_prime_pos p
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
    rw [lt_div_iff₀ (by norm_num)] at hQu
    linarith
  · have : exp z * exp (-R) ≤ 1.02763 :=
      (mul_le_of_le_one_right (exp_pos _).le hE1).trans he1
    rw [div_lt_iff₀ (by norm_num)] at hQl
    linarith

end SidonConstant
