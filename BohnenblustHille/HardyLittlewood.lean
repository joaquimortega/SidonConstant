/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# The inequality of Hardy and Littlewood with the best constant

`∑ |a_k|² / (k + 1) ≤ ‖p‖²_{L¹(𝕋)}` for a polynomial `p` (Carleman; Mateljević, Vukotić):
`sum_sq_norm_coeff_div_le_circleAverage_sq`. It is the one-variable input of the proof of Bayart's
inequality indicated after Lemma 2 in A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and
K. Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann.
of Math. (2) **174** (2011), 485–497.

The polynomial is factored, one root at a time, as `p = g h` on the unit disc, with `g`, `h`
holomorphic, `|g|², |h|² ≤ |F|` for a polynomial `F` with `|F| = |p|` on the circle. On a circle of
radius `r < 1` the functions `g`, `h` are approximated by polynomials, for which the inequality
follows from Parseval's identity and the Cauchy–Schwarz inequality. Then `r → 1`.
-/

open Polynomial Metric

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `p = g h` in the disc with `|g|², |h|² ≤ |F|`, `|F| = |p|` on the circle. -/
private def HasFactor (p : ℂ[X]) : Prop := ∃ (F : ℂ[X]) (g h : ℂ → ℂ),
  DifferentiableOn ℂ g (ball 0 1) ∧ DifferentiableOn ℂ h (ball 0 1) ∧
  (∀ z ∈ ball (0 : ℂ) 1, p.eval z = g z * h z ∧ ‖g z‖ ^ 2 ≤ ‖F.eval z‖ ∧
    ‖h z‖ ^ 2 ≤ ‖F.eval z‖) ∧
  ∀ z : ℂ, ‖z‖ = 1 → ‖F.eval z‖ = ‖p.eval z‖

/-- Factorizations multiply. -/
private theorem HasFactor.mul {p q : ℂ[X]} (hp : HasFactor p) (hq : HasFactor q) :
    HasFactor (p * q) := by
  obtain ⟨F, g, h, hg, hh, h1, h2⟩ := hp
  obtain ⟨F', g', h', hg', hh', h1', h2'⟩ := hq
  refine ⟨F * F', fun z ↦ g z * g' z, fun z ↦ h z * h' z, hg.mul hg', hh.mul hh', fun z hz ↦ ?_,
    fun z hz ↦ by rw [eval_mul, eval_mul, norm_mul, norm_mul, h2 z hz, h2' z hz]⟩
  obtain ⟨a, b, c⟩ := h1 z hz
  obtain ⟨a', b', c'⟩ := h1' z hz
  refine ⟨by rw [eval_mul, a, a']; ring, ?_, ?_⟩ <;>
  · rw [eval_mul, norm_mul, norm_mul, mul_pow]
    gcongr

/-- Constants have a factorization. -/
private theorem hasFactor_C (c : ℂ) : HasFactor (C c) :=
  ⟨C c, fun _ ↦ c ^ (2⁻¹ : ℂ), fun _ ↦ c ^ (2⁻¹ : ℂ), by fun_prop, by fun_prop, fun z _ ↦
    ⟨by rw [eval_C, ← sq, Complex.cpow_ofNat_inv_pow],
      by rw [← norm_pow, Complex.cpow_ofNat_inv_pow, eval_C],
      by rw [← norm_pow, Complex.cpow_ofNat_inv_pow, eval_C]⟩, fun _ _ ↦ rfl⟩

/-- `Re (1 - d z) > 0` for `‖d‖ ≤ 1` and `z` in the unit disc. -/
private theorem re_one_sub_mul_pos {d z : ℂ} (hd : ‖d‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 - d * z).re := by
  have h1 : ‖d * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans_lt (mem_ball_zero_iff.1 hz)
  have := (Complex.abs_re_le_norm (d * z)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith [le_abs_self (d * z).re]

/-- The principal square root of `1 - d z` is holomorphic in the unit disc. -/
private theorem differentiableOn_root {d : ℂ} (hd : ‖d‖ ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ (1 - d * z) ^ (2⁻¹ : ℂ)) (ball 0 1) := fun z hz ↦
  (DifferentiableAt.cpow_const (f := fun z ↦ 1 - d * z) (by fun_prop)
    (Or.inl (re_one_sub_mul_pos hd hz))).differentiableWithinAt

/-- Linear polynomials have a factorization. -/
private theorem hasFactor_X_sub_C (a : ℂ) : HasFactor (X - C a) := by
  rcases lt_or_ge ‖a‖ 1 with ha | ha
  · set d := (starRingEnd ℂ) a with hd
    have hd1 : ‖d‖ ≤ 1 := by rw [hd, RCLike.norm_conj]; exact ha.le
    -- `|z - a| ≤ |1 - ā z|` in the disc, with equality on the circle
    have hid (z : ℂ) : ‖1 - d * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hd, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      ring
    have hne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - d * z ≠ 0 := fun h ↦ by
      have := re_one_sub_mul_pos hd1 hz
      rw [h] at this; simp at this
    refine ⟨1 - C d * X, fun z ↦ (z - a) / (1 - d * z) * (1 - d * z) ^ (2⁻¹ : ℂ),
      fun z ↦ (1 - d * z) ^ (2⁻¹ : ℂ), ?_, differentiableOn_root hd1, fun z hz ↦ ?_,
      fun z hz ↦ ?_⟩
    · exact (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz ↦ hne hz).mul
        (differentiableOn_root hd1)
    · have hle : ‖(z - a) / (1 - d * z)‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.2 (hne hz))]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have h1 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha.le
        have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
        nlinarith [hid z, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
      have he : (1 - C d * X : ℂ[X]).eval z = 1 - d * z := by simp
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_assoc, ← sq, Complex.cpow_ofNat_inv_pow, div_mul_cancel₀ _ (hne hz)]; simp
      · rw [he, norm_mul, mul_pow, ← norm_pow (_ ^ (2⁻¹ : ℂ)), Complex.cpow_ofNat_inv_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
      · rw [he, ← norm_pow, Complex.cpow_ofNat_inv_pow]
    · have := hid z
      rw [hz] at this
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  · have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
    have hd1 : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha
    have h1 (z : ℂ) : ((-a) ^ (2⁻¹ : ℂ) * (1 - a⁻¹ * z) ^ (2⁻¹ : ℂ)) ^ 2 = z - a := by
      rw [mul_pow, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]; field_simp; ring
    have h2 : DifferentiableOn ℂ (fun z ↦ (-a) ^ (2⁻¹ : ℂ) * (1 - a⁻¹ * z) ^ (2⁻¹ : ℂ))
        (ball 0 1) := (differentiableOn_const _).mul (differentiableOn_root hd1)
    refine ⟨X - C a, _, _, h2, h2, fun z _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ ↦ rfl⟩
    · rw [← sq, h1]; simp
    · rw [← norm_pow, h1]; simp
    · rw [← norm_pow, h1]; simp

/-- Every polynomial has a factorization. -/
private theorem hasFactor (p : ℂ[X]) : HasFactor p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  refine (hasFactor_C _).mul ?_
  induction p.roots using Multiset.induction_on with
  | empty => simpa using hasFactor_C 1
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact (hasFactor_X_sub_C a).mul ih

/-- The inequality for a product of two polynomials, with the quadratic means. -/
private theorem sum_coeff_mul_le (G H : ℂ[X]) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖(G * H).coeff k‖ ^ 2 / (k + 1) ≤
      Real.circleAverage (fun z ↦ ‖G.eval z‖ ^ 2) 0 1 *
        Real.circleAverage (fun z ↦ ‖H.eval z‖ ^ 2) 0 1 := by
  have hpars (G : ℂ[X]) : ∑ i ∈ Finset.range N, ‖G.coeff i‖ ^ 2 ≤
      Real.circleAverage (fun z ↦ ‖G.eval z‖ ^ 2) 0 1 := by
    rw [← G.sum_sq_norm_coeff_eq_circleAverage]
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_support_iff.2 fun h ↦ ?_)
      fun _ _ _ ↦ sq_nonneg _
    simp [h] at hi
  have hk (k : ℕ) : ‖(G * H).coeff k‖ ^ 2 / (k + 1) ≤
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ‖G.coeff x.1‖ ^ 2 * ‖H.coeff x.2‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity), coeff_mul]
    calc _ ≤ (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ‖G.coeff x.1‖ * ‖H.coeff x.2‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (by simp)
      _ ≤ (Finset.HasAntidiagonal.antidiagonal k).card *
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (‖G.coeff x.1‖ * ‖H.coeff x.2‖) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by
          rw [Finset.Nat.card_antidiagonal, mul_comm]; push_cast; simp_rw [mul_pow]
  calc _ ≤ ∑ k ∈ Finset.range N,
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ‖G.coeff x.1‖ ^ 2 * ‖H.coeff x.2‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hk k
    _ = ∑ x ∈ (Finset.range N).sigma fun k ↦ Finset.HasAntidiagonal.antidiagonal k,
          ‖G.coeff x.2.1‖ ^ 2 * ‖H.coeff x.2.2‖ ^ 2 := by rw [Finset.sum_sigma]
    _ = ∑ y ∈ ((Finset.range N).sigma fun k ↦
          Finset.HasAntidiagonal.antidiagonal k).image Sigma.snd,
          ‖G.coeff y.1‖ ^ 2 * ‖H.coeff y.2‖ ^ 2 := by
        rw [Finset.sum_image]
        rintro ⟨k, x⟩ hx ⟨k', x'⟩ hx' (h : x = x')
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
          Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
        subst h
        obtain rfl : k = k' := hx.2.symm.trans hx'.2
        rfl
    _ ≤ ∑ y ∈ Finset.range N ×ˢ Finset.range N, ‖G.coeff y.1‖ ^ 2 * ‖H.coeff y.2‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨⟨k, x⟩, hx, rfl⟩ := Finset.mem_image.1 hy
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_product] at hx ⊢
        omega
    _ = (∑ i ∈ Finset.range N, ‖G.coeff i‖ ^ 2) * ∑ j ∈ Finset.range N, ‖H.coeff j‖ ^ 2 := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := mul_le_mul (hpars G) (hpars H) (by positivity)
        ((by positivity : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, ‖G.coeff i‖ ^ 2).trans (hpars G))

/-- A function holomorphic in the unit disc is, on each smaller closed disc, a uniform limit of
polynomials. -/
private theorem exists_poly_approx {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (h0 : 0 < r) (h1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 → ‖G.eval z - f (r * z)‖ < δ := by
  obtain ⟨s, hrs, hs⟩ := exists_between h1
  obtain ⟨t, hst, ht⟩ := exists_between hs
  lift t to NNReal using by linarith
  lift s to NNReal using by linarith
  have hp := (hf.mono (closedBall_subset_ball ht)).hasFPowerSeriesOnBall
    (show 0 < t from by exact_mod_cast (h0.trans (hrs.trans hst)))
  have hu := hp.tendstoUniformlyOn (r' := s) (by exact_mod_cast hst)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu δ hδ).exists
  refine ⟨∑ k ∈ Finset.range n, C ((cauchyPowerSeries f 0 t).coeff k * (r : ℂ) ^ k) * X ^ k,
    fun z hz ↦ ?_⟩
  have h2 := hn (r * z) (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_right h0.le hz).trans_lt hrs)
  rw [dist_comm, dist_eq_norm, zero_add] at h2
  convert h2 using 3
  rw [FormalMultilinearSeries.partialSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
  ring

/-- Continuous functions are integrable on circles. -/
private theorem circleIntegrable_of_continuous {f : ℂ → ℝ} (hf : Continuous f) (r : ℝ) :
    CircleIntegrable f 0 r := hf.continuousOn.circleIntegrable'

/-- A coefficient is at most the maximum of the polynomial on the unit circle. -/
private theorem norm_coeff_le_of_circle (q : ℂ[X]) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ z : ℂ, ‖z‖ = 1 →
    ‖q.eval z‖ ≤ δ) (k : ℕ) : ‖q.coeff k‖ ≤ δ := by
  by_cases hk : k ∈ q.support
  · refine le_of_sq_le_sq ?_ h0
    refine (Finset.single_le_sum (f := fun i ↦ ‖q.coeff i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk).trans ?_
    rw [q.sum_sq_norm_coeff_eq_circleAverage]
    refine Real.circleAverage_mono_on_of_le_circle
      (circleIntegrable_of_continuous (by fun_prop) _) fun z hz ↦ ?_
    have := h z (by simpa using hz)
    gcongr
  · rw [notMem_support_iff.1 hk, norm_zero]; exact h0

/-- The quadratic mean of a polynomial `Q` which approximates `f(r ·)`, where
`|f(r ·)|² ≤ |F(r ·)|` and `|f(r ·)| ≤ K`. -/
private theorem circleAverage_sq_le {f : ℂ → ℂ} {F Q : ℂ[X]} {r δ K : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hQ : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Q.eval z - f (r * z)‖ < δ)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (r * z)‖ ≤ K)
    (hF : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (r * z)‖ ^ 2 ≤ ‖F.eval (r * z)‖) :
    Real.circleAverage (fun z ↦ ‖Q.eval z‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖F.eval (r * z)‖) 0 1 + δ * (2 * K + 1) := by
  have hc : Continuous fun z : ℂ ↦ ‖F.eval (r * z)‖ := by fun_prop
  calc _ ≤ Real.circleAverage (fun z ↦ ‖F.eval (r * z)‖ + δ * (2 * K + 1)) 0 1 := by
        refine Real.circleAverage_mono (circleIntegrable_of_continuous (by fun_prop) _)
          (circleIntegrable_of_continuous (by fun_prop) _) fun z hz ↦ ?_
        have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_sphere_zero_iff_norm.1 hz).le
        have e1 : ‖Q.eval z‖ ≤ ‖f (r * z)‖ + δ := by
          linarith [norm_le_norm_add_norm_sub' (Q.eval z) (f (r * z)), hQ z hz1]
        have e2 : ‖Q.eval z‖ ^ 2 ≤ (‖f (r * z)‖ + δ) ^ 2 := by gcongr
        nlinarith [hb z hz1, hF z hz1, norm_nonneg (f (r * z)),
          mul_le_mul_of_nonneg_left (hb z hz1) hδ, mul_le_mul_of_nonneg_left hδ1 hδ]
    _ = _ := by
        rw [Real.circleAverage_fun_add (circleIntegrable_of_continuous hc _)
          (circleIntegrable_of_continuous continuous_const _), Real.circleAverage_const]

/-- If `G`, `H` approximate `g(r ·)`, `h(r ·)` and `p = g h`, then the coefficients of `G H` are
close to `p_k r^k`. -/
private theorem norm_coeff_mul_sub_le {p G H : ℂ[X]} {g h : ℂ → ℂ} {r δ K : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval (r * z) = g (r * z) * h (r * z))
    (hgh : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g (r * z)‖ ≤ K ∧ ‖h (r * z)‖ ≤ K)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖G.eval z - g (r * z)‖ < δ)
    (hH : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖H.eval z - h (r * z)‖ < δ) (k : ℕ) :
    ‖(G * H).coeff k - p.coeff k * (r : ℂ) ^ k‖ ≤ δ * (2 * K + 1) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hgh 0 (by simp)).1
  rw [← comp_C_mul_X_coeff, ← coeff_sub]
  refine norm_coeff_le_of_circle _ (by positivity) (fun z hz ↦ ?_) k
  have e1 := (hG z hz.le).le
  have e2 := (hH z hz.le).le
  have e3 := hgh z hz.le
  have e4 : ‖H.eval z‖ ≤ K + 1 := by
    linarith [norm_le_norm_add_norm_sub' (H.eval z) (h (r * z))]
  have e5 : (G * H - p.comp (C (r : ℂ) * X)).eval z =
      (G.eval z - g (r * z)) * H.eval z + g (r * z) * (H.eval z - h (r * z)) := by
    rw [eval_sub, eval_mul, eval_comp, eval_mul, eval_C, eval_X, hp z hz.le]
    ring
  rw [e5]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have f1 := mul_le_mul e1 e4 (norm_nonneg _) hδ
  have f2 := mul_le_mul e3.1 e2 (norm_nonneg _) hK
  linarith

/-- The inequality for the coefficients `p_k r^k`, `r < 1`. -/
private theorem sum_le_of_lt_one {p F : ℂ[X]} {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, p.eval z = g z * h z ∧ ‖g z‖ ^ 2 ≤ ‖F.eval z‖ ∧
      ‖h z‖ ^ 2 ≤ ‖F.eval z‖) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖p.coeff k * (r : ℂ) ^ k‖ ^ 2 / (k + 1) ≤
      Real.circleAverage (fun z ↦ ‖F.eval z‖) 0 r ^ 2 := by
  set A := Real.circleAverage (fun z ↦ ‖F.eval z‖) 0 r with hA
  have hA' : A = Real.circleAverage (fun z ↦ ‖F.eval (r * z)‖) 0 1 := by
    rw [hA, Real.circleAverage_eq_circleAverage_zero_one]; simp
  have hrz {z : ℂ} (hz : ‖z‖ ≤ 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_right h0.le hz).trans_lt h1
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    F.continuous.continuousOn
  have hK0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0 (by simp))
  set K := K₀ + 1
  have hgh {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖g (r * z)‖ ≤ K ∧ ‖h (r * z)‖ ≤ K := by
    obtain ⟨-, h2, h3⟩ := hf _ (hrz hz)
    have h4 := hK₀ _ (ball_subset_closedBall (hrz hz))
    constructor <;> nlinarith [norm_nonneg (g (r * z)), norm_nonneg (h (r * z))]
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ (n) : 0 < δ n := by positivity
  have hδ1 (n) : δ n ≤ 1 := by
    simp only [δ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hG using fun n ↦ exists_poly_approx hg h0 h1 (hδ n)
  choose H hH using fun n ↦ exists_poly_approx hh h0 h1 (hδ n)
  have hsq {f : ℂ → ℂ} {Q : ℂ[X]} {n : ℕ} (hQ : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Q.eval z - f (r * z)‖ < δ n)
      (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (r * z)‖ ≤ K)
      (hF : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (r * z)‖ ^ 2 ≤ ‖F.eval (r * z)‖) :
      Real.circleAverage (fun z ↦ ‖Q.eval z‖ ^ 2) 0 1 ≤ A + δ n * (2 * K + 1) :=
    hA' ▸ circleAverage_sq_le (hδ n).le (hδ1 n) hQ hb hF
  have hA0 : 0 ≤ A := Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ norm_nonneg _
  have hfin (n) : ∑ k ∈ Finset.range N, ‖(G n * H n).coeff k‖ ^ 2 / ((k : ℝ) + 1) ≤
      (A + δ n * (2 * K + 1)) ^ 2 := by
    refine (sum_coeff_mul_le (G n) (H n) N).trans ?_
    rw [sq]
    have := hδ n
    exact mul_le_mul (hsq (hG n) (fun z hz ↦ (hgh hz).1) fun z hz ↦ (hf _ (hrz hz)).2.1)
      (hsq (hH n) (fun z hz ↦ (hgh hz).2) fun z hz ↦ (hf _ (hrz hz)).2.2)
      (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hcoeff (k) : Filter.Tendsto (fun n ↦ (G n * H n).coeff k) Filter.atTop
      (nhds (p.coeff k * (r : ℂ) ^ k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_coeff_mul_sub_le (hδ n).le (hδ1 n) (fun z hz ↦ (hf _ (hrz hz)).1)
        (fun _ hz ↦ hgh hz) (hG n) (hH n) k)
      (show Filter.Tendsto (fun n ↦ δ n * (2 * K + 1)) Filter.atTop (nhds 0) by
        simpa using hδ0.mul_const (2 * K + 1))
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun k _ ↦
    ((hcoeff k).norm.pow 2).div_const _) (?_ : Filter.Tendsto _ _ (nhds (A ^ 2))) hfin
  simpa using ((hδ0.mul_const (2 * K + 1)).const_add A).pow 2

/-- The inequality of Hardy and Littlewood with the best constant, for the first `N`
coefficients of a polynomial. -/
theorem sum_sq_norm_coeff_div_le_circleAverage_sq (p : ℂ[X]) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 / (k + 1) ≤
      Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 ^ 2 := by
  obtain ⟨F, g, h, hg, hh, h1, h2⟩ := hasFactor p
  have hA : Real.circleAverage (fun z ↦ ‖p.eval z‖) 0 1 =
      Real.circleAverage (fun z ↦ ‖F.eval z‖) 0 1 :=
    Real.circleAverage_congr_sphere fun z hz ↦ (h2 z (by simpa using hz)).symm
  rw [hA]
  have hc1 : Filter.Tendsto
      (fun r : ℝ ↦ ∑ k ∈ Finset.range N, ‖p.coeff k * (r : ℂ) ^ k‖ ^ 2 / ((k : ℝ) + 1))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 / ((k : ℝ) + 1))) := by
    have hc : Continuous fun r : ℝ ↦
        ∑ k ∈ Finset.range N, ‖p.coeff k * (r : ℂ) ^ k‖ ^ 2 / ((k : ℝ) + 1) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hc2 : Filter.Tendsto (fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖F.eval z‖) 0 r ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.circleAverage (fun z ↦ ‖F.eval z‖) 0 1 ^ 2)) :=
    (((Real.Continuous.circleAverage F.continuous.norm).pow 2).tendsto 1).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hc1 hc2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr hr0
  exact sum_le_of_lt_one hg hh h1 hr0 hr _

end BohnenblustHille
