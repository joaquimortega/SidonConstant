/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.SidonEstimate
import TauCeti.Analysis.Real.Sqrt

/-!
# The Bohr radius of the polydisc

**Theorem 2** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `K_n ≥ γ (log n / n)^{1/2}` (`theorem2`), and the
estimate `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for `b(n) = K_n / (log n / n)^{1/2}`
(`exists_tendsto_zero_le_bohrRadius_div`). For small `m` the terms of
`∑_{m ≥ 1} r^m S(m, n)` are estimated by Theorem 1, and for large `m` by the trivial estimate (3);
the criterion `le_bohrRadius_of_tsum_le` then gives the lower estimate of `K_n`. For the asymptotic
estimate the terms with `m ≤ θ log n`, `θ = 1/(2(1 + log κ))`, use the explicit form of Theorem 1,
and dominated convergence shows that the sum tends to `0`.
-/

open MvPolynomial Filter Topology
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- A series of nonnegative terms converges, with sum at most `1/2`, if its first `k` terms have sum
`≤ A`, the term of index `i + k` is at most `b q^i` with `q < 1`, and `A + b/(1-q) ≤ 1/2`. -/
theorem summable_and_tsum_le {f : ℕ → ℝ} {k : ℕ} {A b q : ℝ} (hf : ∀ i, 0 ≤ f i) (hq : 0 ≤ q)
    (hq1 : q < 1) (hhead : ∑ i ∈ Finset.range k, f i ≤ A) (htail : ∀ i, f (i + k) ≤ b * q ^ i)
    (h : A + b / (1 - q) ≤ 1 / 2) : Summable f ∧ ∑' i, f i ≤ 1 / 2 := by
  have hg : HasSum (fun i ↦ b * q ^ i) (b / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq hq1).mul_left b
  have hs : Summable fun i ↦ f (i + k) :=
    .of_nonneg_of_le (fun i ↦ hf _) htail hg.summable
  have hsf : Summable f := (summable_nat_add_iff k).1 hs
  refine ⟨hsf, ?_⟩
  have h1 := (hs.tsum_le_tsum htail hg.summable).trans hg.tsum_eq.le
  have h2 := hsf.sum_add_tsum_nat_add k
  linarith

/-- `(log n)^m / n → 0` as `n → ∞`. -/
private lemma tendsto_log_pow_div_natCast (m : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.log n ^ m / n) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- `((log n)/n)^{m/2} (n^{m-1})^{1/2} = ((log n)^m/n)^{1/2}` for `m ≥ 1`. -/
private lemma sqrt_log_div_pow_mul_sqrt_pow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    √(Real.log n / n) ^ m * √((n : ℝ) ^ (m - 1)) = √(Real.log n ^ m / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hL : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  rw [← Real.sqrt_pow hL m, ← Real.sqrt_mul (pow_nonneg hL m)]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, pow_succ (n : ℝ)]
  field_simp

/-- `(log n)^m / n ≤ m!`. -/
theorem log_pow_div_le_factorial (n m : ℕ) :
    Real.log n ^ m / n ≤ m ! := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (Real.log n) (Real.log_natCast_nonneg n) m
  rw [Real.exp_log hn', div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hn']
  linarith

/-- `(log n)² < n` for `n ≥ 1`: Theorem 1 can be used for all `1 < m ≤ log n`. -/
theorem sq_lt_of_le_log {m n : ℕ} (hn : 1 ≤ n) (hmn : (m : ℝ) ≤ Real.log n) : m ^ 2 < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 : Real.log n = 2 * Real.log √(n : ℝ) := by rw [Real.log_sqrt hn'.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (show 0 < √(n : ℝ) / 2 by positivity)
  rw [Real.log_div hs.ne' two_ne_zero] at h2
  have h3 := Real.log_two_lt_d9
  have h4 : (m : ℝ) < √(n : ℝ) := by linarith
  have h5 : (m : ℝ) ^ 2 < n := by
    have := Real.sq_sqrt hn'.le
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), h4]
  exact_mod_cast h5

/-- The estimate of the trivial bound that leads to (10):
`binom(n+m-1, m)^{1/2} ≤ (2e)^m max(1, n/m)^{m/2}`. -/
theorem sqrt_choose_le (m n : ℕ) :
    √((n + m - 1).choose m) ≤ (2 * Real.exp 1) ^ m * √(max 1 ((n : ℝ) / m)) ^ m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have : (0 : ℝ) < m := by exact_mod_cast hm
  set M := max 1 ((n : ℝ) / m)
  have hM : 1 ≤ M := le_max_left _ _
  have h1 : ((n + m - 1).choose m : ℝ) ≤ (2 * Real.exp 1 * M) ^ m := by
    refine (choose_le_exp_mul_div_pow n hm).trans (pow_le_pow_left₀ (by positivity) ?_ m)
    rw [show Real.exp 1 * ((n : ℝ) + m) / m = Real.exp 1 * ((n : ℝ) / m + 1) by field_simp,
      mul_comm 2, mul_assoc]
    gcongr
    linarith [le_max_right 1 ((n : ℝ) / m)]
  rw [← mul_pow, Real.sqrt_le_left (by positivity)]
  refine h1.trans ?_
  rw [← pow_mul, mul_comm m 2, pow_mul]
  have h2 : (2 * Real.exp 1 * √M) ^ 2 = (2 * Real.exp 1) ^ 2 * M := by
    rw [mul_pow _ √M, Real.sq_sqrt (by positivity)]
  rw [h2]
  have := Real.one_le_exp (zero_le_one (α := ℝ))
  gcongr
  nlinarith

/-- The terms of Theorem 2 with `m > log n`, by the trivial estimate (3):
`((log n)/n)^{m/2} S(m, n) ≤ (2e)^m`. -/
private lemma sqrt_pow_mul_sidonConst_le_of_log_lt {m n : ℕ} (hn : 1 ≤ n)
    (h : Real.log n < m) :
    √(Real.log n / n) ^ m * sidonConst m n ≤ (2 * Real.exp 1) ^ m := by
  have hm0 : (0 : ℝ) < m := (Real.log_natCast_nonneg n).trans_lt h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hLn : Real.log (n : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; linarith [Real.log_le_sub_one_of_pos hn0]
  have h2 := (sidonConst_le_sqrt_choose m n).trans (sqrt_choose_le m n)
  have h3 : √(Real.log n / n) * √(max 1 ((n : ℝ) / m)) ≤ 1 := by
    have := Real.log_natCast_nonneg n
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_one,
      mul_max_of_nonneg _ _ (by positivity), mul_one]
    refine max_le hLn ?_
    rw [div_mul_div_cancel₀ hn0.ne', div_le_one hm0]
    exact h.le
  calc √(Real.log n / n) ^ m * sidonConst m n
      ≤ √(Real.log n / n) ^ m * ((2 * Real.exp 1) ^ m * √(max 1 ((n : ℝ) / m)) ^ m) := by gcongr
    _ = (2 * Real.exp 1) ^ m * (√(Real.log n / n) * √(max 1 ((n : ℝ) / m))) ^ m := by
        rw [mul_pow √_]; ring
    _ ≤ (2 * Real.exp 1) ^ m * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) h3
    _ = _ := mul_one _

/-- The terms of Theorem 2 with `m ≤ log n`, by Theorem 1:
if `S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` then `((log n)/n)^{m/2} S(m, n) ≤ (2C)^m`. -/
private lemma sqrt_pow_mul_sidonConst_le_of_le {m n : ℕ} {C : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (h : sidonConst m n ≤ C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) :
    √(Real.log n / n) ^ m * sidonConst m n ≤ (2 * C) ^ m := by
  have h1 : √(Real.log n / n) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) ≤ 2 ^ m := by
    rw [Real.sqrt_div (x := (n : ℝ) ^ (m - 1)) (by positivity), mul_div_assoc',
      sqrt_log_div_pow_mul_sqrt_pow hm hn, ← Real.sqrt_div' _ (by positivity),
      Real.sqrt_le_left (by positivity),
      div_le_iff₀ (by positivity)]
    refine (log_pow_div_le_factorial n m).trans ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    gcongr
    nlinarith
  calc √(Real.log n / n) ^ m * sidonConst m n
      ≤ √(Real.log n / n) ^ m * (C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) := by gcongr
    _ = C ^ m * (√(Real.log n / n) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) := by ring
    _ ≤ C ^ m * 2 ^ m := by gcongr
    _ = _ := by rw [← mul_pow, mul_comm]

/-- **Theorem 2.** `K_n ≥ γ (log n / n)^{1/2}` for an absolute constant `γ > 0`. -/
theorem theorem2 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → γ * √(Real.log n / n) ≤ bohrRadius n := by
  obtain ⟨C, hC, h1⟩ := theorem1
  set C' := 2 * Real.exp 1 + 2 * C
  have hC0 : 0 < C' := by positivity
  set ε := 1 / (3 * C') with hε
  have hε0 : 0 < ε := by positivity
  have hεC : C' * ε = 1 / 3 := by rw [hε]; field_simp
  refine ⟨ε, hε0, fun n hn ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa using (isGreatest_bohrRadius le_rfl).1.1.le
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have key : ∀ m : ℕ, 1 ≤ m → (ε * √(Real.log n / n)) ^ m * sidonConst m n ≤ (1 / 3) ^ m := by
    intro m hm
    have h2 : √(Real.log n / n) ^ m * sidonConst m n ≤ C' ^ m := by
      rcases lt_or_ge (Real.log (n : ℝ)) m with h | h
      · refine (sqrt_pow_mul_sidonConst_le_of_log_lt hn h).trans ?_
        gcongr
        linarith
      · refine (sqrt_pow_mul_sidonConst_le_of_le hm hn hC.le
          (h1 m n (sq_lt_of_le_log hn h))).trans ?_
        gcongr
        linarith [Real.exp_pos 1]
    rw [← hεC, mul_pow C', mul_pow ε, mul_assoc, mul_comm (C' ^ m)]
    gcongr
  have hs := summable_and_tsum_le (f := fun m ↦ (ε * √(Real.log n / n)) ^ (m + 1) *
      sidonConst (m + 1) n) (k := 0) (A := 0) (b := 1 / 3) (q := 1 / 3)
    (fun m ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    (by simp) (fun m ↦ (key (m + 1) (by omega)).trans_eq (pow_succ' _ _)) (by norm_num)
  exact le_bohrRadius_of_tsum_le hn (by positivity) hs.1 hs.2

/-- `(x/m)^m ≤ e^{x-m}` for `x ≥ 0`, from `y ≤ e^{y-1}` with `y = x/m`. -/
theorem div_natCast_pow_le_exp_sub {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x / m) ^ m ≤ Real.exp (x - m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using Real.one_le_exp hx
  have h : x / m ≤ Real.exp (x / m - 1) := by
    linarith [Real.add_one_le_exp (x / m - 1)]
  refine (pow_le_pow_left₀ (by positivity) h m).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

/-- The terms with `m > θ log n`, by the trivial estimate (3): for `r = c (log n / n)^{1/2}` and
`c² e (1/θ + log n / n) ≤ q²` one has `r^m S(m, n) ≤ q^m`. -/
theorem pow_mul_sidonConst_le_of_log_lt {m n : ℕ} {c q θ : ℝ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hθ : 0 < θ) (hθm : θ * Real.log n < m)
    (hq2 : c ^ 2 * Real.exp 1 * (1 / θ + Real.log n / n) ≤ q ^ 2) :
    (c * √(Real.log n / n)) ^ m * sidonConst m n ≤ q ^ m := by
  refine (mul_le_mul_of_nonneg_left (sidonConst_le_sqrt_choose m n) (by positivity)).trans ?_
  have hL := Real.log_natCast_nonneg n
  have hm0 : (0 : ℝ) < m := (mul_nonneg hθ.le hL).trans_lt hθm
  have hm : 1 ≤ m := by exact_mod_cast hm0
  set L := Real.log n
  set r := c * √(L / n) with hr
  have hr2 : r ^ 2 = c ^ 2 * (L / n) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul,
    pow_mul]
  refine (mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow n hm) (by positivity)).trans ?_
  rw [← mul_pow]
  gcongr
  refine le_trans ?_ hq2
  have h1 : L / m ≤ 1 / θ := by
    rw [div_le_div_iff₀ hm0 hθ]
    linarith
  calc r ^ 2 * (Real.exp 1 * ((n : ℝ) + m) / m) = c ^ 2 * Real.exp 1 * (L / m + L / n) := by
        rw [hr2]
        field_simp
    _ ≤ _ := by gcongr

/-- The exponential inequality for the terms with `m ≤ θ log n`, where `θ = 1/(2a)`:
`(e^a)^{2m} (θ log n / m)^m ≤ n`. -/
private lemma exp_pow_mul_div_pow_le {m n : ℕ} {a θ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hθ : θ = 1 / (2 * a)) (hθm : (m : ℝ) ≤ θ * Real.log n) :
    Real.exp a ^ (2 * m) * (θ * Real.log n / m) ^ m ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have := Real.log_natCast_nonneg n
  set y := θ * Real.log n / m
  have : 0 ≤ y := by positivity
  have h1 : y ^ m ≤ Real.exp (θ * Real.log n - m) :=
    div_natCast_pow_le_exp_sub (by positivity) m
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hn0)
  have h3 : θ * (2 * a) = 1 := by rw [hθ]; field_simp
  have h4 := mul_le_mul_of_nonneg_right hθm (show 0 ≤ 2 * a - 1 by linarith)
  have h5 : θ * Real.log n * (2 * a) = Real.log n := by
    rw [mul_right_comm, h3, one_mul]
  push_cast
  linear_combination h4 + h5

/-- `S(m, n) ≤ 4 (eκ)^m (n^{m-1}/(m-1)!)^{1/2}` for `n > m²`: as `κ ≥ 2`, the term
`(2me)^{1/2}` of `sidonConst_le_explicit` is at most `(eκ)^m`. -/
private lemma sidonConst_le_four_mul {m n : ℕ} (hn : m ^ 2 < n) :
    sidonConst m n ≤
      4 * (Real.exp 1 * kappa) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  have hk := one_le_kappa
  refine (sidonConst_le_explicit hn).trans ?_
  gcongr
  have h1 : √(2 * m * Real.exp 1) ≤ (Real.exp 1 * kappa) ^ m := by
    refine (sqrt_two_mul_exp_le_pow m).trans (pow_le_pow_left₀ (by positivity) ?_ m)
    rw [mul_comm 2]
    gcongr
    linarith [kappa_bounds.1]
  have : 0 ≤ (Real.exp 1 * kappa) ^ m := by positivity
  linarith

/-- `n^{m-1}/(m-1)! ≤ m n^m e^m / (n m^m)` for `m, n ≥ 1`. -/
private lemma pow_sub_one_div_factorial_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : ℝ) ^ (m - 1) / (m - 1)! ≤ m * (n : ℝ) ^ m * Real.exp 1 ^ m / (n * (m : ℝ) ^ m) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h : (n : ℝ) ^ (m - 1) / (m - 1)! =
      m * (n : ℝ) ^ m / (n * (m : ℝ) ^ m) * ((m : ℝ) ^ m / m !) := by
    rw [pow_sub_one_div_factorial_eq hm hn]
    field_simp
  rw [h, mul_div_right_comm _ (Real.exp 1 ^ m)]
  gcongr
  exact pow_self_div_factorial_le_exp_pow m

/-- The terms with `m ≤ θ log n`: `r^m S(m, n) ≤ 4 m q^m`. -/
private lemma pow_mul_sidonConst_le_of_le_log {m n : ℕ} {c q θ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hθ : θ = 1 / (2 * (1 + Real.log kappa)))
    (hθm : (m : ℝ) ≤ θ * Real.log n) (hq2 : c ^ 2 * Real.exp 1 / θ ≤ q ^ 2) :
    (c * √(Real.log n / n)) ^ m * sidonConst m n ≤ 4 * m * q ^ m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk := one_le_kappa
  have hlk := Real.log_nonneg hk
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith
  have hL := Real.log_natCast_nonneg n
  have hmL : (m : ℝ) ≤ Real.log n := hθm.trans (mul_le_of_le_one_left hL hθ1)
  set K := Real.exp 1 * kappa with hK
  have hKa : K = Real.exp (1 + Real.log kappa) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  set L := Real.log n with hLdef
  set r := c * √(L / n) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = c ^ 2 * (L / n) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  set A := (n : ℝ) ^ (m - 1) / (m - 1)! with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : sidonConst m n ≤ 4 * K ^ m * √A := sidonConst_le_four_mul (sq_lt_of_le_log hn hmL)
  have h5 : A ≤ m * (n : ℝ) ^ m * Real.exp 1 ^ m / (n * (m : ℝ) ^ m) :=
    pow_sub_one_div_factorial_le hm hn
  have : 0 < K := by positivity
  clear_value r K A
  have h8 := exp_pow_mul_div_pow_le hm hn (by linarith) hθ hθm
  rw [← hKa, ← hLdef] at h8
  have h9 : (r ^ m * (4 * K ^ m * √A)) ^ 2 ≤ (4 * m * q ^ m) ^ 2 := by
    have hrm : (r ^ m) ^ 2 = (c ^ 2 * (L / n)) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, hr2]
    have e : (c ^ 2 * (L / n)) ^ m * ((n : ℝ) ^ m * Real.exp 1 ^ m / (m : ℝ) ^ m) =
        (c ^ 2 * Real.exp 1 / θ) ^ m * (θ * L / m) ^ m := by
      rw [← mul_pow (n : ℝ), ← div_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    calc (r ^ m * (4 * K ^ m * √A)) ^ 2 = 16 * ((r ^ m) ^ 2 * K ^ (2 * m) * A) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA0, mul_comm 2 m, pow_mul K]
          ring
      _ ≤ 16 * ((c ^ 2 * (L / n)) ^ m * K ^ (2 * m) *
            (m * (n : ℝ) ^ m * Real.exp 1 ^ m / (n * (m : ℝ) ^ m))) := by
          rw [hrm]
          gcongr
      _ = 16 * m / n * (((c ^ 2 * (L / n)) ^ m *
            ((n : ℝ) ^ m * Real.exp 1 ^ m / (m : ℝ) ^ m)) * K ^ (2 * m)) := by
          field_simp
      _ = 16 * m / n * ((c ^ 2 * Real.exp 1 / θ) ^ m * (K ^ (2 * m) * (θ * L / m) ^ m)) := by
          rw [e]
          ring
      _ ≤ 16 * m / n * ((q ^ 2) ^ m * n) := by gcongr
      _ = 16 * m * (q ^ m) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm m 2]
          field_simp
      _ ≤ 16 * m ^ 2 * (q ^ m) ^ 2 := by
          gcongr
          exact le_self_pow₀ hm1 two_ne_zero
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h9

/-- Each term of `∑ r^m S(m, n)`, `r = c (log n / n)^{1/2}`, tends to `0` as `n → ∞`. -/
private lemma tendsto_pow_mul_sidonConst {m : ℕ} {c : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (c * √(Real.log n / n)) ^ m * sidonConst m n) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := SidonConstant.formula2
  have h1 : Tendsto (fun n : ℕ ↦ (c * C) ^ m * √(Real.log n ^ m / n)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_natCast m).sqrt.const_mul ((c * C) ^ m)
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (by positivity) (sidonConst_nonneg _ _))
    ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e : √(Real.log n / n) ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) = √(Real.log n ^ m / n) := by
    rw [rpow_natCast_sub_one_div_two hm, sqrt_log_div_pow_mul_sqrt_pow hm hn]
  calc (c * √(Real.log n / n)) ^ m * sidonConst m n
      ≤ (c * √(Real.log n / n)) ^ m * (C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2)) := by
        gcongr
        exact h m n hm
    _ = (c * C) ^ m * (√(Real.log n / n) ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2)) := by
        rw [mul_pow, mul_pow]
        ring
    _ = _ := by rw [e]

/-- For large `n` all the terms are dominated by `4 m q^m`, if `c² e / θ < q²` with
`θ = 1/(2(1 + log κ))`. -/
private lemma eventually_pow_mul_sidonConst_le {c q θ : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hθ : θ = 1 / (2 * (1 + Real.log kappa))) (hcq : c ^ 2 * Real.exp 1 / θ < q ^ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      (c * √(Real.log n / n)) ^ m * sidonConst m n ≤ 4 * m * q ^ m := by
  have hlk := Real.log_nonneg one_le_kappa
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hlarge : ∀ᶠ n : ℕ in atTop,
      c ^ 2 * Real.exp 1 * (1 / θ + Real.log n / n) ≤ q ^ 2 := by
    have h1 := tendsto_log_pow_div_natCast 1
    simp only [pow_one] at h1
    have h2 := (h1.const_add (1 / θ)).const_mul (c ^ 2 * Real.exp 1)
    have e : c ^ 2 * Real.exp 1 * (1 / θ + 0) = c ^ 2 * Real.exp 1 / θ := by ring
    rw [e] at h2
    exact h2.eventually_le_const hcq
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hn hn1 m hm
  rcases lt_or_ge (θ * Real.log n) (m : ℝ) with h | h
  · refine (pow_mul_sidonConst_le_of_log_lt hn1 hc hq hθ0 h hn).trans
      (le_mul_of_one_le_left (by positivity) ?_)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · exact pow_mul_sidonConst_le_of_le_log hm hn1 hc hq hθ h (hcq.le)

/-- For every `c < (2e(1 + log κ))^{-1/2}`, `K_n ≥ c (log n / n)^{1/2}` if `n` is large enough. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ}
    (hc : c < 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _)).trans
      (isGreatest_bohrRadius hn).1.1.le
  have hk := one_le_kappa
  have hlk := Real.log_nonneg hk
  have := Real.exp_pos 1
  set θ := 1 / (2 * (1 + Real.log kappa)) with hθ
  have : 0 < θ := by positivity
  have hc1 : c ^ 2 * Real.exp 1 / θ < 1 := by
    have h1 := pow_lt_pow_left₀ hc hc0.le two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)] at h1
    have e : c ^ 2 * Real.exp 1 / θ = c ^ 2 * (2 * Real.exp 1 * (1 + Real.log kappa)) := by
      rw [hθ]
      field_simp
    rwa [e]
  set B := c ^ 2 * Real.exp 1 / θ
  set q := √((B + 1) / 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (B + 1) / 2 := Real.sq_sqrt (by positivity)
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    linarith
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖(c * √(Real.log n / n)) ^ (k + 1) * sidonConst (k + 1) n‖ ≤
        4 * ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) := by
    filter_upwards [eventually_pow_mul_sidonConst_le hc0.le hq0 hθ (show B < q ^ 2 by
      rw [hq2]; linarith)] with n hn k
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sidonConst_nonneg _ _))]
    exact hn (k + 1) (by omega)
  have hsum : Summable fun k : ℕ ↦ 4 * ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := q) (by rwa [Real.norm_of_nonneg hq0])
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left 4
    refine h2.congr fun k ↦ ?_
    rw [pow_one, mul_assoc]
  have htend := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ ↦ (0 : ℝ)) hsum
    (fun k ↦ tendsto_pow_mul_sidonConst (m := k + 1) (by omega) hc0.le) hbound
  rw [tsum_zero] at htend
  filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hbound,
    eventually_gt_atTop 1] with n hn hb hn1
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  exact le_bohrRadius_of_tsum_le hn1.le (by positivity) (hsum.of_norm_bounded hb) hn

/-- **The asymptotic estimate of Section 5**: `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for
`b(n) = K_n / (log n / n)^{1/2}`. -/
theorem exists_tendsto_zero_le_bohrRadius_div :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      1 / √(2 * Real.exp 1 * (1 + Real.log kappa)) + ε n ≤
        bohrRadius n / √(Real.log n / n) := by
  set B := 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))
  refine ⟨fun n ↦ min 0 (bohrRadius n / √(Real.log n / n) - B), ?_, fun n _ ↦ ?_⟩
  swap
  · dsimp only
    linarith [min_le_right 0 (bohrRadius n / √(Real.log n / n) - B)]
  refine tendsto_order.2 ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ .of_forall fun n ↦
    (min_le_left _ _).trans_lt hδ⟩
  filter_upwards [eventually_mul_sqrt_le_bohrRadius (c := B + δ / 2) (by linarith),
    eventually_ge_atTop 2] with n h hn
  have hpos : 0 < √(Real.log n / n) := by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  rw [← le_div_iff₀ hpos] at h
  exact lt_min hδ (by linarith)

end SidonConstant
