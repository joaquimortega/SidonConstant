/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.BohrLower

/-!
# The terms of `∑ r^m S(m, n)` for `r = 0.21 (log n / n)^{1/2}`

Bounds for the terms of the series used in the proof of `K_n ≥ 0.21 (log n / n)^{1/2}`. Everywhere
`r² n ≤ w`, where `w = c² x` if `log n ≤ x` and `c = 0.21`, and `N ≤ n`.
The bound (T) comes from `S(m, n) ≤ binom(n+m-1, m)^{1/2}`, the bound (E) from Theorem 1 in its
explicit form `sidonConst_le_explicit`. The hypotheses of the lemmas are rational inequalities.
-/

open Finset
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- `∑_{m ≥ 1} r^m S(m, n)` converges and is at most `1/2`. -/
def GoodRadius (n : ℕ) (r : ℝ) : Prop :=
  (Summable fun i : ℕ ↦ r ^ (i + 1) * sidonConst (i + 1) n) ∧
    ∑' i : ℕ, r ^ (i + 1) * sidonConst (i + 1) n ≤ 1 / 2

/-- `binom(x+m-1, m) / x^m`, written as the product `∏_{j<m} (1 + j/x)/(1 + j)`. -/
def chooseRatio (m : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range m, (1 + (j : ℝ) / x) / (1 + j)

/-- The factors of `chooseRatio`. -/
theorem chooseRatio_succ (m : ℕ) (x : ℝ) :
    chooseRatio (m + 1) x = chooseRatio m x * ((1 + (m : ℝ) / x) / (1 + m)) :=
  prod_range_succ _ _

/-- `chooseRatio` is nonnegative. -/
theorem chooseRatio_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ chooseRatio m x :=
  prod_nonneg fun _ _ ↦ by positivity

/-- `chooseRatio m x` decreases in `x`. -/
theorem chooseRatio_anti (m : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    chooseRatio m y ≤ chooseRatio m x := by
  have hy : 0 < y := hx.trans_le hxy
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  gcongr

/-- `binom(n+m-1, m) = chooseRatio m n * n^m`. -/
theorem choose_eq_chooseRatio_mul {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n + m - 1).choose m : ℝ) = chooseRatio m n * (n : ℝ) ^ m := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  induction m with
  | zero => simp [chooseRatio]
  | succ k ih =>
    have h : (n + k) * (n + k - 1).choose k = (n + k).choose (k + 1) * (k + 1) := by
      have := Nat.add_one_mul_choose_eq (n + k - 1) k
      rwa [show n + k - 1 + 1 = n + k by omega] at this
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h'
    rw [show n + (k + 1) - 1 = n + k by omega, chooseRatio_succ, pow_succ]
    have hk : (1 : ℝ) + k ≠ 0 := by positivity
    field_simp
    linear_combination (-1 : ℝ) * h' + ((n : ℝ) + k) * ih

/-- The bound (T) for one term: `(r^m S(m, n))² ≤ w^m chooseRatio m N`. -/
theorem term_le_of_chooseRatio {m n N : ℕ} {r w b : ℝ} (hN : 1 ≤ N) (hNn : N ≤ n) (hr : 0 ≤ r)
    (hw : r ^ 2 * n ≤ w) (hb : 0 ≤ b) (h : w ^ m * chooseRatio m N ≤ b ^ 2) :
    r ^ m * sidonConst m n ≤ b := by
  have hn : 1 ≤ n := hN.trans hNn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have h1 : r ^ m * sidonConst m n ≤ r ^ m * √((n + m - 1).choose m) := by
    gcongr
    exact sidonConst_le_sqrt_choose m n
  refine h1.trans (le_of_sq_le_sq ?_ hb)
  calc (r ^ m * √((n + m - 1).choose m)) ^ 2 = (r ^ 2 * n) ^ m * chooseRatio m n := by
        rw [mul_pow, Real.sq_sqrt (by positivity), choose_eq_chooseRatio_mul hn]
        ring
    _ ≤ w ^ m * chooseRatio m N :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hw m)
          (chooseRatio_anti m hN0 (by exact_mod_cast hNn))
          (chooseRatio_nonneg m (by positivity)) (by positivity)
    _ ≤ b ^ 2 := h

/-- `eκ < 6.01`. -/
theorem exp_one_mul_kappa_le : Real.exp 1 * kappa ≤ 6.01 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := kappa_bounds.2
  have h3 := one_le_kappa
  have h4 : Real.exp 1 * kappa ≤ 2.7183 * 2.210 :=
    mul_le_mul (by linarith) h2.le (by linarith) (by norm_num)
  exact h4.trans (by norm_num)

/-- The bound (E) for one term, for `n ≥ N > m²`. Here `e` is an upper bound of `(2me)^{1/2}`. -/
theorem term_le_of_explicit {m n N : ℕ} {r w b e : ℝ} (hm : 1 ≤ m) (hN : m ^ 2 < N) (hNn : N ≤ n)
    (hr : 0 ≤ r) (hw : r ^ 2 * n ≤ w) (hb : 0 ≤ b) (he : 0 ≤ e) (hem : 2 * m * 2.7183 ≤ e ^ 2)
    (h : w ^ m * (6.01 ^ m + e) ^ 2 ≤ b ^ 2 * N * (m - 1)!) :
    r ^ m * sidonConst m n ≤ b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hn : (k + 1) ^ 2 < n := hN.trans_le hNn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have hk := one_le_kappa
  have h1 : √(2 * ((k + 1 : ℕ) : ℝ) * Real.exp 1) ≤ e := by
    rw [Real.sqrt_le_left he]
    refine le_trans ?_ hem
    gcongr
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h2 : r ^ (k + 1) * sidonConst (k + 1) n ≤
      r ^ (k + 1) * ((6.01 ^ (k + 1) + e) * √((n : ℝ) ^ k / k !)) := by
    gcongr
    refine (sidonConst_le_explicit hn).trans ?_
    rw [Nat.add_sub_cancel]
    gcongr
    exact exp_one_mul_kappa_le
  refine h2.trans (le_of_sq_le_sq ?_ hb)
  rw [Nat.add_sub_cancel] at h
  have h3 : (r ^ (k + 1) * ((6.01 ^ (k + 1) + e) * √((n : ℝ) ^ k / k !))) ^ 2 =
      (r ^ 2 * n) ^ (k + 1) * (6.01 ^ (k + 1) + e) ^ 2 / (n * k !) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow (r ^ 2), pow_succ (n : ℝ)]
    field_simp
    ring
  rw [h3, div_le_iff₀ (by positivity)]
  calc (r ^ 2 * n) ^ (k + 1) * (6.01 ^ (k + 1) + e) ^ 2
      ≤ w ^ (k + 1) * (6.01 ^ (k + 1) + e) ^ 2 := by gcongr
    _ ≤ b ^ 2 * N * k ! := h
    _ ≤ b ^ 2 * (n * k !) := by
        rw [mul_assoc]
        gcongr

/-- The tail in (T): from `m = M` on, the bounds have quotients `≤ q`. -/
theorem tail_le_geometric {M n N : ℕ} {r w b q : ℝ} (hN : 1 ≤ N) (hNn : N ≤ n) (hr : 0 ≤ r)
    (hw : r ^ 2 * n ≤ w) (hb : 0 ≤ b) (hq : 0 ≤ q) (h : w ^ M * chooseRatio M N ≤ b ^ 2)
    (hquot : w * (1 + (M : ℝ) / N) ≤ q ^ 2 * (1 + M)) (i : ℕ) :
    r ^ (M + i) * sidonConst (M + i) n ≤ b * q ^ i := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  refine term_le_of_chooseRatio hN hNn hr hw (by positivity) ?_
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h1 : w * ((1 + ((M + i : ℕ) : ℝ) / N) / (1 + ((M + i : ℕ) : ℝ))) ≤ q ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_add]
      have h2 : w * ((i : ℝ) / N) ≤ q ^ 2 * i := by
        have h3 : w ≤ q ^ 2 * N := by
          have h4 : w * (1 + (M : ℝ)) ≤ q ^ 2 * N * (1 + M) := by
            have h5 : w * (1 + (M : ℝ)) ≤ w * (N * (1 + (M : ℝ) / N)) := by
              refine mul_le_mul_of_nonneg_left ?_ hw0
              rw [mul_add, mul_one, mul_div_cancel₀ _ hN0.ne']
              linarith
            refine h5.trans ?_
            have := mul_le_mul_of_nonneg_left hquot hN0.le
            linear_combination this
          exact le_of_mul_le_mul_right h4 (by positivity)
        rw [mul_div_assoc', div_le_iff₀ hN0]
        have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) i)
        linear_combination this
      rw [add_div, ← add_assoc]
      linear_combination hquot + h2
    rw [← add_assoc, chooseRatio_succ, pow_succ w]
    calc w ^ (M + i) * w * (chooseRatio (M + i) N *
          ((1 + ((M + i : ℕ) : ℝ) / N) / (1 + ((M + i : ℕ) : ℝ))))
        = (w ^ (M + i) * chooseRatio (M + i) N) *
          (w * ((1 + ((M + i : ℕ) : ℝ) / N) / (1 + ((M + i : ℕ) : ℝ)))) := by ring
      _ ≤ (b * q ^ i) ^ 2 * q ^ 2 :=
          mul_le_mul ih h1 (by positivity) (by positivity)
      _ = (b * q ^ (i + 1)) ^ 2 := by ring

/-- A series whose first `k` terms have sum `≤ A` and whose other terms are bounded by a geometric
series. -/
theorem summable_and_tsum_le {f : ℕ → ℝ} {k : ℕ} {A b q : ℝ} (hf : ∀ i, 0 ≤ f i) (hq : 0 ≤ q)
    (hq1 : q < 1) (hhead : ∑ i ∈ range k, f i ≤ A) (htail : ∀ i, f (i + k) ≤ b * q ^ i)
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

/-- The first term: `r S(1, n) = r ≤ b` if `w ≤ b² N`. -/
theorem first_term_le {n N : ℕ} {r w b : ℝ} (hN : 1 ≤ N) (hNn : N ≤ n)
    (hw : r ^ 2 * n ≤ w) (hb : 0 ≤ b) (h : w ≤ b ^ 2 * N) :
    r ^ 1 * sidonConst 1 n ≤ b := by
  rw [SidonConstant.sidonConst_one (hN.trans hNn), pow_one, mul_one]
  refine le_of_sq_le_sq ?_ hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_of_mul_le_mul_right ?_ hN0
  refine le_trans ?_ (hw.trans h)
  gcongr

/-- `r² n = 0.0441 log n` for `r = 0.21 (log n / n)^{1/2}`. -/
theorem sq_mul_natCast_eq {n : ℕ} (hn : 1 ≤ n) :
    (0.21 * √(Real.log n / n)) ^ 2 * n = 0.0441 * Real.log n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n))]
  field_simp
  ring

/-- The range `2 ≤ n`, `log n ≤ 3`. -/
theorem range1 {n : ℕ} (hN : 2 ≤ n) (hL : Real.log n ≤ 3) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 1323/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 1) (A := 0.2572) (b := 0.1146) (q := 0.297)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_one]
    exact first_term_le (N := 2) (w := 1323/10000) (by norm_num) hN hw
      (by norm_num) (by norm_num)
  · rw [show i + 1 + 1 = 2 + i by omega]
    exact tail_le_geometric (N := 2) (w := 1323/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `20 ≤ n`, `log n ≤ 7`. -/
theorem range2 {n : ℕ} (hN : 20 ≤ n) (hL : Real.log n ≤ 7) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 3087/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 1) (A := 0.1243) (b := 0.2237) (q := 0.337)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_one]
    exact first_term_le (N := 20) (w := 3087/10000) (by norm_num) hN hw
      (by norm_num) (by norm_num)
  · rw [show i + 1 + 1 = 2 + i by omega]
    exact tail_le_geometric (N := 20) (w := 3087/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `1096 ≤ n`, `log n ≤ 9`. -/
theorem range3 {n : ℕ} (hN : 1096 ≤ n) (hL : Real.log n ≤ 9) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 3969/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 1) (A := 0.0191) (b := 0.2808) (q := 0.365)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_one]
    exact first_term_le (N := 1096) (w := 3969/10000) (by norm_num) hN hw
      (by norm_num) (by norm_num)
  · rw [show i + 1 + 1 = 2 + i by omega]
    exact tail_le_geometric (N := 1096) (w := 3969/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `8103 ≤ n`, `log n ≤ 12`. -/
theorem range4 {n : ℕ} (hN : 8103 ≤ n) (hL : Real.log n ≤ 12) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 5292/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 2) (A := 0.0081 + 0.2318) (b := 0.1572) (q := 0.364)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_succ, sum_range_one]
    refine add_le_add ?_ ?_
    · exact first_term_le (N := 8103) (w := 5292/10000) (by norm_num) hN hw
        (by norm_num) (by norm_num)
    · exact term_le_of_explicit (m := 2) (N := 8103) (w := 5292/10000) (e := 3.3)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
  · rw [show i + 2 + 1 = 3 + i by omega]
    exact tail_le_geometric (N := 8103) (w := 5292/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `162754 ≤ n`, `log n ≤ 16`. -/
theorem range5 {n : ℕ} (hN : 162754 ≤ n) (hL : Real.log n ≤ 16) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 7056/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 2) (A := 0.0021 + 0.069) (b := 0.242) (q := 0.421)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_succ, sum_range_one]
    refine add_le_add ?_ ?_
    · exact first_term_le (N := 162754) (w := 7056/10000) (by norm_num) hN hw
        (by norm_num) (by norm_num)
    · exact term_le_of_explicit (m := 2) (N := 162754) (w := 7056/10000) (e := 3.3)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
  · rw [show i + 2 + 1 = 3 + i by omega]
    exact tail_le_geometric (N := 162754) (w := 7056/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `8886110 ≤ n`, `log n ≤ 24`. -/
theorem range6 {n : ℕ} (hN : 8886110 ≤ n) (hL : Real.log n ≤ 24) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 10584/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 4) (A := 0.0004 + 0.014 + 0.0572 + 0.2009)
    (b := 0.1053) (q := 0.421)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact first_term_le (N := 8886110) (w := 10584/10000) (by norm_num) hN hw
        (by norm_num) (by norm_num)
    · exact term_le_of_explicit (m := 2) (N := 8886110) (w := 10584/10000) (e := 3.3)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
    · exact term_le_of_explicit (m := 3) (N := 8886110) (w := 10584/10000) (e := 4.04)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
    · exact term_le_of_explicit (m := 4) (N := 8886110) (w := 10584/10000) (e := 4.67)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
  · rw [show i + 4 + 1 = 5 + i by omega]
    exact tail_le_geometric (N := 8886110) (w := 10584/10000) (by norm_num) hN hr hw (by norm_num)
      (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-- The range `26489122000 ≤ n`, `log n ≤ 34`. -/
theorem range7 {n : ℕ} (hN : 26489122000 ≤ n) (hL : Real.log n ≤ 34) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn : 1 ≤ n := le_trans (by norm_num) hN
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw : (0.21 * √(Real.log n / n)) ^ 2 * n ≤ 14994/10000 := by
    rw [sq_mul_natCast_eq hn]
    linarith
  refine summable_and_tsum_le (k := 5) (A := 0.0001 + 0.0004 + 0.0018 + 0.0074 + 0.0271)
    (b := 0.1257) (q := 0.463)
    (fun _ ↦ mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)) (by norm_num) (by norm_num)
    ?_ (fun i ↦ ?_) (by norm_num)
  · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
    · exact first_term_le (N := 26489122000) (w := 14994/10000) (by norm_num) hN hw
        (by norm_num) (by norm_num)
    · exact term_le_of_explicit (m := 2) (N := 26489122000) (w := 14994/10000) (e := 3.3)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
    · exact term_le_of_explicit (m := 3) (N := 26489122000) (w := 14994/10000) (e := 4.04)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
    · exact term_le_of_explicit (m := 4) (N := 26489122000) (w := 14994/10000) (e := 4.67)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
    · exact term_le_of_explicit (m := 5) (N := 26489122000) (w := 14994/10000) (e := 5.22)
        (by norm_num) (by norm_num) hN hr hw (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial])
  · rw [show i + 5 + 1 = 6 + i by omega]
    exact tail_le_geometric (N := 26489122000) (w := 14994/10000) (by norm_num) hN hr hw
      (by norm_num) (by norm_num) (by norm_num [chooseRatio, prod_range_succ]) (by norm_num) i

/-! ### The range `log n ≥ 34` -/

/-- `L³ ≤ 3.78 e^{0.286 L}` for `L ≥ 34`. -/
theorem cube_le_exp {L : ℝ} (hL : 34 ≤ L) : L ^ 3 ≤ 3.78 * Real.exp (0.286 * L) := by
  have h1 : L ≤ 34 * Real.exp ((L - 34) / 34) := by
    have := Real.add_one_le_exp ((L - 34) / 34)
    linarith
  have h2 : (34 : ℝ) ^ 3 ≤ 3.78 * Real.exp 9.724 := by
    have h9 : (8103 : ℝ) ≤ Real.exp 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 9)
    have h7 : (1.724 : ℝ) ≤ Real.exp 0.724 := by
      linarith [Real.add_one_le_exp (0.724 : ℝ)]
    rw [show (9.724 : ℝ) = 9 + 0.724 by norm_num, Real.exp_add]
    have := mul_le_mul h9 h7 (by norm_num) (Real.exp_pos _).le
    linarith
  calc L ^ 3 ≤ (34 * Real.exp ((L - 34) / 34)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    _ = 34 ^ 3 * Real.exp (3 * ((L - 34) / 34)) := by
        rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    _ ≤ 3.78 * Real.exp 9.724 * Real.exp (3 * ((L - 34) / 34)) := by gcongr
    _ ≤ 3.78 * Real.exp (0.286 * L) := by
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        linarith

/-- `(1.593 e L / m)^m ≤ e^{0.714 L}` for `1 ≤ m ≤ L/4`. -/
theorem div_pow_le_exp {m : ℕ} {L : ℝ} (hm : 1 ≤ m) (hmL : (m : ℝ) ≤ L / 4) :
    (1.593 * Real.exp 1 * L / m) ^ m ≤ Real.exp (0.714 * L) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < L := by linarith
  have h6 : (6.372 : ℝ) ≤ Real.exp 1.856 := by
    have h1 : (2.349 : ℝ) ≤ Real.exp 0.856 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
      norm_num [sum_range_succ, Nat.factorial]
    rw [show (1.856 : ℝ) = 1 + 0.856 by norm_num, Real.exp_add]
    have := mul_le_mul Real.exp_one_gt_d9.le h1 (by norm_num) (Real.exp_pos _).le
    exact le_trans (by norm_num) this
  set c := 6.372 * Real.exp 1 with hc
  have hc0 : 0 < c := by positivity
  have hlc : Real.log c = Real.log 6.372 + 1 := by
    rw [hc, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have h1 : 1 ≤ Real.log c := by
    rw [hlc]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 6.372 by norm_num)]
  have h2 : Real.log c ≤ 2.856 := by
    have := (Real.log_le_iff_le_exp (by norm_num)).2 h6
    linarith
  have h3 : 1.593 * Real.exp 1 * L / m = c * (L / 4 / m) := by rw [hc]; ring
  have h4 := Real.log_le_sub_one_of_pos (show 0 < L / 4 / m by positivity)
  have h5 : m * (L / 4 / m) = L / 4 := mul_div_cancel₀ _ hm0.ne'
  rw [h3, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    Real.log_mul hc0.ne' (by positivity)]
  have h7 := mul_le_mul_of_nonneg_left h4 hm0.le
  have h8 := mul_le_mul_of_nonneg_right hmL (sub_nonneg.2 h1)
  have h9 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ L / 4 by positivity)
  linear_combination h7 + h8 + h9 + h5

/-- `(2me)^{1/2} ≤ 0.11 · 6.01^m` for `m ≥ 2`, squared. -/
theorem two_mul_exp_le_sq {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) * 2.7183 ≤ (0.11 * 6.01 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ (6.01 : ℝ) k, ← mul_assoc, mul_pow _ (6.01 : ℝ), Nat.cast_add_one]
    have := mul_le_mul_of_nonneg_right ih (sq_nonneg (6.01 : ℝ))
    refine le_trans ?_ this
    linarith

/-- The terms with `2 ≤ m ≤ (log n)/4`, by (E). -/
theorem term_le_of_le_log_div_four {m n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hL : 34 ≤ Real.log n)
    (hm : 2 ≤ m) (hmL : (m : ℝ) ≤ Real.log n / 4) (hr : 0 ≤ r)
    (hw : r ^ 2 * n ≤ 0.0441 * Real.log n) :
    r ^ m * sidonConst m n ≤ 1.08 / Real.log n := by
  set L := Real.log n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < L := by linarith
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hsq : m ^ 2 < n := sq_lt_of_le_log hn (by rw [← hLdef]; linarith)
  refine term_le_of_explicit (N := n) (e := 0.11 * 6.01 ^ m) (by omega) hsq le_rfl hr hw
    (by positivity) (by positivity) (two_mul_exp_le_sq hm) ?_
  have hfac : ((m : ℝ) / Real.exp 1) ^ m ≤ m * (m - 1)! := by
    have h := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
    rw [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at h
    rw [div_pow, div_le_iff₀ (by positivity), ← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    linear_combination h
  have hexp : Real.exp L = n := Real.exp_log hn0
  have h1 : (0.0441 * L) ^ m * (6.01 ^ m + 0.11 * 6.01 ^ m) ^ 2 ≤
      1.2321 * (1.593 * L) ^ m := by
    have h2 : (0.0441 * L) ^ m * (6.01 ^ m + 0.11 * 6.01 ^ m) ^ 2 =
        1.2321 * (0.0441 * L * 6.01 ^ 2) ^ m := by
      rw [mul_pow (0.0441 * L), ← pow_mul, mul_comm 2 m, pow_mul]
      ring
    rw [h2]
    gcongr 1.2321 * ?_ ^ m
    linarith
  have h3 : (1.593 * L) ^ m =
      (1.593 * Real.exp 1 * L / m) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h4 : 1.2321 * (m : ℝ) * Real.exp (0.714 * L) ≤ (1.08 / L) ^ 2 * n := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← hexp,
      show Real.exp L = Real.exp (0.286 * L) * Real.exp (0.714 * L) by
        rw [← Real.exp_add]; ring_nf]
    have h5 := cube_le_exp hL
    have h6 : 1.2321 * (m : ℝ) * L ^ 2 ≤ 1.08 ^ 2 * Real.exp (0.286 * L) := by
      have h7 := mul_le_mul_of_nonneg_right hmL (sq_nonneg L)
      have h8 := Real.exp_pos (0.286 * L)
      linarith [show L / 4 * L ^ 2 = L ^ 3 / 4 by ring]
    have := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (0.714 * L)).le
    linear_combination this
  refine h1.trans ?_
  rw [h3]
  calc 1.2321 * ((1.593 * Real.exp 1 * L / m) ^ m * ((m : ℝ) / Real.exp 1) ^ m)
      ≤ 1.2321 * (Real.exp (0.714 * L) * (m * (m - 1)!)) := by
        gcongr
        exact div_pow_le_exp (by omega) hmL
    _ = 1.2321 * m * Real.exp (0.714 * L) * (m - 1)! := by ring
    _ ≤ (1.08 / L) ^ 2 * n * (m - 1)! := by gcongr

/-- `chooseRatio m n ≤ (e (1 + m/n) / m)^m`. -/
theorem chooseRatio_le_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    chooseRatio m x ≤ (Real.exp 1 * (1 + (m : ℝ) / x) / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∏ j ∈ range m, (1 + (j : ℝ) / x) ≤ (1 + (m : ℝ) / x) ^ m := by
    refine (prod_le_prod₀ (g := fun _ ↦ 1 + (m : ℝ) / x) (fun _ _ ↦ by positivity)
      fun j hj ↦ ?_).trans_eq (by rw [prod_const, card_range])
    have : j ≤ m := (mem_range.1 hj).le
    gcongr
  have h2 : ∏ j ∈ range m, (1 + (j : ℝ)) = m ! := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    exact prod_congr rfl fun j _ ↦ by push_cast; ring
  have h3 : (m : ℝ) ^ m ≤ Real.exp 1 ^ m * m ! := by
    have h := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
    rwa [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at h
  rw [chooseRatio, prod_div_distrib, h2, div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  rw [div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + (m : ℝ) / x) ^ m by positivity)
  linear_combination this

/-- The terms with `m > (log n)/4`, by (T). -/
theorem term_le_of_log_div_four_lt {m n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hmL : Real.log n / 4 ≤ m) (hLn : Real.log n / n ≤ 0.002) (hr : 0 ≤ r)
    (hw : r ^ 2 * n ≤ 0.0441 * Real.log n) :
    r ^ m * sidonConst m n ≤ 0.693 ^ m := by
  set L := Real.log n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 ≤ L := Real.log_natCast_nonneg n
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine term_le_of_chooseRatio (N := n) hn le_rfl hr hw (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left (chooseRatio_le_pow hm hn0) (by positivity)).trans ?_
  rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have h1 : 0.0441 * L * (Real.exp 1 * (1 + (m : ℝ) / n) / m) =
      0.0441 * Real.exp 1 * (L / m + L / n) := by
    field_simp
  have h2 : L / m ≤ 4 := by
    rw [div_le_iff₀ hm0]
    linarith
  have h3 : Real.exp 1 ≤ 2.7183 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h4 : 0.0441 * Real.exp 1 * (L / m + L / n) ≤ 0.0441 * 2.7183 * (4 + 0.002) := by
    gcongr
  rw [h1]
  exact h4.trans (by norm_num)

/-- The range `log n ≥ 34`. -/
theorem rangeC {n : ℕ} (hn : 1 ≤ n) (hL : 34 ≤ Real.log n) :
    GoodRadius n (0.21 * √(Real.log n / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ 0.21 * √(Real.log n / n) := by positivity
  have hw := (sq_mul_natCast_eq hn).le
  have hLn : Real.log n / n ≤ 0.002 := by
    have hbig : (1000000 : ℝ) ≤ n := by
      have h1 : (1000000 : ℝ) ≤ Real.exp 34 := by
        rw [show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 34)
      exact h1.trans ((Real.le_log_iff_exp_le hn0).1 hL)
    have hs : 1000 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hbig)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < √(n : ℝ) by positivity)
    rw [Real.log_sqrt hn0.le] at h2
    rw [div_le_iff₀ hn0]
    have h3 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (n : ℝ))
    rw [Real.mul_self_sqrt hn0.le] at h3
    linarith
  set r := 0.21 * √(Real.log n / n) with hrdef
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  set K := ⌊L / 4⌋₊
  have hKle : (K : ℝ) ≤ L / 4 := Nat.floor_le (by positivity)
  have hKlt : L / 4 < K + 1 := Nat.lt_floor_add_one _
  have hK8 : 8 ≤ K := Nat.le_floor (by push_cast; linarith)
  have hf : ∀ i, 0 ≤ r ^ (i + 1) * sidonConst (i + 1) n := fun i ↦
    mul_nonneg (pow_nonneg hr _) (sidonConst_nonneg _ _)
  refine summable_and_tsum_le (k := K) (A := 0.01 + 0.27) (b := 0.693 ^ 9) (q := 0.693) hf
    (by norm_num) (by norm_num) ?_ (fun i ↦ ?_) (by norm_num)
  · have h1 : ∀ i ∈ range K, r ^ (i + 1) * sidonConst (i + 1) n ≤
        (if i = 0 then 0.01 else 0) + 1.08 / L := by
      intro i hi
      rw [mem_range] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · have h2 : r ^ 1 * sidonConst 1 n ≤ 0.01 := by
          refine first_term_le (N := n) hn le_rfl hw (by norm_num) ?_
          have h3 : L ≤ 0.002 * n := (div_le_iff₀ hn0).1 hLn
          linarith
        rw [ite_eq_left rfl]
        exact le_add_of_le_of_nonneg h2 (by positivity)
      · rw [ite_eq_right hi0, zero_add]
        refine term_le_of_le_log_div_four hn hL (by omega) (le_trans ?_ hKle) hr hw
        exact_mod_cast (by omega : i + 1 ≤ K)
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.2 (by omega)), sum_const, card_range,
      nsmul_eq_mul]
    gcongr
    rw [mul_div_assoc', div_le_iff₀ hL0]
    linarith
  · have h1 : r ^ (i + K + 1) * sidonConst (i + K + 1) n ≤ 0.693 ^ (i + K + 1) := by
      refine term_le_of_log_div_four_lt hn (by omega) ?_ hLn hr hw
      rw [← hLdef, Nat.cast_add_one, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    refine h1.trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end SidonConstant
