/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Remainder
public import SidonConstant.TetrahedralSidon
public import BohnenblustHille.RandomPolynomials

/-!
# The estimate of the Sidon constant

**Theorem 1** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` when `n > m² > 1`
(`theorem1`), from Lemmas 2 and 3; the estimate (2) (`formula2`); and the optimality of (1) and (3)
up to a factor exponential in `m` (`sidonConst_two_sided`), by random polynomials.
The file also has the elementary bounds of factorials and of `binom(n+m-1, m)` used later.
-/

open MvPolynomial
open BohnenblustHille hiding bohnenblustHille theorem1 corollary1 theorem2 formula10 sidonConst_one
  exists_sidonConst_le_pow_mul eventually_mul_sqrt_le_bohrRadius
  exists_tendsto_zero_le_bohrRadius_div
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- `m^m / m! ≤ e^m`. -/
theorem pow_self_div_factorial_le_exp_pow (m : ℕ) : (m : ℝ) ^ m / m ! ≤ Real.exp 1 ^ m := by
  rw [Real.exp_one_pow]
  exact Real.pow_div_factorial_le_exp (x := (m : ℝ)) (by positivity) m

/-- `n^{m-1}/(m-1)! = m (n^m/m!)/n` for `m, n ≥ 1`. -/
theorem pow_sub_one_div_factorial_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : ℝ) ^ (m - 1) / (m - 1)! = m * ((n : ℝ) ^ m / m !) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- `n^{(m-1)/2} = (n^{m-1})^{1/2}` for `m ≥ 1`. -/
theorem rpow_natCast_sub_one_div_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (n : ℝ) ^ (((m : ℝ) - 1) / 2) = √((n : ℝ) ^ (m - 1)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity), Nat.cast_sub hm, Nat.cast_one,
    mul_one_div]

/-- `(2me)^{1/2} ≤ (2e)^m`. -/
theorem sqrt_two_mul_exp_le_pow (m : ℕ) : √(2 * m * Real.exp 1) ≤ (2 * Real.exp 1) ^ m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  rw [Real.sqrt_le_left (by positivity)]
  have h2 : (2 : ℝ) * m ≤ 2 ^ m * 2 ^ m := by
    have h3 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
    exact mul_le_mul h4 h3 (by positivity) (by positivity)
  have h5 : Real.exp 1 ≤ Real.exp 1 ^ m * Real.exp 1 ^ m := by
    rw [← pow_add]
    exact le_self_pow₀ (Real.one_le_exp zero_le_one) (by omega)
  calc 2 * (m : ℝ) * Real.exp 1 ≤ 2 ^ m * 2 ^ m * (Real.exp 1 ^ m * Real.exp 1 ^ m) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `S(1, n) = 1`: for `P = ∑ c_i z_i` take `z_i` with `c_i z_i = |c_i|`. (The vendored proof uses
the Bohnenblust–Hille inequality.) -/
theorem sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1 := by
  refine le_antisymm ((isLeast_sidonConst 1 n).2 ⟨zero_le_one, fun P hP ↦ ?_⟩)
    (one_le_sidonConst hn 1)
  rw [one_mul]
  -- evaluate at `z_i = conj c_i / |c_i|`
  let z : Fin n → ℂ := fun i ↦
    (starRingEnd ℂ) (P.coeff (Finsupp.single i 1)) / ‖P.coeff (Finsupp.single i 1)‖
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i ↦ by
    simp only [z, norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj]
    exact div_self_le_one _
  refine le_trans ?_ (norm_eval_le_supNorm P hz)
  have h : eval z P = (coeffSum P : ℂ) := by
    rw [eval_eq, coeffSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hd : α.degree = 1 := by
      have := hP (mem_support_iff.1 hα)
      rw [Finsupp.degree_eq_weight_one]; exact this
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).1 hd
    have h0 : (‖P.coeff (Finsupp.single i 1)‖ : ℂ) ≠ 0 := by simpa using hα
    rw [Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
      Finsupp.single_eq_same, pow_one]
    simp only [z]
    rw [← mul_div_assoc, Complex.mul_conj', sq, mul_div_assoc, div_self h0, mul_one]
  rw [h, Complex.norm_real]
  exact le_abs_self _

/-- The estimate that Lemmas 2 and 3 give:
`S(m, n) ≤ ((eκ)^m + (2me)^{1/2}) (n^{m-1}/(m-1)!)^{1/2}` for `n > m²`. -/
theorem sidonConst_le_explicit {m n : ℕ} (hn : m ^ 2 < n) :
    sidonConst m n ≤ ((Real.exp 1 * kappa) ^ m + √(2 * m * Real.exp 1)) *
      √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  have hk := one_le_kappa
  refine (isLeast_sidonConst m n).2 ⟨by positivity, fun P hP ↦ ?_⟩
  have h1 := coeffSum_remainderPart_le hn hP
  have h2 := formCoeffSum_tetrahedral_le hP
  rw [← polarCoeff_tetrahedralPart,
    ← coeffSum_eq_formCoeffSum (isHomogeneous_tetrahedralPart hP)] at h2
  have h3 : √((n - 1).choose (m - 1) : ℝ) ≤ √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
    refine Real.sqrt_le_sqrt ((Nat.choose_le_pow_div _ _).trans ?_)
    gcongr
    omega
  rw [Real.sqrt_mul (by positivity)] at h1
  have h4 := supNorm_nonneg P
  have h5 : (Real.exp 1 * kappa) ^ m * √((n - 1).choose (m - 1) : ℝ) * supNorm P ≤
      (Real.exp 1 * kappa) ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) * supNorm P := by gcongr
  rw [coeffSum_eq_add]
  linarith

/-- **Theorem 1.** There is an absolute constant `C` such that
`S(m, n) ≤ C^m (n^{m-1}/(m-1)!)^{1/2}` when `n > m²` (the paper supposes also `m > 1`, which is not
needed). -/
theorem theorem1 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, m ^ 2 < n →
      sidonConst m n ≤ C ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!) := by
  have hk := one_le_kappa
  refine ⟨Real.exp 1 * kappa + 2 * Real.exp 1, by positivity, fun m n hn ↦
    (sidonConst_le_explicit hn).trans ?_⟩
  gcongr
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  linarith [sqrt_two_mul_exp_le_pow m, pow_add_pow_le (by positivity : 0 ≤ Real.exp 1 * kappa)
    (by positivity : 0 ≤ 2 * Real.exp 1) hm.ne']

/-- The sharp form of the trivial estimate of the number of monomials:
`binom(n+m-1, m) ≤ (e(n+m)/m)^m`. -/
theorem choose_le_exp_mul_div_pow {m : ℕ} (n : ℕ) (hm : 1 ≤ m) :
    ((n + m - 1).choose m : ℝ) ≤ (Real.exp 1 * ((n : ℝ) + m) / m) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc ((n + m - 1).choose m : ℝ) ≤ ((n : ℝ) + m) ^ m / m ! := by
        refine (Nat.choose_le_pow_div m (n + m - 1)).trans ?_
        gcongr
        exact_mod_cast (by omega : n + m - 1 ≤ n + m)
    _ = (((n : ℝ) + m) / m) ^ m * ((m : ℝ) ^ m / m !) := by
        rw [mul_div_assoc', ← mul_pow, div_mul_cancel₀ _ hm'.ne']
    _ ≤ (((n : ℝ) + m) / m) ^ m * Real.exp 1 ^ m := by
        gcongr
        exact pow_self_div_factorial_le_exp_pow m
    _ = _ := by rw [← mul_pow, div_mul_eq_mul_div, mul_comm]

/-- The support and the coefficients of a sum of monomials with nonzero coefficients.
From BohnenblustHille/RandomPolynomials.lean. -/
private lemma support_and_coeff_sum_monomial {σ : Type*} (s : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℂ) (hc : ∀ α ∈ s, c α ≠ 0) :
    (∑ α ∈ s, monomial α (c α)).support = s ∧
      ∀ α ∈ s, (∑ α ∈ s, monomial α (c α)).coeff α = c α := by
  classical
  have h : ∀ β, (∑ α ∈ s, monomial α (c α)).coeff β = if β ∈ s then c β else 0 := fun β ↦ by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨?_, fun α hα ↦ by rw [h, ite_eq_left hα]⟩
  ext β
  rw [mem_support_iff, h]
  by_cases hβ : β ∈ s
  · simp [hβ, hc β hβ]
  · simp [hβ]

/-- A random `m`-homogeneous polynomial with all the `D = binom(n+m-1, m)` coefficients of modulus
one and norm at most `2 (2 n log(35 m) D)^{1/2}`.
From BohnenblustHille/RandomPolynomials.lean. -/
private lemma exists_unimodular_supNorm_le {m n : ℕ} (hm : 1 ≤ m) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q.IsHomogeneous m ∧
      coeffSum Q = (n + m - 1).choose m ∧
      supNorm Q ≤ 2 * √(2 * n * Real.log (35 * m) * (n + m - 1).choose m) := by
  set A : Finset (Fin n →₀ ℕ) := Finset.finsuppAntidiag Finset.univ m with hA
  have hcard : A.card = (n + m - 1).choose m := by
    rw [hA, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  set P : MvPolynomial (Fin n) ℂ := ∑ α ∈ A, monomial α 1 with hPdef
  obtain ⟨hPs, hPc⟩ := support_and_coeff_sum_monomial A (fun _ ↦ 1) fun _ _ ↦ one_ne_zero
  rw [← hPdef] at hPs hPc
  have hP : P.IsHomogeneous m := by
    refine IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.1 hα).1
  obtain ⟨ε, hε, h⟩ := exists_signs_supNorm_le hm hP
  have hε1 : ∀ α, ‖ε α‖ = 1 := fun α ↦ by rcases hε α with h | h <;> simp [h]
  obtain ⟨hQs, hQc⟩ := support_and_coeff_sum_monomial P.support (fun α ↦ ε α * P.coeff α)
    fun α hα ↦ mul_ne_zero (norm_ne_zero_iff.1 (by rw [hε1]; exact one_ne_zero))
      (mem_support_iff.1 hα)
  have hsq : ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 = (n + m - 1).choose m := by
    rw [← hcard, hPs, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun α hα ↦ by rw [hPc α hα, norm_one, one_pow, Nat.cast_one]
  rw [hsq] at h
  refine ⟨_, IsHomogeneous.sum _ _ _ fun α hα ↦ isHomogeneous_monomial _
    (hP.degree_eq_sum_deg_support hα).symm, ?_, h⟩
  rw [coeffSum, hQs, ← hcard, ← congrArg Finset.card hPs, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [hQc α hα, norm_mul, hε1, one_mul, hPc α (hPs ▸ hα), norm_one, Nat.cast_one]

/-- The lower estimate of the Sidon constant given by random polynomials:
`binom(n+m-1, m) ≤ 280 n m S(m, n)²`. -/
private lemma choose_le_mul_sidonConst_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((n + m - 1).choose m : ℝ) ≤ 280 * n * m * sidonConst m n ^ 2 := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set D : ℝ := ((n + m - 1).choose m : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]
    exact_mod_cast Nat.choose_pos (by omega)
  have hl0 : 0 ≤ Real.log (35 * m) := Real.log_nonneg (by linarith)
  have hlog : Real.log (35 * m) ≤ 35 * m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 35 * m by positivity)
    linarith
  have hS0 := sidonConst_nonneg m n
  obtain ⟨Q, hQ, hsum, hQn⟩ := exists_unimodular_supNorm_le (n := n) hm
  rw [← hD] at hQn hsum
  have h := (coeffSum_le_sidonConst_mul hQ).trans (mul_le_mul_of_nonneg_left hQn hS0)
  rw [hsum] at h
  have h2 := pow_le_pow_left₀ hD0.le h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have h3 : D ≤ sidonConst m n ^ 2 * (8 * n * Real.log (35 * m)) := by
    refine le_of_mul_le_mul_right ?_ hD0
    linear_combination h2
  calc D ≤ sidonConst m n ^ 2 * (8 * n * (35 * m)) := h3.trans (by gcongr)
    _ = _ := by ring

/-- The estimate (2): `S(m, n) ≤ C^m n^{(m-1)/2}` with an absolute constant `C`. It follows from
Theorem 1 and the trivial estimate (3). -/
theorem formula2 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m →
      sidonConst m n ≤ C ^ m * (n : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := theorem1
  have he := Real.one_le_exp (zero_le_one (α := ℝ))
  set C := C₁ + 8 * Real.exp 1
  refine ⟨C, by positivity, fun m n hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [rpow_natCast_sub_one_div_two hm, Nat.add_sub_cancel]
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (sidonConst_le_sqrt_choose _ _).trans ?_
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Real.sqrt_zero]
    positivity
  rcases lt_or_ge ((k + 1) ^ 2) n with h | h
  · refine (h1 _ _ h).trans ?_
    gcongr
    · linarith
    · rw [Nat.add_sub_cancel]
      exact div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos k))
  · refine (sidonConst_le_sqrt_choose _ _).trans ?_
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : ((n + (k + 1) - 1).choose (k + 1) : ℝ) ≤
        (8 * Real.exp 1) ^ (k + 1) * (n : ℝ) ^ k := by
      have h2 : Real.exp 1 * ((n : ℝ) + (k + 1 : ℕ)) / (k + 1 : ℕ) ≤ 2 * Real.exp 1 * n := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : (n : ℝ) + (k + 1 : ℕ) ≤ 2 * n * (k + 1 : ℕ) := by
          push_cast
          nlinarith
        calc _ ≤ Real.exp 1 * (2 * n * (k + 1 : ℕ)) := by gcongr
          _ = _ := by ring
      have h4 : (n : ℝ) ≤ 4 ^ (k + 1) := by
        have h5 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
        have h6 : n ≤ 4 ^ (k + 1) := by
          refine h.trans ((Nat.pow_le_pow_left h5.le 2).trans (le_of_eq ?_))
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        exact_mod_cast h6
      calc _ ≤ (2 * Real.exp 1 * n) ^ (k + 1) :=
            (choose_le_exp_mul_div_pow n (by omega)).trans (by gcongr)
        _ = (2 * Real.exp 1) ^ (k + 1) * ((n : ℝ) ^ k * n) := by rw [mul_pow, pow_succ (n : ℝ)]
        _ ≤ (2 * Real.exp 1) ^ (k + 1) * ((n : ℝ) ^ k * 4 ^ (k + 1)) := by gcongr
        _ = _ := by
          rw [show 8 * Real.exp 1 = 2 * Real.exp 1 * 4 by ring, mul_pow (2 * Real.exp 1)]
          ring
    refine (Real.sqrt_le_sqrt hD).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    gcongr
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h7 : 1 ≤ (8 * Real.exp 1) ^ (k + 1) := one_le_pow₀ (by linarith)
    calc (8 * Real.exp 1) ^ (k + 1) ≤ ((8 * Real.exp 1) ^ (k + 1)) ^ 2 :=
          le_self_pow₀ h7 two_ne_zero
      _ ≤ _ := by gcongr; linarith

/-- **Optimality.** The estimates (1), for `n > m²`, and (3), for `n ≤ m²`, together give the right
value of `S(m, n)` up to a factor `c^m`, where `c > 1` is an absolute constant. -/
theorem sidonConst_two_sided :
    ∃ c : ℝ, 1 < c ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (m ^ 2 < n → √((n : ℝ) ^ (m - 1) / (m - 1)!) ≤ c ^ m * sidonConst m n ∧
        sidonConst m n ≤ c ^ m * √((n : ℝ) ^ (m - 1) / (m - 1)!)) ∧
      (n ≤ m ^ 2 → √((n + m - 1).choose m) ≤ c ^ m * sidonConst m n ∧
        sidonConst m n ≤ √((n + m - 1).choose m)) := by
  obtain ⟨C₁, hC₁, h1⟩ := theorem1
  set c := C₁ + 68
  refine ⟨c, by linarith, fun m n hm hn ↦ ?_⟩
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 := sidonConst_nonneg m n
  have hD := choose_le_mul_sidonConst_sq hm hn
  have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have h68 : 17 * (m : ℝ) ^ 2 ≤ c ^ m := by
    have h3 : (17 : ℝ) ≤ 17 ^ m := le_self_pow₀ (by norm_num) (by omega)
    calc 17 * (m : ℝ) ^ 2 ≤ 17 ^ m * (2 ^ m) ^ 2 := by gcongr
      _ = (68 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
        norm_num
      _ ≤ _ := by gcongr; linarith
  refine ⟨fun h ↦ ⟨?_, (h1 m n h).trans (by gcongr; linarith)⟩,
    fun h ↦ ⟨?_, sidonConst_le_sqrt_choose m n⟩⟩
  · have h3 : (n : ℝ) ^ m / m ! ≤ ((n + m - 1).choose m : ℝ) := by
      have := Nat.pow_le_choose (α := ℝ) m (n + m - 1)
      rwa [show n + m - 1 + 1 - m = n by omega] at this
    have h5 : (n : ℝ) ^ (m - 1) / (m - 1)! ≤ (17 * (m : ℝ) ^ 2 * sidonConst m n) ^ 2 := by
      rw [pow_sub_one_div_factorial_eq hm hn, div_le_iff₀ hn0]
      calc (m : ℝ) * ((n : ℝ) ^ m / m !) ≤ m * (280 * n * m * sidonConst m n ^ 2) := by
            gcongr; exact h3.trans hD
        _ = 280 * (m : ℝ) ^ 2 * (n * sidonConst m n ^ 2) := by ring
        _ ≤ 289 * (m : ℝ) ^ 4 * (n * sidonConst m n ^ 2) := by
            gcongr ?_ * _
            exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hm1 (by norm_num))
              (by positivity) (by norm_num)
        _ = _ := by ring
    refine ((Real.sqrt_le_left (by positivity)).2 h5).trans ?_
    gcongr
  · have h3 : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h
    have h5 : ((n + m - 1).choose m : ℝ) ≤ (17 * (m : ℝ) ^ 2 * sidonConst m n) ^ 2 := by
      calc _ ≤ 280 * (n : ℝ) * m * sidonConst m n ^ 2 := hD
        _ ≤ 280 * (m : ℝ) ^ 2 * m * sidonConst m n ^ 2 := by gcongr
        _ = 280 * (m : ℝ) ^ 3 * sidonConst m n ^ 2 := by ring
        _ ≤ 289 * (m : ℝ) ^ 4 * sidonConst m n ^ 2 := by
            gcongr ?_ * _
            exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hm1 (by norm_num))
              (by positivity) (by norm_num)
        _ = _ := by ring
    refine ((Real.sqrt_le_left (by positivity)).2 h5).trans ?_
    gcongr

end SidonConstant
