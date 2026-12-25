/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.SidonEstimate

/-!
# The Bohr radius of the polydisc

**Theorem 2** of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455: `K_n ≥ γ (log n / n)^{1/2}` (`theorem2`), and the
estimate `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for `b(n) = K_n / (log n / n)^{1/2}`
(`exists_tendsto_zero_le_bohrRadius_div`). For small `m` the terms of
`∑_{m ≥ 1} r^m S(m, n)` are estimated by Theorem 1, and for large `m` by the trivial estimate (3).
-/

open MvPolynomial BohnenblustHille Filter Topology
open scoped Nat

@[expose] public noncomputable section

namespace SidonConstant

/-- `(log n)^m / n ≤ m!`. -/
theorem log_pow_div_le_factorial {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.log n ^ m / n ≤ m ! := by
  sorry

/-- `(log n)² < n` for `n ≥ 1`: Theorem 1 can be used for all `1 < m < log n`. -/
theorem sq_lt_of_lt_log {m n : ℕ} (hn : 1 ≤ n) (hmn : (m : ℝ) ≤ Real.log n) : m ^ 2 < n := by
  sorry

/-- The estimate of the trivial bound that leads to (10):
`binom(n+m-1, m)^{1/2} ≤ (2e)^m max(1, n/m)^{m/2}`. -/
theorem sqrt_choose_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    √((n + m - 1).choose m) ≤ (2 * Real.exp 1) ^ m * √(max 1 ((n : ℝ) / m)) ^ m := by
  sorry

/-- **Theorem 2.** `K_n ≥ γ (log n / n)^{1/2}` for an absolute constant `γ > 0`. -/
theorem theorem2 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 1 ≤ n → γ * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- For every `c < (2e(1 + log κ))^{-1/2}`, `K_n ≥ c (log n / n)^{1/2}` if `n` is large enough. -/
theorem eventually_mul_sqrt_le_bohrRadius {c : ℝ}
    (hc : c < 1 / √(2 * Real.exp 1 * (1 + Real.log kappa))) :
    ∀ᶠ n : ℕ in atTop, c * √(Real.log n / n) ≤ bohrRadius n := by
  sorry

/-- **The asymptotic estimate of Section 5**: `b(n) ≥ (2e(1 + log κ))^{-1/2} + o(1)` for
`b(n) = K_n / (log n / n)^{1/2}`. -/
theorem exists_tendsto_zero_le_bohrRadius_div :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      1 / √(2 * Real.exp 1 * (1 + Real.log kappa)) + ε n ≤
        bohrRadius n / √(Real.log n / n) := by
  sorry

end SidonConstant
