# M8: Theorem 2 and the asymptotic estimate (`SidonConstant/BohrLower.lean`)
Criterion, from Wiener's lemma (vendored, `le_bohrRadius_of_tsum_le`): if `∑_{m≥1} r^m S(m,n) ≤ 1/2`, then `r ≤ K_n`. This is the first part of the proof of the paper, `∑ |c_α z^α| ≤ |c_0| + (1 - |c_0|²)/2 ≤ 1`. The sums of the paper start at `m > 1`; they must start at `m ≥ 1`, and `S(1,n) = 1`.
Let `L = log n`, `r = c (L/n)^{1/2}`, `D = binom(n+m-1, m)`.

- **`log_pow_div_le_factorial`**: `L^m/m! ≤ e^L = n` (`Real.pow_div_factorial_le_exp`).
- **`sq_lt_of_le_log`**: `L ≤ (2/e) n^{1/2}` (from `log x ≤ x/e`, or `log x ≤ x - 1` at `x = n^{1/2}/2`…), so `m² ≤ L² ≤ (4/e²) n < n`. So the condition `n > m²` of Theorem 1 holds for all `m ≤ log n`. (For `n > 1`, `log n` is irrational, so `m = log n` does not occur.)
- **`sqrt_choose_le`**: `D ≤ (n+m)^m/m! ≤ (e(n+m)/m)^m ≤ (2e max(1, n/m))^m`.
- **Theorem 2** (the proof of the paper). `n = 1` is trivial (`log 1 = 0`, and `K_1 ≥ 0`). For `n ≥ 2` and `r = ε(L/n)^{1/2}`, `ε ≤ 1`:
  - `m > L`: `r max(1, n/m)^{1/2} ≤ ε` since `L/n ≤ 1` and `(L/n)(n/m) ≤ 1`; so `r^m S(m,n) ≤ (2eε)^m`.
  - `m ≤ L`: `r^m S(m,n) ≤ r^m C^m m^{1/2} (n^m/(n m!))^{1/2} ≤ r^m C^m m^{1/2} (n/L)^{m/2} = m^{1/2} (Cε)^m ≤ (2Cε)^m`, by Theorem 1 and `n m! ≥ L^m`; for `m = 1`, `r S(1,n) = r ≤ ε`.
  - so all the terms are `≤ (C'ε)^m`; choose `C'ε = 1/3`: the sum is `≤ 1/2`.
- **`eventually_mul_sqrt_le_bohrRadius`**. If `c ≤ 0` it is trivial. Let `0 < c < (2e(1 + log κ))^{-1/2}` and `θ = 1/(2(1 + log κ))`, so `c² e/θ < 1`; `θ ≤ 1/2`. This is the threshold `m < (2 + 2 log κ)^{-1} log n` of the paper. Fix `q < 1` with `c² e/θ < q²`.
  - `m > θL`: `r^{2m} D ≤ (c² (L/n) e (n+m)/m)^m = (c² e (L/m + L/n))^m ≤ (c² e (1/θ + L/n))^m ≤ q^{2m}` for `n` large.
  - `1 ≤ m ≤ θL` (so `m² < n`): by `sidonConst_le_explicit`; `(eκ)^m + (2me)^{1/2} ≤ 4 (eκ)^m` and `A(m,n)² = m n^m/(n m!) ≤ m n^{m-1} (e/m)^m`. So `(r^m S)² ≤ 16 m n^{-1} (c² L e (eκ)²/m)^m`. The function `m ↦ (y/m)^m` increases for `m ≤ y/e`, here `y = c² e³κ² L`. Rather than this, use: `(c² L e/m)^m = (c² (e/θ)(θL/m))^m ≤ q^{2m} (θL/m)^m`, and `(eκ)^{2m} (θL/m)^m = exp(2m(1 + log κ) + m log(θL/m)) = exp((m + mθ log(θL/m))/θ) ≤ exp(L)`:
    with `x = m/(θL) ∈ (0, 1]`, `(1/θ)(m + θ m log(1/x)) = L(x + θ x log(1/x)) ≤ L`, because `x log(1/x) ≤ 1 - x` and `θ ≤ 1`. So `n^{-1}(eκ)^{2m}(θL/m)^m ≤ 1` and `r^m S(m,n) ≤ 4 m^{1/2} q^m`.
  - So for `n ≥ n₀` all the terms are bounded by the summable sequence `4 m^{1/2} q^m`, and each term tends to `0` for fixed `m` (`r^m S(m,n) ≤ r^m C^m n^{(m-1)/2} ≤ (cC)^m L^{m/2} n^{-1/2}` by `SidonConstant.formula2`, not by the vendored one). By dominated convergence for series (`tendsto_tsum_of_dominated_convergence`) the sum tends to `0`, so it is `≤ 1/2` for large `n`. The use of the dominated convergence is as in the vendored `eventually_mul_sqrt_le_bohrRadius`, but its lemmas are forbidden.
- **`exists_tendsto_zero_le_bohrRadius_div`**: `ε n = min(0, K_n/(L/n)^{1/2} - 1/√…)`; the previous statement for every `c` gives `ε → 0`. (Proved by the referee rv2, as Theorem 2.)

## Implementation notes
- SIMPLIFICATION: the exponential inequality `(eκ)^{2m} (θL/m)^m ≤ n` is proved from `y ≤ e^{y-1}` with `y = θL/m`: the exponent `m/θ + θL - m` is linear in `m` and is `≤ L` at `m = θL`.
- The dominating sequence is `4 m q^m` instead of `4 m^{1/2} q^m` (summability lemma of Mathlib).
- The case `m ≤ θL` uses `m ≤ log n` (as `θ ≤ 1`), and `(2me)^{1/2} ≤ (2e)^m ≤ (eκ)^m` since `κ ≥ 2`
  (`sidonConst_le_four_mul`, then `pow_sub_one_div_factorial_le`).
- `sqrt_choose_le` is deduced from `choose_le_exp_mul_div_pow` (M7).
- The two ranges of `m` in `theorem2` are `sqrt_pow_mul_sidonConst_le_of_log_lt` and `sqrt_pow_mul_sidonConst_le_of_le`;
  the domination for large `n` is `eventually_pow_mul_sidonConst_le`.
- `pow_mul_sqrt_choose_le` is now the public `pow_mul_sidonConst_le_of_log_lt` (for `r^m S(m,n)`), used also in M9.
- `div_natCast_pow_le_exp_sub` (`(x/m)^m ≤ e^{x-m}`) is used by `exp_pow_mul_div_pow_le` and in M9.
- `summable_and_tsum_le` (head and geometric tail, sum `≤ 1/2`) moved here from `GammaTerms.lean`.
