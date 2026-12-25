# M2: the constant κ (`SidonConstant/Kappa.lean`)
Notation: `s_p = sinc(π/p)`, `a = ζ(2) = π²/6`.

1. **Positivity**: `|π/p| ≤ π/2 < π` and `Real.sinc_pos`.
2. **Convergence**: `|s_p - 1| ≤ (π/p)²/6 ≤ 2/p²` (`Real.sin_gt_sub_cube` or the Taylor bound; `sinc ≤ 1`), summable over the primes (`Nat.Primes.summable_rpow` or comparison with `∑ 1/n²` and `Subtype` injectivity). Then `multipliable_one_add_of_summable` or the version of the library for real numbers.
3. **The product is positive**: an infinite product of positive factors `1 - u_p` with `∑ u_p < ∞`. Way: `∑ log s_p` converges absolutely (`Real.summable_log_one_add_of_summable`), so the product is `exp(∑ log s_p) > 0` (`Real.rexp_tsum_eq_tprod`). This gives 2 again.
4. **Partial products**: every factor is in `(0, 1]`, so `∏' ≤ ∏_{p ∈ s}`; invert. `s = ∅` gives `1 ≤ κ`.
5. **The value.** For `0 < t ≤ 1/2`, `t = 1/p`:
   - (a) `sinc(πt) ≥ 1 - a t² + (π⁴/120 - ε) t⁴`-type bound: `sinc x ≥ 1 - x²/6 + x⁴/120 - x⁶/5040`, `sinc x ≤ 1 - x²/6 + x⁴/120` for all real `x` (integrate `cos ≤ 1` repeatedly, or the Taylor bounds of Mathlib/Tau Ceti; search first).
   - (b) `(1 - t²)^a = exp(a log(1 - t²)) ≤ exp(-a t² - a t⁴/2) ≤ 1 - y + y²/2`, `y = a t² + a t⁴/2`. The coefficient of `t⁴` is `(a² - a)/2 = 0.530…`, less than `π⁴/120 = 0.811…`, so `(1 - t²)^a ≤ sinc(πt)` for `t ≤ 1/3`, say; only small `t` is needed.
   - (c) in the other direction `sinc(πt) ≤ (1 - t²)^a (1 + 0.33 t⁴)` for `t ≤ 1/17` (it is false for `t = 1/2`; the implemented proof is in logarithmic form, see the notes at the end) (true value of the constant: `(ζ(2) - ζ(4))/2 = 0.281…`, plus `O(t²)`).
   - (d) Euler's product (`riemannZeta_eulerProduct_tprod` or `_hasProd` at `s = 2`, and `riemannZeta_two`): `∏_p (1 - p⁻²) = 6/π²`.
   With `F` the set of the primes `≤ 13`, `Q = ∏_{p ∈ F} s_p`, `q = ∏_{p ∈ F} (1 - p⁻²)`, `W = ((6/π²)/q)^a = ∏_{p > 13} (1 - p⁻²)^a`:
   `Q W ≤ κ⁻¹ ≤ Q W exp(0.33 ∑_{p ≥ 17} p⁻⁴)`, and `∑_{p ≥ 17} p⁻⁴ ≤ ∑_{k ≥ 17} k⁻⁴ ≤ 1/(3·16³) < 8.2·10⁻⁵`, so the last factor is `< 1 + 2.8·10⁻⁵`.
   Numerically `1/(Q W) = 2.209243…` and `κ = 2.209226…`; the bounds needed are `2.209` and `2.210`, relative margins `1.0·10⁻⁴` and `3.4·10⁻⁴`. (With the primes `≤ 7` only: `1/(QW) = 2.209308`, also enough for the upper bound.)
   For the numbers: `sin(π/2) = 1`, `sin(π/3) = √3/2`; `sin(π/p)` for `p = 5, 7, 11, 13` by the Taylor polynomials with `Real.pi_gt_d6`, `Real.pi_lt_d6` (or more digits). `W` is a real power of a number near `1` (`(6/π²)/q = 0.98…`): use `exp` and `log` bounds, or `1 - y + …` as in (b).
   The implementer may choose other elementary bounds; the raw product would need the primes up to about 2000.

## Implementation notes
* Step 1: positivity is `Real.sinc_pos` with `|π/p| < π`. Steps 2 and 3 are one argument: `∑ log s_p` converges and the product is its exponential.
* Step 5(a): the two Taylor bounds for `sinc` are needed, and proved, only on `(0, 1]`, from `TauCeti.sin_bound_seven`: `1 - x²/6 + x⁴/120 - x⁶/4900 ≤ sinc x ≤ 1 - x²/6 + x⁴/120`. The last coefficient of the lower bound is `1/4900` instead of `1/5040`, to absorb the error term of degree `9` of the sine.
* Steps 5(b), 5(c): everything is in logarithmic form, so no real powers occur: for `0 < t ≤ 1/17`, `0 ≤ log sinc(πt) - a log(1 - t²) ≤ 0.33 t⁴` (`log_sinc_sub_bounds`), with the Taylor polynomial of degree `2` of `log(1 - u)`.
* Numerical values: the products over the primes `≤ 13` are estimated by the Mathlib tactic `dyadic_interval`, after writing `sinc(π/p) = cos(π/2 - π/p)/(π/p)` (the tactic knows `cos`, not `sin`). No Taylor polynomials are used here. The file needs a `public meta import` of each extension of the tactic that it uses.
