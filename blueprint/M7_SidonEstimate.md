# M7: Theorem 1 (`SidonConstant/SidonEstimate.lean`)
Let `A(m,n) = (n^{m-1}/(m-1)!)^{1/2}`.
- **`sidonConst_one`**: take `z_i = conj(c_i)/|c_i|`, so `P(z) = ∑|c_i|`; the lower bound is `one_le_sidonConst`. (Proved by the referee rv2.)
- **`sidonConst_le_explicit`**: `|||P|||₁ = |||R(P)|||₁ + |||T(P)|||₁` (`coeffSum_eq_add`), `|||T(P)|||₁ = |||T(B)|||₁` (`coeffSum_eq_formCoeffSum` and `polarCoeff_tetrahedralPart`), Lemmas 2 and 3, `binom(n-1, m-1) ≤ n^{m-1}/(m-1)!` (`Nat.choose_le_pow_div`). Then `(isLeast_sidonConst m n).2`.
- **Theorem 1**: `(2me)^{1/2} ≤ (2e)^m` (`m ≤ 2^m`...), so `C = eκ + 2e` (or any larger number) works.
- **`formula2`**: `m = 1`: `S(1,n) = 1` for `n ≥ 1` and `S(1,0) = 0` with `0^0 = 1` (`SidonConstant.sidonConst_one`). `m ≥ 2`, `n > m²`: Theorem 1 and `(m-1)! ≥ 1`. `1 ≤ n ≤ m²`: `binom(n+m-1, m) ≤ (n+m-1)^m/m! ≤ (e(n+m)/m)^m ≤ (2en)^m` (as `(n+m)/m ≤ n + 1 ≤ 2n`), and `n^m = n^{m-1} n ≤ n^{m-1} m² ≤ n^{m-1} 4^m`. `n = 0`, `m ≥ 2`: `S(m,0) = 0` by the trivial estimate, `binom(m-1, m) = 0`.
- **Optimality** (the paper: "using the Salem–Zygmund inequality"). The vendored file has random polynomials with signs, `exists_signs_supNorm_le`: with the coefficients `±1` on the `D = binom(n+m-1, m)` monomials there is `Q` with `|||Q|||₁ = D` and `‖Q‖_∞ ≤ 2(2n log(35m) D)^{1/2}` (`exists_unimodular_supNorm_le`, private there: copy it with attribution). So `S(m,n) ≥ D^{1/2}/(2(2n log(35m))^{1/2})` for all `m, n ≥ 1`.
  - `D ≥ n^m/m!`, so `D^{1/2} ≥ (n/m)^{1/2} A(m,n)` and `A(m,n) ≤ 2(2m log(35m))^{1/2} S(m,n) ≤ c^m S(m,n)` for **all** `n ≥ 1`.
  - If `n ≤ m²`: `D^{1/2} ≤ 2(2m² log(35m))^{1/2} S(m,n) ≤ c^m S(m,n)`.
  - Upper estimates: Theorem 1 (`m ≥ 2`), `S(1,n) = 1 = A(1,n)`, and `sidonConst_le_sqrt_choose`.
  The paper says "a factor less than `c^m` with `c < 1`"; it must be `c > 1`. For `n ≤ m²` the estimate (1) is false in general (`n = 2`: `S(m,2) ≥ 1` and `A(m,2) → 0` faster than any exponential).

## Implementation notes
- `choose_le_exp_mul_div_pow` (public): `binom(n+m-1, m) ≤ (e(n+m)/m)^m`; used for (2) and in M8.
- `exists_unimodular_supNorm_le` is copied from `BohnenblustHille/RandomPolynomials.lean` (private there), with the conclusion `|||Q|||₁ = D`.
- SIMPLIFICATION: in the optimality, the single estimate `D ≤ 280 n m S(m,n)²` (with `log(35m) ≤ 35m`) gives both lower bounds; the constant is `c = C + 68`, `C` that of Theorem 1.
- In (2) the case `m = 1`, `n > 1`, is covered by Theorem 1; `sidonConst_one` is not needed.
- Quality pass: new public lemmas `pow_self_div_factorial_le_exp_pow` (`m^m/m! ≤ e^m`), `pow_sub_one_div_factorial_eq`
  (`n^{m-1}/(m-1)! = m (n^m/m!)/n`), `rpow_natCast_sub_one_div_two` and `sqrt_two_mul_exp_le_pow` (`(2me)^{1/2} ≤ (2e)^m`),
  used in this file and in M8, M9.
