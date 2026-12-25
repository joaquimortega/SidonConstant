# M3: Lemma 1 (`SidonConstant/Tetrahedral.lean`)
- **`coeff_tetrahedralPart`**: `coeff_sum`, `coeff_monomial`. Homogeneity: the support of `T(P)` is in that of `P`.
- **`coeffSum_eq_add`**: the supports of `R(P)` and `T(P)` are the two parts of `P.support`, with the same coefficients. (Write each `coeffSum` as a sum over `P.support`.)
- **`polarCoeff_tetrahedralPart`**: `(indexExponent β) i = #{k : β k = i}`, so all of them are `≤ 1` iff `β` is injective.
- **`eval_tetrahedralPart_eq_integral`**. `P = ∑ c_α z^α` finite, so the integral is `∑ c_α z^α ∫ ∏_i r(t_i)^{α_i} = ∑ c_α z^α ∏_i ∫ r^{α_i} dμ` (`MeasureTheory.integral_fintype_prod_eq_prod`; for the integrability, bounded and measurable: `r` is integrable because its integral is `1 ≠ 0`). `∫ r^0 = 1`, `∫ r^1 = 1`, and `∫ r^k = 0` for `2 ≤ k ≤ m`; `α_i ≤ |α| = m`. So the product is `1` if all `α_i ≤ 1` and `0` otherwise.
- **`averagingFun`** is a product over `p` of the functions `t ↦ ((p/(2πi))(e^{2πi/p} - 1))⁻¹ e^{2πi t/p}` of one variable each.
  - `∫_0^1 e^{2πi k t/p} dt = (p/(2πik))(e^{2πik/p} - 1)` for `k ≥ 1`: for `k = 1` this gives (i); for `2 ≤ k ≤ m` let `p` be a prime factor of `k`; then `p ≤ m`, `e^{2πik/p} = 1`, and the factor of `p` is `0`: (ii).
  - (iii): `|r_m(t)| = |c_m|` and `|(p/(2πi))(e^{2πi/p} - 1)| = (p/(2π)) 2 sin(π/p) = sinc(π/p)` (`Complex.norm_exp_I_mul_ofReal_sub_one` or similar). So `|c_m| = (∏_{p ≤ m} sinc(π/p))⁻¹ ≤ κ` (`inv_prod_sinc_le_kappa`).
- **Lemma 1**: for `z` in the polydisc `|z_i r(t_i)| ≤ κ`, and `norm_eval_le_pow_mul_supNorm` gives `|P(z_1 r(t_1), …)| ≤ κ^m ‖P‖_∞`; integrate over a probability space.

## Implementation notes
* `coeff_remainderPart`, `support_tetrahedralPart_subset` and `support_remainderPart_subset` are
  public; they are used here and in Lemma 2.
