# M4: Lemma 2 (`SidonConstant/Remainder.lean`)
- **`card_not_tetrahedral`**. All the `α` with `|α| = m`: `binom(n+m-1, m)` (`Finset.card_finsuppAntidiag_nat_eq_choose`). Those with all `α_i ≤ 1` correspond to the sets of `m` elements: `binom(n, m)`.
- **`choose_sub_choose_le`** (**the printed proof is corrected here**). For `m = 0` both sides are `0`. Let `m ≥ 1`, `x = m²/n < 1`.
  `binom(n+m-1, m) ≤ (n^m/m!)(1 + m/n)^m ≤ (n^m/m!) e^x`, and `binom(n, m) ≥ (n^m/m!)(1 - m/n)^m ≥ (n^m/m!)(1 - x)` by Bernoulli's inequality. (The paper uses `(1 - m/n)^m ≥ e^{-m²/n}`, which is false.) So the difference is at most `(n^m/m!)(e^x - 1 + x) ≤ (n^m/m!) e x`, since `e^x ≤ 1 + (e-1)x` on `[0, 1]` by convexity; and `(n^m/m!) e m²/n = e m n^{m-1}/(m-1)!`. This is better than the statement by a factor `2`.
- **Lemma 2**: Cauchy–Schwarz, `∑_{α ∈ supp R(P)} |c_α| ≤ (#supp R(P))^{1/2} (∑ |c_α|²)^{1/2}`; the coefficients of `R(P)` are coefficients of `P`, so the last factor is `≤ ‖P‖_∞` (`sum_sq_norm_coeff_le_supNorm_sq P`); `#supp R(P) ≤ binom(n+m-1, m) - binom(n, m)`. See the proof of `coeffSum_le_sqrt_choose_mul` in `BohnenblustHille/MainTheorem.lean`.

## Implementation notes
* Both estimates are proved for `n ≥ m²` and without the factor `2` (the private lemmas
  `choose_sub_choose_le_of_sq_le` and `coeffSum_remainderPart_le_of_sq_le`); the public statements
  are those of the paper.
* The inequality `(1 + m/n)^m ≤ e^{m²/n}` is `Real.one_add_div_pow_le_exp`.
* NOTEBOOK: the printed proof uses `(1 - m/n)^m ≥ e^{-m²/n}`, which is false. We use Bernoulli's
  inequality `(1 - m/n)^m ≥ 1 - m²/n` and `e^x - 1 + x ≤ ex` on `[0, 1]`.
* NOTEBOOK: the number of monomials that are not tetrahedral is `binom(n+m-1, m) - binom(n, m)`;
  the paper has `n + m + 1`.
