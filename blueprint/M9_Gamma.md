# M9: `γ = 0.21` (`SidonConstant/Gamma.lean`)
`c = 0.21`, `c² = 0.0441`, `L = log n`, `u = c L^{1/2}`, `r = u n^{-1/2}`, `t_m = r^m S(m,n)`. To prove: `∑_{m≥1} t_m ≤ 1/2` for all `n ≥ 2`. (`n = 1` is trivial.)
Bounds: `t_1 = r`; (T) `t_m ≤ u^m (D/n^m)^{1/2}`, `D/n^m = (1/m!) ∏_{j<m} (1 + j/n)`; (E) for `n > m²`, `m ≥ 2`: `t_m ≤ u^m n^{-1/2} (6.01^m + (2me)^{1/2})/((m-1)!)^{1/2}`, since `eκ < 2.7183·2.21 < 6.01`.
Numerically the best combination of (T) and (E) has its maximum `0.382` at `n ≈ 3100`.

Bounds of the exponential and of the logarithm: `L ≤ x` is `n ≤ e^x`; the ranges below overlap, so rational bounds of `e^x` are enough.

| Range | `t_1` | `t_m`, `m ≥ 2` | total |
|---|---|---|---|
| A1: `2 ≤ n ≤ 100` (`L ≤ 4.61`, `u ≤ 0.451`) | `≤ 0.21 e^{-1/2} < 0.128` (`log n/n ≤ 1/e`) | (T), `D/n^m ≤ (m+1)/2^m` (value at `n = 2`): `(u/√2)^m (m+1)^{1/2}` | `< 0.41` |
| A2: `100 ≤ n`, `L ≤ 8` (`u ≤ 0.594`) | `< 0.046` | (T), `D/n^m ≤ ∏(1 + j/100)/m!` | `< 0.43` |
| B1: `8 ≤ L ≤ 9.3` (`u ≤ 0.6405`) | `< 0.012` | (T) | `< 0.48` |
| B2: `9.3 ≤ L ≤ 14` (`u ≤ 0.786`) | `< 0.007` | `m = 2` by (E): `≤ u² 39.5 e^{-L/2} < 0.155` (`L e^{-L/2}` decreases); `m ≥ 3` by (T): `< 0.33` | `< 0.49` |
| B3: `14 ≤ L ≤ 22` (`u ≤ 0.985`) | `< 0.001` | `m = 2, 3` by (E): `< 0.1`; `m ≥ 4` by (T): `< 0.35` | `< 0.45` |
| B4: `22 ≤ L ≤ 34` (`u ≤ 1.2246`) | ~0 | `m = 2, …, 5` by (E): `< 0.1`; `m ≥ 6` by (T): `< 0.24` | `< 0.35` |
| C: `L ≥ 34` | ~0 | `m ≤ L/4` by (E), `m > L/4` by (T) | `< 0.36` |

For the tails in (T), `m ≥ M`: `D/n^m ≤ (1/m!) e^{m²/(2n)}` is good only for `m² ≤ n`; simpler is `D/n^m = ∏_{j<m} (1 + j/n)/(1 + j)`, a product of factors that decrease with `j`, so the terms `u^m (D/n^m)^{1/2}` have quotients `u((1 + m/n)/(1 + m))^{1/2}`, decreasing in `m`: compare the tail with a geometric series.
A range where the numbers are tight can be split; the best bounds leave room everywhere (the total is never above `0.39`). The entries for (T) allow a tail estimated by a geometric series from its first term; the tightest row is B2, `0.489`.
In each row use that `L^{m/2} e^{-L/2}` decreases for `L ≥ m` and that `D/n^m` decreases in `n`. Rational bounds that are enough: `e^8 > 2980`, `e^{9.3} > 10930`, `e^{14} > 1.2·10⁶`, `e^{22} > 3.5·10⁹`. The criterion `le_bohrRadius_of_tsum_le` needs also `Summable`: compare with a geometric series.

**Range C.** `m > L/4`: `t_m² ≤ (c² e (L/m)(1 + m/n))^m ≤ (c² e (4 + L/n))^m ≤ 0.48^m`, so `t_m ≤ 0.693^m`, `m ≥ 9`, and the sum is `≤ 0.693^9/0.307 < 0.13`.
`2 ≤ m ≤ L/4` (then `m² < n`): `(2me)^{1/2} ≤ 0.11·6.01^m` for `m ≥ 2`, so `t_m² ≤ 1.24 m n^{-1} (1.593 L)^m/m! ≤ 1.24 m n^{-1} (1.593 e L/m)^m`. For `m ≤ L/4`, `(y/m)^m` increases for `m ≤ y/e`, `y/e = 1.593 L`; so `(1.593 e L/m)^m ≤ (4·1.593 e)^{L/4} = 17.33^{L/4} ≤ e^{0.7132 L}`. Each `t_m ≤ (1.24 (L/4) e^{-0.286 L})^{1/2}`, and there are at most `L/4` terms: the sum is `≤ (L/4)(0.31 L)^{1/2} e^{-0.143 L}`, which decreases for `L ≥ 34` and at `L = 34` is `8.5·3.25·0.0078 = 0.22`. Total `< 0.13 + 0.22 + 0.001 < 0.36`.

**`exists_bohrRadius_eq_mul_sqrt`**: `b(n) = K_n/(log n/n)^{1/2}`, the previous result and `bohrRadius_le_two_mul_sqrt`.

## Implementation notes
The helper lemmas are in `SidonConstant/GammaTerms.lean`; `Gamma.lean` only does the case distinction on `L = log n`.
`GoodRadius n r` is "`∑_{m≥1} r^m S(m,n)` converges and is `≤ 1/2`".

* No square roots of `u` are used: everywhere `r²n ≤ w`, with `w = c²x = 441x/10⁴` if `L ≤ x`. The hypotheses of the lemmas
  (`term_le_of_chooseRatio` = (T), `term_le_of_explicit` = (E), `tail_le_geometric`, `first_term_le`) are rational inequalities
  checked by `norm_num`; `summable_and_tsum_le` adds head and geometric tail.
* (T) uses `chooseRatio m x = ∏_{j<m} (1+j/x)/(1+j) = binom(x+m-1,m)/x^m`, decreasing in `x`.
* The ranges A1–B4 are replaced by seven ranges (`goodRadius_of_log_le_three`, …, `_thirtyfour`), with the common
  pattern `goodRadius_of_head_le`. Each has `n ≥ N` and `L ≤ x`; `N ≤ e^{x'}`, `x'` the end of the previous range.
  The tail in (T) starts at `m = M`. The terms `2 ≤ m < M` are estimated by (E), and `t_1 = r ≤ (w/N)^{1/2}`.

| range | `N` | `x` | `M` | total (bound used) |
|---|---|---|---|---|
| 1 | 2 | 3 | 2 | `< 0.43` |
| 2 | 20 | 7 | 2 | `< 0.47` |
| 3 | 1096 | 9 | 2 | `< 0.47` |
| 4 | 8103 | 12 | 3 | `< 0.49` |
| 5 | 162754 | 16 | 3 | `< 0.49` |
| 6 | 8886110 | 24 | 5 | `< 0.46` |
| 7 | 26489122000 | 34 | 6 | `< 0.28` |

* Range C (`goodRadius_of_thirtyfour_le_log`): as written, with `K = ⌊L/4⌋`. For `2 ≤ m ≤ K` each term is bounded by `1.08/L` (so their sum is `≤ 0.27`);
  this needs `L³ ≤ 3.78 e^{0.286 L}` for `L ≥ 34` (`cube_le_exp`), proved from `e^y ≥ 1 + y` and `e > 2.7182818283` (`e^9 ≥ 8103`). The terms `m > K` are `≤ 0.693^m` (`pow_mul_sidonConst_le_of_log_lt` of M8 with `θ = 1/4`),
  `m ≥ 9`. Only `L/n ≤ 0.002` is used of the size of `n`, and `t_1 ≤ 0.01`. Total `< 0.41`.
