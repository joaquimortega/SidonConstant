# Formalization of Ortega-Cerdà–Ounaïes–Seip, *The Sidon constant for homogeneous polynomials* (2009)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, M. Ounaïes, K. Seip, *The Sidon constant for homogeneous polynomials*, [arXiv:0903.1455](https://arxiv.org/abs/0903.1455), 2009.

The preprint was not published; the later paper of A. Defant, L. Frerick and the same authors in Ann. of Math. 174 (2011) (MR2811605) contains stronger forms of its two theorems, with other methods, and has [its own formalization](https://github.com/joaquimortega/MR2811605). Here the results are proved with the method of the preprint.
The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

For a polynomial `P(z) = ∑ c_α z^α` in `n` complex variables, `‖P‖_∞` is its supremum on the polydisc `𝔻ⁿ` and `|||P|||₁ = ∑|c_α|`. `S(m,n)` is the Sidon constant of the monomials of degree `m`, the least `C` with `|||P|||₁ ≤ C‖P‖_∞` for all `m`-homogeneous `P`; `K_n` is the `n`-dimensional Bohr radius.

| Paper | Lean (namespace `SidonConstant`, or `BohnenblustHille` where it says BH) |
|---|---|
| **Theorem 1**: `S(m,n) ≤ C^m √(n^{m-1}/(m-1)!)` for `n > m²`; the explicit estimate that the proof gives | `theorem1`, `sidonConst_le_explicit` |
| (2) `S(m,n) ≤ C^m n^{(m-1)/2}`; (3), the trivial estimate; `S(1,n) = 1` | `formula2`, BH `sidonConst_le_sqrt_choose`, `sidonConst_one` |
| (1), for `n > m²`, and (3), for `n ≤ m²`, give the right value of `S(m,n)` up to a factor `c^m`; lower estimate in `n` | `sidonConst_two_sided`, BH `exists_rpow_le_pow_mul_sidonConst` |
| `S(m,n)` is the unconditional basis constant of the monomials | BH `sidonConst_eq_unconditionalConst` |
| **Theorem 2**: `K_n ≥ γ √(log n/n)`; `γ = 0.21` for all `n`; `K_n = b(n)√(log n/n)` with `0.21 ≤ b(n) ≤ 2` | `theorem2`, `bohrRadius_ge_mul_sqrt`, `exists_bohrRadius_eq_mul_sqrt` |
| `b(n) ≥ 1/√(2e(1+log κ)) + o(1)` | `exists_tendsto_zero_le_bohrRadius_div` |
| (4) and `K_1 = 1/3`; the largest `r` in the definition of `K_n` exists | BH `one_third_mul_sqrt_le_bohrRadius`, `bohrRadius_le_two_mul_sqrt`, `bohrRadius_one`, `isGreatest_bohrRadius` |
| **Lemma 1**: `‖T(P)‖_∞ ≤ κ^m ‖P‖_∞` for the tetrahedral part; the functions `r_m`; the product `κ = (∏_p sinc(π/p))⁻¹` converges and `2.209 < κ < 2.210` | `supNorm_tetrahedralPart_le`, `integral_averagingFun`, `integral_averagingFun_pow`, `norm_averagingFun_le`, `multipliable_sinc_pi_div_prime`, `kappa_bounds` |
| **Lemma 2**: the estimate of `\|\|\|R(P)\|\|\|₁` for `n > m²`; the number of monomials that are not tetrahedral | `coeffSum_remainderPart_le`, `card_not_tetrahedral` |
| **Theorem 3** (hypercontractivity): `(𝔼\|X\|²)^{1/2} ≤ e^m 𝔼\|X\|` for a homogeneous Rademacher chaos of order `m` with complex coefficients | `hypercontractivity` |
| **Lemma 3**: `\|\|\|T(B)\|\|\|₁ ≤ (eκ)^m √binom(n-1,m-1) ‖P‖_∞` | `formCoeffSum_tetrahedral_le` |
| **Lemma 4** (F. Wiener) | BH `wiener` |
| Section 2: symmetric forms and polynomials, the polarization formula (5), Harris's inequality (6), `‖P‖_∞ ≤ ‖B‖_∞`, `\|\|\|P\|\|\|₁ = \|\|\|B\|\|\|₁` | `polarization`, `exists_polarCoeff_eq`, `multiForm_single`, `supNorm_le_formSupNorm`, `coeffSum_eq_formCoeffSum`, BH `harris`, `polarForm_diag`, `polarForm_comp_perm` |
| Section 5: `(log n)^m/n ≤ m!`, and the estimate behind (10) | `log_pow_div_le_factorial`, `sqrt_choose_le` |

The definitions are in [`SidonConstant/Defs.lean`](SidonConstant/Defs.lean) and [`BohnenblustHille/Defs.lean`](BohnenblustHille/Defs.lean).

**No hypotheses from the literature.** Everything that the paper quotes and uses is proved. Theorem 3, quoted from de la Peña and Giné, is proved here with the logarithmic Sobolev inequality of Gross on the discrete cube (`logSobolev_cube`).
Harris's inequality, Wiener's lemma, the estimates (3), (4) and random polynomials come from the formalization of MR2811605, copied in `BohnenblustHille/` ([`VENDORED.md`](VENDORED.md)). Its Bohnenblust–Hille inequality and what follows from it are not used in the proofs; this was checked by following all the constants that the theorems depend on.

**Not formalized** (quoted in the paper for the history, and not used): Queffélec's inequality for the `ℓ^{2m/(m+1)}` norm of the coefficients (it is the Bohnenblust–Hille inequality, in the formalization of MR2811605), and the estimate `K_n ≥ c √(log n/(n log log n))` of Defant and Frerick, which is weaker than Theorem 2.

## What the formalization found

All numbered statements of the paper are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 14 entries on errors, gaps and misprints; the main ones:

- **Lemma 2** (1, 2): the number of monomials is `binom(n+m-1, m) - binom(n, m)`, not with `n+m+1`; and the proof uses `(1-m/n)^m ≥ e^{-m²/n}`, which is false. Bernoulli's inequality is enough, and gives the estimate without the factor `2` under the root.
- **Introduction** (3): (1) and (3) give the right value of `S(m,n)` up to a factor `c^m` with `c > 1`, not `c < 1`.
- **Theorem 2** (4–6): the sums over `m > 1` must be over `m ≥ 1`; the condition `n > m²` of Theorem 1 holds for all `m ≤ log n`, which is not said.

A corrected version of the paper is [`fixed/sidonconstant_fixed.pdf`](fixed/sidonconstant_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 41 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file [`SidonConstantChallenge.lean`](SidonConstantChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The new part has 3227 lines in 11 files, and builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.5.0`, which fixes the versions of the other two.

```sh
lake exe cache get
lake build SidonConstant
```

## Repository

| Path | Content |
|---|---|
| `SidonConstant/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `BohnenblustHille/` | files copied from the formalization of MR2811605 |
| `SidonConstantChallenge.lean`, `SidonConstantSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents (which also found many of the proofs), implementation by Claude Sonnet 5.6. License: Apache-2.0.
