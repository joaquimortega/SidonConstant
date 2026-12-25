# Blueprint: The Sidon constant for homogeneous polynomials
J. Ortega-Cerdà, M. Ounaïes, K. Seip, arXiv:0903.1455v1. The `.lean` files are the source of the statements; these documents contain the proofs and the dependencies.

| Module | File | Paper | Depends on |
|---|---|---|---|
| M0 vendored | `BohnenblustHille/*.lean`, `SidonConstant/Defs.lean` | definitions, (3), (4), (6), `K_1 = 1/3`, Lemma 4 (Wiener) | MR2811605 |
| M1 | `Polarization.lean` | Section 2, (5) | M0 |
| M2 | `Kappa.lean` | Lemma 1, the constant `κ` | M0 |
| M3 | `Tetrahedral.lean` | Lemma 1, `T(B)` | M1, M2 |
| M4 | `Remainder.lean` | Lemma 2 | M3 |
| M5 | `Hypercontractivity.lean` | Theorem 3 | Defs |
| M6 | `TetrahedralSidon.lean` | Lemma 3 | M3, M5 |
| M7 | `SidonEstimate.lean` | Theorem 1, (2), optimality | M4, M6 |
| M8 | `BohrLower.lean` | Theorem 2, `b(n)` | M7 |
| M9 | `GammaTerms.lean`, `Gamma.lean` | `γ > 0.2`, proved for `γ = 0.21` | M2, M7, M8 |

**Rule.** The new proofs must not use `BohnenblustHille.bohnenblustHille`, `theorem1`, `corollary1`, `theorem2`, `formula10`, `sidonConst_one`, `exists_sidonConst_le_pow_mul`, `eventually_mul_sqrt_le_bohrRadius`, `exists_tendsto_zero_le_bohrRadius_div` of the vendored files: they use the Bohnenblust–Hille inequality, which would make this paper trivial. Forbidden too, as patterns to copy, are the private lemmas of `BohrRadiusLower.lean` `sidonConst_le_mul_sqrt_choose_div`, `pow_mul_sidonConst_le_of_sq`, `pow_mul_sidonConst_le`, `pow_mul_sidonConst_le_of_two_le`, `tendsto_pow_mul_sidonConst_zero`. The files of M7–M9 open the namespace with `hiding` these names. `SidonConstant.sidonConst_one` has a direct proof. The same holds for three other vendored results: `sum_sqrt_sum_classCard_mul_le` (it contains a stronger Lemma 3), `bayart` and `sum_sqrt_sum_sq_norm_coeff_le` (they replace Theorem 3). Allowed: everything on `supNorm`, `polarForm`, `sidonConst`, the trivial estimate, `wiener`, `le_bohrRadius_of_tsum_le`, the random polynomials and the lower estimates.
