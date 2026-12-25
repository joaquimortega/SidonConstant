# Vendored code
The folder `BohnenblustHille/` (11 files) is copied **without changes** from the formalization of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes, K. Seip, *The Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2) 174 (2011) (MR2811605), https://github.com/joaquimortega/MR2811605, commit `df1fa6f`, Apache 2.0, by the same author. The file `BohnenblustHille.lean` only lists the imports.

| Used here | File |
|---|---|
| the polydisc, `‖P‖_∞`, `|||P|||₁`, `S(m, n)`, `K_n`, the symmetric form of a polynomial | `Defs.lean` |
| maximum principle, Parseval's identity, number of monomials | `Polydisc.lean` |
| symmetric forms; the inequality (6) of Harris | `Polar.lean` |
| the infimum `S(m, n)` is attained, the unconditional basis constant, the trivial estimate (3) | `MainTheorem.lean` |
| Wiener's lemma (Lemma 4), `K_1 = 1/3`, `K_n ≥ (1/3) n^{-1/2}`, the criterion `∑ r^m S(m, n) ≤ 1/2` | `BohrRadius.lean` |
| random signs, `K_n ≤ 2 (log n / n)^{1/2}`, lower estimates of `S(m, n)` | `RandomSigns.lean`, `RandomPolynomials.lean` |

`Blei.lean`, `HardyLittlewood.lean`, `Bayart.lean` and `BohrRadiusLower.lean` are there because the files above import them. The Bohnenblust–Hille inequality with its corollary, and what MR2811605 deduces from it (the estimates of `K_n` from below, and also its proof of `S(1, n) = 1`), are **not** used in the proofs of this paper, since they contain stronger forms of its Theorems 1 and 2.
