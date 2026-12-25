# Notebook: The Sidon constant for homogeneous polynomials (arXiv:0903.1455)
J. Ortega-Cerdà, M. Ounaïes, K. Seip, preprint of 8 March 2009. The PDF is authoritative; it was made from the TeX file (compared by a program: no difference in the text). The numbers of section 1 are used in the list of changes of the corrected version (`fixed/`). The theorems, lemmas and formulas have the numbers of the PDF.

## 1. Errors, gaps and clarifications
All the numbered statements are right.
1. **Proof of Lemma 2, the number of monomials (p. 5).** The number of monomials of degree `m` in `n` variables with `max α_j > 1` is `binom(n+m-1, m) - binom(n, m)`; the paper has `n+m+1` (three times). The final estimate is true also with the printed number.
2. **Proof of Lemma 2, the last display (p. 5).** The step from `(1+m/n)^m - (1-m/n)^m` to `e^{m²/n} - e^{-m²/n}` needs `(1-m/n)^m ≥ e^{-m²/n}`, and the opposite inequality is true. The lemma holds: `(1-m/n)^m ≥ 1 - m²/n` (Bernoulli), and for `x = m²/n ≤ 1`, `e^x - 1 + x ≤ e x`. This gives the bound with `me` in place of `2me`. (The difference of the two powers is also at most `2 sinh(m²/n)`, since only the odd terms of the binomial expansions remain, so the second line of the display is true, but not for the reason suggested.)
3. **Introduction, after (3) (p. 2): "up to a factor less than `c^m` with `c < 1`".** It must be `c > 1` (or "greater than" in place of "less than"). Precisely: (1) gives the right value for `n > m²` and (3) for `n ≤ m²` (`sidonConst_two_sided`). For `n ≤ m²` the estimate (1) is false in general: `S(m,2) ≥ 1`, and the right side of (1) tends to `0` for `n = 2`, `m → ∞`. So some hypothesis like `n > m²` is needed in Theorem 1.
4. **Proof of Theorem 2, the term `m = 1` (p. 7).** The sums over `m > 1` must be over `m ≥ 1`. Theorem 1 is for `m > 1`; for `m = 1` one uses `S(1,n) = 1`, and the estimate (11) holds also for this term.
5. **Proof of Theorem 2, the ranges `m > log n` and `m < log n` (pp. 7–8).** The case `m = log n` is not mentioned; it does not occur if `n > 1`, because `log n` is irrational. The argument works also for `m ≤ log n`.
6. **Proof of Theorem 2, the hypothesis `n > m²` of Theorem 1 (p. 8).** It is satisfied for all `m ≤ log n`, also for small `n`, because `(log n)² ≤ (4/e²) n < n` (`sq_lt_of_le_log`). The paper does not say it.
7. **Proof of Lemma 3 (p. 7).** The function `λ_{i_1}(z)` is `0/0` if the sum vanishes; take the value `0` there. Its modulus is `1` otherwise, so the point `λ(z)` is in the closed polydisc; the supremum is the same by continuity. In the last step but one the constant of Harris is `(m/(m-1))^{m-1} ≤ e`.
8. **Section 5, `b(n) ≥ 1/√(2e(1+log κ)) + o(1)` (p. 8).** Right, with the threshold given. It is also needed that each term with `m` fixed tends to `0`, so that the whole sum tends to `0`; that every term is at most `C m^{1/2} q^m` is not enough for a sum `≤ 1/2`.
9. **Introduction, "nontrivial result only in the range `log n > m`" (p. 2).** This depends on `C`: (1) is better than (3) only if, approximately, `m < log n/(2 log C)`. With the constant of the proof, `C = eκ(1+o(1))`, this is `m < log n/(2 + 2 log κ)`, the threshold of Section 5.
10. **The unconditional basis constant (p. 2)** "is larger than `S(m,n)` by a factor not exceeding 2": with complex scalars `|ε_α| ≤ 1` in its definition, the two constants are equal (`sidonConst_eq_unconditionalConst`).
11. **Superfluous hypotheses.** `m < n` in Lemma 3; `m > 1` in Lemma 2 and in Theorem 1 (`n > m²` is enough).
12. **Notation and misprints.** "pairwise disjoint" indices for "pairwise distinct" (p. 5; right on p. 6); `|β| = m` under a sum over the `m`-tuples `β` (p. 3); in the proof of Lemma 1, `t_1, t_2, …` are the coordinates of a point of `Q`, and `t¹, t², …` are points of `Q`; `r` for `r_m` at the end of the proof of Lemma 1; "J. C. Díaz. D. García" in the reference [6].
13. **Formula (6) (p. 3).** The points `z⁽ʲ⁾` are in the polydisc, which is not said; `m_j = 0` is allowed, with `0⁰ = 1`.
14. **The value of `γ` (pp. 3, 8).** The paper says that a value larger than `0.2` can be obtained. The explicit estimate that Lemmas 2 and 3 give, with (3) and `S(1,n) = 1` give `γ = 0.21` for all `n` (`bohrRadius_ge_mul_sqrt`); numerically, `0.23` would still be possible.

## 2. Changes with respect to the paper
- **Polynomials** are `MvPolynomial (Fin n) ℂ`; `‖P‖_∞` is the supremum on the open polydisc. The symmetric form of `P` is given by its coefficients `b_β = c_α/h(β)`; the polarization formula (5) is a theorem.
- **Theorem 3** is quoted in the paper. It is proved here with the logarithmic Sobolev inequality of Gross on the discrete cube, which gives exactly `e^m` for complex coefficients. (The inequality `‖X‖_4 ≤ 3^{m/2}‖X‖_2` and Hölder's inequality give only `3^m`.)
- **The value of `κ`**: the raw product needs the primes up to about 2000 for the digits `2.209`; the quotients of `sinc(π/p)` by `(1-p⁻²)^{π²/6}` are `1 + O(p⁻⁴)`, and the product of the latter is known.
- **(2)** is quoted in the paper from the literature; here it is deduced from (1) and (3).
- **Harris's inequality, Wiener's lemma, (4), `K_1 = 1/3`** and the random polynomials (in place of the theorem of Salem and Zygmund) come from the formalization of MR2811605.
- **`γ > 0.2`**: the paper only says that it is possible. Here `K_n ≥ 0.21 (log n/n)^{1/2}` for all `n ≥ 1` is proved.

## 3. Simplifications
- Theorems 1 and 2, with better constants, follow from the Bohnenblust–Hille inequality of MR2811605 (Corollary 1 and Theorem 2 there). They are not used here.
