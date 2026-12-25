# Review rv2: `SidonEstimate`, `BohrLower`, `Gamma` (M7, M8, M9), coverage, notebook, vendored rule

Read: the PDF in full, `Defs.lean`, the vendored statements, all modules and M1–M9. Numbers: independent python scripts. Lean: `scratch/P1.lean`
(compiles; proofs listed at the end), `scratch/Deps.lean`, `scratch/Deps2.lean` (transitive dependencies of the vendored theorems).

## Verdicts
| Part | Verdict |
|---|---|
| M7 `SidonEstimate.lean` | all four statements true and faithful; **drop `hm` in `sidonConst_le_explicit`** (finding 2); accept after that |
| M8 `BohrLower.lean` | all six statements true and faithful; written proofs correct, one small gap (6); accept with minor changes |
| M9 `Gamma.lean` | both statements true; every range of the table gives a total `< 1/2`; some entries must be relaxed (7); accept with minor changes |
| Coverage (`challenge.json`) | complete for numbered results; replace `BohnenblustHille.sidonConst_one` (1); two cheap additions proposed (9) |
| `NOTEBOOK.md`, `fixed/` | all claimed errors are real, all numbers and pages right; small additions (10–12) |
| Vendored rule | **violated by the present plan through `sidonConst_one`** (finding 1) |

No blocker. Two majors: 1 and 2.

## Findings
**1. MAJOR — `BohnenblustHille.sidonConst_one` is proved with the Bohnenblust–Hille inequality.** (README rule, GUIDE_impl, VENDORED.md, M7, M8, M9, `challenge.json`)
Chain found in the compiled files: `sidonConst_one` → `sidonConst_le_of_one_le` → `coeffSum_le_of_card_le` → `BohnenblustHille.bohnenblustHille`. M7, M8 and M9 tell the implementer to use
`S(1,n) = 1`, it is a main theorem of the challenge, VENDORED.md lists it as used, and no document forbids it. Then `theorem2`, `formula2`, `sidonConst_two_sided` and `bohrRadius_ge_mul_sqrt` would depend on
`bohnenblustHille`, and the sentence of VENDORED.md ("**not** used in the proofs of this paper") would be false. (The case `m = 1` is trivial, so there is no mathematical circle, but the rule is broken.)
Fix:
 - add to the project `SidonConstant.sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1` with the direct proof below (it compiles), and put it in `challenge.json`/`config.json` in place of the vendored one;
 - add `BohnenblustHille.sidonConst_one` to the forbidden names (README, GUIDE_impl, the script `Forb.lean`), and also the private lemmas of `BohrRadiusLower.lean` that an implementer may copy
   because M8 refers to that file as a pattern: `sidonConst_le_mul_sqrt_choose_div`, `pow_mul_sidonConst_le_of_sq`, `pow_mul_sidonConst_le`, `pow_mul_sidonConst_le_of_two_le`, `tendsto_pow_mul_sidonConst_zero`
   (`sidonConst_le_mul_sqrt_choose_div` uses `corollary1` and `sidonConst_one`; the others use it);
 - VENDORED.md: remove `S(1, n) = 1` from the row of `MainTheorem.lean`; `Forb.lean` should start from every name of `challenge.json`, not only from `SidonConstant.*`;
 - README omits `formula10`, which GUIDE_impl has. Make the two lists equal.
 - Suggestion: `open BohnenblustHille hiding bohnenblustHille theorem1 theorem2 corollary1 formula10 sidonConst_one …` in `SidonEstimate`, `BohrLower`, `Gamma` (`hiding` accepts only names that exist in the imported files; not tested). With the plain `open`, an unqualified `theorem2` or
   `eventually_mul_sqrt_le_bohrRadius` written *before* the new declaration silently means the forbidden one.

Scan of all the public theorems of the namespace `BohnenblustHille`: apart from the forbidden ones, only `sidonConst_one` depends on `bohnenblustHille`. The 11 files are identical to those of commit `df1fa6f` of MR2811605 (compared).
In particular, free of `bohnenblustHille`: `isLeast_sidonConst`, `one_le_sidonConst`, `sidonConst_eq_unconditionalConst`, `wiener`, `le_bohrRadius_of_tsum_le`, `isGreatest_bohrRadius`, `bohrRadius_one`,
`one_third_mul_sqrt_le_bohrRadius`, `bohrRadius_le_two_mul_sqrt`, `exists_signs_supNorm_le`, `exists_unimodular_supNorm_le`, `exists_rpow_le_pow_mul_sidonConst`, `div_pow_le_choose`, `choose_le_add_pow_div`, `log_pow_div_factorial_le`.

```lean
theorem sidonConst_one {n : ℕ} (hn : 1 ≤ n) : sidonConst 1 n = 1 := by
  refine le_antisymm ((isLeast_sidonConst 1 n).2 ⟨zero_le_one, fun P hP ↦ ?_⟩)
    (one_le_sidonConst hn 1)
  rw [one_mul]
  -- evaluate at `z_i = conj c_i / |c_i|`
  let z : Fin n → ℂ := fun i ↦
    (starRingEnd ℂ) (P.coeff (Finsupp.single i 1)) / ‖P.coeff (Finsupp.single i 1)‖
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i ↦ by
    simp only [z, norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj]
    exact div_self_le_one _
  refine le_trans ?_ (norm_eval_le_supNorm P hz)
  have h : eval z P = (coeffSum P : ℂ) := by
    rw [eval_eq, coeffSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hd : α.degree = 1 := by
      have := hP (mem_support_iff.1 hα)
      rw [Finsupp.degree_eq_weight_one]; exact this
    obtain ⟨i, rfl⟩ : ∃ i, α = Finsupp.single i 1 := by
      have := (Finsupp.sum_eq_one_iff α).1 hd
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    have h0 : (‖P.coeff (Finsupp.single i 1)‖ : ℂ) ≠ 0 := by simpa using hα
    rw [Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
      Finsupp.single_eq_same, pow_one]
    simp only [z]
    rw [← mul_div_assoc, Complex.mul_conj', sq, mul_div_assoc, div_self h0, mul_one]
  rw [h, Complex.norm_real]
  exact le_abs_self _
```

**2. MAJOR — `sidonConst_le_explicit`: `hm : 1 < m` is unnecessary.** Lemmas 2 and 3 are stated in Lean without `m > 1`, so the written proof never uses `hm`: the linter complains and GUIDE_impl tells the implementer to stop.
The statement is true for `m = 0` (`S(0,n) = 1 ≤ 1·1`) and `m = 1` (`1 ≤ eκ + (2e)^{1/2}`). Fix: `theorem sidonConst_le_explicit {m n : ℕ} (hn : m ^ 2 < n) : …` (proved in scratch from the lemmas of M3, M4, M6). After the changes of 1, 2, 4, 5 regenerate `SidonConstantChallenge.lean`.
It also gives the case `m = 1`, `n ≥ 2` of the upper estimates in `formula2`, `sidonConst_two_sided` and `theorem2`, so `S(1,n) = 1` is really needed only in M9.

**3. minor — `theorem1`.** Faithful with `1 < m → m ^ 2 < n`. It is true, with the same proof and `C = eκ + 2e`, for all `m ^ 2 < n` (proved in scratch). The printed form may stay; no linter sees the unused hypothesis.

**4. minor — unnecessary hypotheses in M8.** Proved in scratch without them:
 - `log_pow_div_le_factorial`: `hn` (for `n = 0` both `log 0` and `x/0` are `0`; `Real.log_natCast_nonneg`). Fix: `theorem log_pow_div_le_factorial (n m : ℕ) : …`.
 - `sqrt_choose_le`: `hm` and `hn` (`m = 0`: `1 ≤ 1`; `n = 0`, `m ≥ 1`: `0 ≤ …`). Fix: `theorem sqrt_choose_le (m n : ℕ) : …`.
 - Needed: `hn` in `sq_lt_of_lt_log` (false for `m = n = 0`) and `1 ≤ m` in `formula2` (false for `m = 0`, `n ≥ 2`: `S = 1 > n^{-1/2}`).
 - `sidonConst_two_sided` is true also for `m = 0` and for `n = 0` (`S(0,n) = 1`, proved in scratch; `binom(m-1, m) = 0` for `m ≥ 1`), so `1 ≤ m → 1 ≤ n →` can be removed. Optional.
 - `theorem2`, `bohrRadius_ge_mul_sqrt`: true for `n = 0` only by junk values (`K_0 = sSup` of an unbounded set `= 0`); keep `1 ≤ n`.

**5. minor — name.** `sq_lt_of_lt_log` has the hypothesis `≤`: `sq_lt_of_le_log`.

**6. minor — M8, `eventually_mul_sqrt_le_bohrRadius`.** The chain for `m ≤ θL` is right. Checked by hand and numerically (`L ≤ 8000`, several `c`, `q`): `x + θx log(1/x) ≤ 1`, `(eκ)^m + (2me)^{1/2} ≤ 4(eκ)^m` (true ratio `≤ 1.45` even with `κ = 1`),
`t_m ≤ 4 m^{1/2} q^m`; `c²e/θ < q²` is equivalent to the hypothesis on `c`. To correct in the text:
 - the cases are `m > θL` and `2 ≤ m ≤ θL`; the case `m = 1 ≤ θL` is missing. With finding 2 it is included in the second case (`(eκ) + (2e)^{1/2} ≤ 4eκ`, and `1² < n`); write `1 ≤ m ≤ θL`;
 - the fragment "`r^m S(m,n) ≤ 2C₀^{…}`; precisely" should be deleted;
 - the vendored pattern of the limit of each term uses formula (7) and `sidonConst_one` of MR2811605 (finding 1): say that `SidonConstant.formula2` replaces them.
 The other proofs of M8 are complete; `theorem2` was formalized literally in scratch.

**7. minor — M9, the table.** Recomputed with `u` at the right end, `n` at the left end. The infinite sums (T) are as printed, but the text proposes a geometric series, first term/(1 − first quotient), which is larger:

| Row | exact (T) sum | geometric from the first term | one term, then geometric | total (geometric / one term first) | printed total |
|---|---|---|---|---|---|
| A1 | 0.2763 | 0.2788 | 0.2770 | 0.4068 / 0.4050 | 0.41 ok |
| A2 | 0.3731 | 0.3836 | 0.3751 | 0.4296 / 0.4211 | 0.42 **too small**: write 0.43 |
| B1 | 0.4451 | 0.4605 | 0.4481 | 0.4725 / 0.4601 | 0.46 **too small**: write 0.48 |
| B2 | 0.3160 | 0.3267 | 0.3185 | 0.4887 / 0.4805 | 0.49 ok; (T) `< 0.32` needs one term first, or write 0.33 |
| B3 | 0.3300 | 0.3434 | 0.3337 | 0.4444 / 0.4347 | 0.45 ok; (T) `< 0.34` needs one term first, or write 0.35 |
| B4 | 0.2256 | 0.2340 | 0.2283 | 0.334 / 0.328 | 0.35 ok |

 All totals are `< 1/2`; the tightest is B2 (margin 0.011). Terms by (E): B2 `m = 2`: 0.1546 (`< 0.155`, tight); B3: 0.0914; B4: 0.0363. The terms `t_1` are right in all rows.
 Range C, line by line: `c²·4e = 0.47950` (+ `L/n`) `≤ 0.48`; `0.48^{1/2} = 0.69282`; `0.693⁹/0.307 = 0.1201`; `(2me)^{1/2}/6.01^m ≤ 0.0913`; `1.11² = 1.2321`; `c²·6.01² = 1.59290`; `4·1.593·e = 17.3209`; `log(17.33)/4 = 0.71311`; the value at `L = 34` is `0.2135`; the function decreases for `L ≥ 10.5`. All right.
 The proof gives a total of `0.12 + 0.214 + 0.001 < 0.36`, not "`< 0.2`" as in the table (the true value at `L = 34` is `0.024`). Fix the entry: `< 0.36`.
 To add to the text: (a) `L^{m/2} e^{-L/2}` decreases for `L ≥ m`, and `D/n^m` decreases in `n` (used in each row); (b) rational bounds: `e^8 > 2980`, `e^{9.3} > 10930` (`10900` is not enough for the entry `0.155` of B2), `e^{14} > 1.2·10^6`, `e^{22} > 3.5·10^9` are enough; (c) `le_bohrRadius_of_tsum_le` needs `Summable`, by the
 geometric comparison; (d) M9 depends also on M2 (`kappa_bounds`: `eκ < 2.7183·2.210 = 6.00744`), missing in the README table; (e) `scratch/num2.py` is not in the repository; I get the maximum `0.3823` at `n = 3102` (text: `0.381`).
 Remark: with (T), (E) and `S(1,n) = 1` the largest constant for all `n` is about `0.2344`, so `0.21` is a comfortable choice and `0.23` would be possible.

**8. minor — M7.** The proofs are right. Checked: `D ≥ n^m/m!`, `D^{1/2} ≥ (n/m)^{1/2} A(m,n)`, `D ≤ (8e)^m n^{m-1}` for `1 ≤ n ≤ m²`; `c = 6` is enough for the lower estimates (`2(2m² log 35m)^{1/2} ≤ 5.34^m`); `(2me)^{1/2} ≤ (2e)^m`. `exists_unimodular_supNorm_le` is private and does not use the Bohnenblust–Hille inequality.

## Coverage of the paper
Covered in the challenge: Theorem 1, Theorem 2, Theorem 3, Lemmas 1–4, formulas (1)–(7), `S(1,n) = 1`, unconditional basis constant (equality, stronger than the factor 2), optimality up to `c^m`, `K_1 = 1/3`, `b(n)` with `0.21 ≤ b ≤ 2`, the asymptotic estimate, `γ > 0.2`,
`κ = 2.209…`, the number of non-tetrahedral monomials, all of Section 2 (coefficients `b_β`, symmetric form ↔ polynomial, `‖P‖ ≤ ‖B‖`, `|||P|||₁ = |||B|||₁`), `|||P|||₁ = |||R(P)|||₁ + |||T(P)|||₁`, the form of `T(P)`. The bounds of [6], `S(m,n) ≍_m n^{(m-1)/2}`: `formula2` and `exists_rpow_le_pow_mul_sidonConst`.

**9. minor — not in the challenge.**
 - `log_pow_div_le_factorial` (the displayed estimate `(log n)^m/n ≤ m!`, p. 8): a precise claim, already in the module. **Add.**
 - `sqrt_choose_le` (the content of (9) → (10)): **add**, it costs nothing. (8) and (11) are steps of proofs: not needed.
 - Properties (i)–(iii) of `r_m` (`integral_averagingFun`, `integral_averagingFun_pow`, `norm_averagingFun_le`): precise claims in the proof of Lemma 1, stated in M3. Optional.
 - `K_n ≥ c (log n/(n log log n))^{1/2}` (Defant–Frerick): quoted, history; follows from Theorem 2 for `n ≥ 3`. Do not add. Queffélec's inequality is the Bohnenblust–Hille inequality: do not add.
 - "nontrivial only if `log n > m`": imprecise claim, discussed in NOTEBOOK 9. Do not add.
 The statements of the three modules in `SidonConstantChallenge.lean` are the same as in the modules.

## NOTEBOOK.md, item by item
1 right (three times, p. 5; I checked numerically that the first line of the display and the final bound are true also with the printed `n+m+1`, `m ≤ 25`: a harmless misprint; worth a phrase). 2 right: `(1-m/n)^m ≥ e^{-m²/n}` is false; the printed second line and the last inequality are true (`2 sinh x ≤ 2ex` on `[0,1]`); so it is a gap in the justification, as the item says; `e^x - 1 + x ≤ ex` on `[0,1]` right.
3 right (p. 2). 4 right (pp. 7–8). 5 right. 6 right (`max (log n)²/n = 4/e² = 0.5413`). 7 right. 8 right. 9 right: with `C = eκ` the change is at `m = 5, 10, 21, 43, 88` for `log n = 20, 40, 80, 160, 320`, and `θ log n = 5.6, 11.2, 22.3, 44.6, 89.3`. 10 right (p. 2; `n ≥ 1`). 11 right. 12 right (p. 5, p. 6, p. 3, p. 5). All pages and formula numbers agree with the PDF.
Section 2: right (`3^m` from Hölder; the product over the primes up to 2000 is `2.20901`). Section 3: right.

**10. minor — missed in the notebook (item 12).** (a) (6) needs `z⁽ʲ⁾ ∈ 𝔻ⁿ`, which is not said, and the convention `0⁰ = 1`, since `m_j = 0` is allowed (p. 3). (b) Reference [6]: "J. C. Díaz. D. García" has a full stop in place of a comma. (c) Item 11: `m > 1` in Theorem 1 is also superfluous (finding 3).

**11. minor — `fixed/CHANGES.md`, entry 17** ("The value of gamma") has no item number ("**.**"), because `rep("", …)`: `γ = 0.21` is not in section 1 of the notebook. Add an item 13 (the value of `γ`, `bohrRadius_ge_mul_sqrt`) or refer to section 2.

**12. minor — `fixed/`.** The 17 changes agree with the notebook and are mathematically right; the clean and the red TeX agree (compared by a program; only the footnote on the colours differs). Add 10 (a), (b). One overfull line (22pt, at lines 544–545 of the TeX file).

## Lean proofs in `scratch/P1.lean` (not in the repository)
Without `sorry` (`propext, Classical.choice, Quot.sound`): `rv_sidonConst_one`, `rv_sidonConst_zero` (`S(0,n) = 1`, all `n`), `rv_log_pow`, `rv_sq_lt`, `rv_sqrt_choose`.
From the statements of the other modules (`sorryAx` only through them): `rv_explicit` (no `hm`), `rv_theorem1`, `rv_theorem2` (the written proof), `rv_tendsto` (from `eventually_mul_sqrt_le_bohrRadius`), `rv_exists_b` (from `bohrRadius_ge_mul_sqrt`).
The file can be used by the implementers of M7–M9: `/data/lean/papers-lean/wt-SidonConstant/rv2/scratch/P1.lean`.
