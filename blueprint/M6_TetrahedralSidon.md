# M6: Lemma 3 (`SidonConstant/TetrahedralSidon.lean`)
If `m = 0`: the form is the constant `P`, `|||T(B)|||₁ = |c_0| ≤ ‖P‖_∞`. If `n = 0` and `m > 0` the sum is empty. Let `m = k + 1`, `n ≥ 1`; `b_β = polarCoeff P β` is symmetric.

1. Split `β = (i, γ)` with `β = Fin.cons i γ` (`Fin.consEquiv` and `Equiv.sum_comp`). `β` is injective iff `γ` is injective with values `≠ i`. For fixed `i`, the injective `γ : Fin k → {j ≠ i}` are grouped by their image `s`, a set of `k` elements of `{j ≠ i}`; each `s` has `k!` of them, and `b_{(i, γ)}` depends only on `s` by symmetry: write `y_i(s) = k! b_{(i, γ)}` for any enumeration `γ` of `s` and `y_i(s) = 0` if `i ∈ s` or `|s| ≠ k`. So `|||T(B)|||₁ = ∑_i ∑_{|s| = k} |y_i(s)|`, and
   `chaos k y_i ε = ∑_{γ : (i,γ) injective} b_{(i,γ)} ∏_l ε_{γ_l}` for every `ε`.
   Convenient: `y_i(s) = ∑_{γ injective, image = s, (i,γ) injective} b_{(i,γ)}`; then the second formula is immediate, and the first one uses symmetry (all the terms are equal, so the norm of the sum is the sum of the norms).
2. Cauchy–Schwarz over the `binom(n-1, k)` sets `s` that do not contain `i`: `∑_s |y_i(s)| ≤ binom(n-1, k)^{1/2} (∑_s |y_i(s)|²)^{1/2}`.
3. `∑_s |y_i(s)|² = 𝔼_ε |chaos k y_i ε|²` (orthogonality) and Theorem 3 (`hypercontractivity_cube`): `(∑_s |y_i(s)|²)^{1/2} ≤ e^k 𝔼_ε |chaos k y_i ε|`. The orthogonality is needed also in M5: make it public there (`expect_norm_chaos_sq`) if it is convenient.
4. Sum over `i`: `∑_i 𝔼_ε |…| = 𝔼_ε ∑_i |…| ≤ max_ε ∑_i |chaos k y_i ε|`. For fixed `ε ∈ {±1}^n` let `λ_i` be of modulus `≤ 1` with `λ_i chaos k y_i ε = |chaos k y_i ε|` (`λ_i = conj/|·|`, and `0` if the value is `0`; the paper has `0/0` there). Then `∑_i |…| = T(B)(λ, ε, …, ε)`, the form of `T(P)` (`polarCoeff_tetrahedralPart`) with first argument `λ` and the others `ε`.
5. Harris, `norm_polarForm_update_le` for `T(P)`: `≤ (1 + 1/(m-1))^{m-1} ‖T(P)‖_∞ ≤ e ‖T(P)‖_∞` (`Real.one_add_inv_pow_le_exp`; for `m = 1` the factor is `1`).
6. Lemma 1. Total: `e^k · e · κ^m = (eκ)^m`.
The bound that the proof gives is `e^{m-1}(m/(m-1))^{m-1} κ^m binom(n-1, m-1)^{1/2}`; the stated one is enough for all later uses.

## Implementation notes
* `y_i(s)` is `groupedCoeff`, the sum of `b_{(i, γ)}` over the injective `γ` with image `s` (the
  "convenient" form of step 1); neither `k!` nor the condition that `(i, γ)` is injective appears,
  since `T(B)` vanishes elsewhere.
* Step 4: no maximum over `ε` is taken; the bound holds for every `ε` and is averaged.
  `λ_i = conj(X_i)/‖X_i‖`, with `0 / 0 = 0`, gives the value `0` when `X_i = 0`.
* Step 5: the Harris factor is bounded with `Real.add_one_le_exp`
  (`harris_factor_le_exp_one`), also for `m = 1`.
* Only `m = 0` is a separate case (`formCoeffSum_tetrahedral_zero_le`); `n = 0` needs none.
