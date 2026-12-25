# M1: polarization (`SidonConstant/Polarization.lean`)
`b_β = polarCoeff P β = c_{[β]}/h(β)`, `[β] = indexExponent β`, `h(β) = classCard β`.

- **`multiForm_single`**: `∏_k (if β' k = β k then 1 else 0)` is `1` for `β' = β` and `0` otherwise.
- **`polarization`**. By `polarForm_diag`, `P(w) = ∑_β b_β ∏_k w_{β k}`. With `w = ∑_i ε_i z⁽ⁱ⁾`, `∏_k w_{β k} = ∑_{g : Fin m → Fin m} ∏_k ε_{g k} z⁽ᵍ ᵏ⁾_{β k}` (`Finset.prod_univ_sum`). So the right side is
  `(2^m m!)⁻¹ ∑_g (∑_ε ∏_i ε_i ∏_k ε_{g k}) B(z ∘ g)`. If `g` is not surjective, some `ε_i` occurs only once in the product, and the change of its sign shows that the inner sum is `0` (or factor the sum over `ε` with `Finset.prod_univ_sum`). If `g` is a permutation, `∏_k ε_{g k} = ∏_i ε_i`, the product is `1` and the inner sum is `2^m`. By `polarForm_comp_perm` each of the `m!` permutations gives `B(z)`.
- **`exists_polarCoeff_eq`**. Take `P = ∑_β monomial (indexExponent β) (b β)`. It is homogeneous (`degree_indexExponent`), and `eval z P = multiForm b (fun _ ↦ z)` by `prod_apply_eq`. The coefficient at `indexExponent β` is `∑_{β' : [β'] = [β]} b β'`; `b` is constant there (`exists_perm_comp_eq_iff` and `hb`) and the number of terms is `classCard β` (`card_fiber`); so `polarCoeff P β = b β`.
- **`supNorm_le_formSupNorm`**. `ciSup_le`: `P(z) = B(z, …, z)`. The supremum on the right is over a bounded set: `‖multiForm b z‖ ≤ ∑ ‖b β‖` on the polydisc.
- **`coeffSum_eq_formCoeffSum`**. `sum_support_eq_sum_index hP (fun α ↦ ‖P.coeff α‖)`, and `‖polarCoeff P β‖ = ‖P.coeff [β]‖ / classCard β`.

## Implementation notes
* `polarization`: if `g` is not surjective, the sign `ε_{i₀}` of a missed index `i₀` is flipped
  (`sum_prod_sign_mul_prod_sign_comp`); the sum over `ε` is not factored.
* `nonempty_polydisc` is used here and in Lemma 1.
