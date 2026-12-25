# M5: Theorem 3 (`SidonConstant/Hypercontractivity.lean`)
Quoted in the paper; proved here. The inequality of Bonami `‖X‖_4 ≤ 3^{m/2} ‖X‖_2` with Hölder gives only `3^m`; the constant `e^m` comes from the logarithmic Sobolev inequality.

1. **Two points.** Fix `b ≥ 0`; by continuity and symmetry take `0 < b ≤ a` (the case `b = 0`: `a² log a²/2 - (a²/2) log(a²/2) = (a²/2) log 2 ≤ a²/2`). Let `D(a) = (a-b)²/2 - LHS`. `D(b) = 0`, `D'(b) = 0`, and `D''(a) = u - 1 - log u ≥ 0` with `u = 2a²/(a²+b²)`. Details: with `s = (a²+b²)/2`, `d/da LHS = a log a² - a log s = a log(a²/s)`, so `D'(a) = (a - b) - a log(a²/s)`, and `D''(a) = 1 - log(a²/s) - 2 + a²/s = u - 1 - log u`. So `D ≥ 0` for `a ≥ b`.
2. **Cube**, induction on `n`. `n = 0`: both sides are `0`. Step: `ε = (δ, η)` (`Fin.consEquiv`/`Fin.cons`), `f_δ(η) = f(δ, η)`, `h(δ) = (𝔼_η f_δ²)^{1/2}`. Then
   `Ent(f²) = 𝔼_δ Ent_η(f_δ²) + Ent_δ(h²)`. The first term is `≤ 𝔼_δ (1/2) ∑_i 𝔼_η |f_δ(η) - f_δ(η^{(i)})|²` (induction hypothesis), the coordinates `i ≥ 1`. The second is `≤ (h(1) - h(-1))²/2` (step 1), and `|h(1) - h(-1)| ≤ (𝔼_η |f_1 - f_{-1}|²)^{1/2}` (triangle inequality in `ℓ²`); this is the coordinate `0`: `(1/2) 𝔼_{δ,η} |f(δ,η) - f(-δ,η)|² = (1/2) 𝔼_η |f_1 - f_{-1}|²`.
3. **Chaos on the cube.** `X(ε) = ∑_{|s| = m} x_s ε^s`, `ε^s = ∏_{i ∈ s} ε_i`. Orthogonality: `𝔼 ε^s ε^t = δ_{st}`, so `𝔼|∑ y_s ε^s|² = ∑ |y_s|²`. `X(ε) - X(ε^{(i)}) = 2 ∑_{s ∋ i} x_s ε^s`, so `∑_i 𝔼|X(ε) - X(ε^{(i)})|² = 4 ∑_i ∑_{s ∋ i} |x_s|² = 4m 𝔼|X|²`.
   With `f = |X|` and `||z| - |w|| ≤ |z - w|`: `Ent(|X|²) ≤ 2m 𝔼|X|²`.
4. **End.** Let `A = 𝔼|X|² > 0` (if `A = 0` there is nothing to prove) and `a = 𝔼|X| > 0`. `log t ≤ t - 1` with `t = A/(a|X|)` at the points where `X ≠ 0`, multiplied by `|X|²`: `|X|² log(A/a) - (1/2)|X|² log|X|² ≤ A|X|/a - |X|²` (also if `X = 0`). Take averages: `A log(A/a) - (1/2) 𝔼|X|² log|X|² ≤ 0`. By 3, `𝔼|X|² log|X|² ≤ 2mA + A log A`. So `log(A/a) ≤ m + (1/2) log A`, that is `A^{1/2} ≤ e^m a`.
5. **Random variables.** The law of `ω ↦ (ε_i(ω))_i` is the product of the laws (`iIndepFun_iff_map_fun_eq_pi_map`), each law is `(δ_1 + δ_{-1})/2` (from `h1`, `h2`, total mass one), so `∫ F(ε(ω)) dμ = 𝔼_{ε : ι → {±1}} F(ε)`. Another way: `ε_i = ±1` a.s.; split `Ω` into the `2^n` events `{ε = δ}`, each of probability `2^{-n}` by independence. A finite `ι` is replaced by `Fin n` through `Fintype.equivFin`.

## Implementation notes
* Step 1: the reduction to `a, b ≥ 0` is by `| |a| - |b| | ≤ |a - b|`, not by continuity. `D ≥ 0` and `D' ≥ 0` use one lemma: a function that vanishes at `b` and has a nonnegative derivative on `[b, ∞)` is nonnegative there.
* Step 2: the triangle inequality in `ℓ²` is used in the form of Cauchy-Schwarz, `𝔼 f_1 f_{-1} ≤ h(1) h(-1)`.
* Step 4 is a statement about any nonnegative function `f` on a finite set with `Ent(f²) ≤ 2m 𝔼f²` (`sqrt_expect_sq_le_of_entropy_le`).
* Step 5: the second way (splitting into the events `{ε = δ}`); the law of the vector of signs is not computed.
* `expect_norm_chaos_sq` (orthogonality of the chaos) is public because it is used in M6.

