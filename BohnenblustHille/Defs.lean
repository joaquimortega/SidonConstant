/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The Bohnenblust–Hille inequality for homogeneous polynomials: definitions

Definitions of A. Defant, L. Frerick, J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The
Bohnenblust–Hille inequality for homogeneous polynomials is hypercontractive*, Ann. of Math. (2)
**174** (2011), 485–497.

A polynomial `∑ a_α z^α` on `ℂⁿ` is `P : MvPolynomial (Fin n) ℂ`, with `a_α = P.coeff α`; it is
`m`-homogeneous if `P.IsHomogeneous m`. Most results are stated for a finite set `σ` of variables.
-/

open Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

section Polynomials

variable {σ : Type*}

/-- The open unit polydisc `𝔻ⁿ`. -/
def polydisc (σ : Type*) : Set (σ → ℂ) := {z | ∀ i, ‖z i‖ < 1}

/-- The norm `‖P‖_∞ = sup_{z ∈ 𝔻ⁿ} |P(z)|`. -/
def supNorm (P : MvPolynomial σ ℂ) : ℝ := ⨆ z : polydisc σ, ‖MvPolynomial.eval (z : σ → ℂ) P‖

/-- The norm `|||P|||₁ = ∑ |a_α|`. -/
def coeffSum (P : MvPolynomial σ ℂ) : ℝ := ∑ α ∈ P.support, ‖P.coeff α‖

/-- The Sidon constant `S(m, n)`: the smallest `C` such that `|||P|||₁ ≤ C ‖P‖_∞` for every
`m`-homogeneous polynomial `P` in `n` variables. -/
def sidonConst (m n : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
    coeffSum P ≤ C * supNorm P}

/-- The unconditional basis constant of the monomials of degree `m` in `H^∞(𝔻ⁿ)`: the best constant
`C ≥ 1` such that `‖∑ ε_α a_α z^α‖_∞ ≤ C ‖∑ a_α z^α‖_∞` for all scalars `|ε_α| ≤ 1`. -/
def unconditionalConst (m n : ℕ) : ℝ :=
  sInf {C : ℝ | 1 ≤ C ∧ ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
    ∀ ε : (Fin n →₀ ℕ) → ℂ, (∀ α, ‖ε α‖ ≤ 1) →
      supNorm (∑ α ∈ P.support, MvPolynomial.monomial α (ε α * P.coeff α)) ≤ C * supNorm P}

/-- The `n`-dimensional Bohr radius `K_n`: the largest `r > 0` such that
`sup_{z ∈ r𝔻ⁿ} ∑ |a_α z^α| ≤ sup_{z ∈ 𝔻ⁿ} |∑ a_α z^α|` for all polynomials. -/
def bohrRadius (n : ℕ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∀ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < r) →
    ∑ α ∈ P.support, ‖P.coeff α * ∏ i, z i ^ α i‖ ≤ supNorm P}

/-- The point `(e^{2πi x_j})_j` of the torus `𝕋ⁿ` with angles `x_j ∈ ℝ/ℤ`. The volume of
`UnitAddTorus σ = σ → ℝ/ℤ` is the normalized Lebesgue measure `μⁿ`. -/
def torusPoint (x : UnitAddTorus σ) : σ → ℂ := fun i ↦ ((x i).toCircle : ℂ)

end Polynomials

section Multilinear

variable {σ : Type*} {m : ℕ}

/-- The exponent of the monomial `z_{i_1} ⋯ z_{i_m}` of the index `i = (i_1, …, i_m)`. -/
def indexExponent (i : Fin m → σ) : σ →₀ ℕ := ∑ k, Finsupp.single (i k) 1

/-- The number `|i|` of different indices obtained from `i` by permutations. -/
def classCard (i : Fin m → σ) : ℕ :=
  Nat.card {j : Fin m → σ // ∃ τ : Equiv.Perm (Fin m), i ∘ τ = j}

/-- The coefficients `b_i = c_{[i]} / |i|` of the symmetric `m`-linear form associated with an
`m`-homogeneous polynomial `P`. -/
def polarCoeff (P : MvPolynomial σ ℂ) (i : Fin m → σ) : ℂ :=
  P.coeff (indexExponent i) / classCard i

/-- The symmetric `m`-linear form `B(z⁽¹⁾, …, z⁽ᵐ⁾) = ∑ b_i z⁽¹⁾_{i_1} ⋯ z⁽ᵐ⁾_{i_m}` associated with
an `m`-homogeneous polynomial `P`. -/
def polarForm [Fintype σ] (P : MvPolynomial σ ℂ) (z : Fin m → σ → ℂ) : ℂ :=
  ∑ i : Fin m → σ, polarCoeff P i * ∏ k, z k (i k)

end Multilinear

section Dirichlet

/-- The partial sum `∑_{n ≤ N} a_n n^{-s}`, a Dirichlet polynomial. -/
def dirichletPoly (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)

/-- The norm `‖Q‖_∞ = sup_{t ∈ ℝ} |Q(it)|` of a Dirichlet polynomial. -/
def dirichletSup (a : ℕ → ℂ) (N : ℕ) : ℝ := ⨆ t : ℝ, ‖dirichletPoly a N (t * Complex.I)‖

/-- The Sidon constant `S(N)` of `{log n : n ≤ N}`: the smallest `C` such that
`∑_{n ≤ N} |a_n| ≤ C ‖∑_{n ≤ N} a_n n^{-s}‖_∞`. -/
def dirichletSidon (N : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ a : ℕ → ℂ, ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ C * dirichletSup a N}

/-- The function `√(log x log log x)` of Theorem 3. For `1 ≤ x ≤ e`, in particular for
`x = 1, 2`, the product is not positive and the value is `0`. -/
def logScale (x : ℝ) : ℝ := √(Real.log x * Real.log (Real.log x))

/-- `f = ∑ a_n n^{-s}` belongs to `ℋ^∞`: `f` is holomorphic and bounded in the half-plane
`Re s > 0`, and it is represented by the Dirichlet series in some half-plane. -/
structure IsHardyDirichlet (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  /-- `f` is holomorphic in the right half-plane. -/
  differentiableOn : DifferentiableOn ℂ f {s | 0 < s.re}
  /-- `f` is bounded in the right half-plane. -/
  bounded : ∃ M : ℝ, ∀ s : ℂ, 0 < s.re → ‖f s‖ ≤ M
  /-- The Dirichlet series converges to `f` in some half-plane. -/
  tendsto : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
    Tendsto (fun N ↦ dirichletPoly a N s) atTop (𝓝 (f s))

/-- The norm `sup_{Re s > 0} |f(s)|`. -/
def halfPlaneSup (f : ℂ → ℂ) : ℝ := ⨆ s : {s : ℂ // 0 < s.re}, ‖f s‖

end Dirichlet

end BohnenblustHille
