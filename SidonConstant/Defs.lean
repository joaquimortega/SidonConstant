/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# The Sidon constant for homogeneous polynomials: definitions

Definitions of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant for homogeneous
polynomials*, arXiv:0903.1455.

The norms `‖P‖_∞` (`BohnenblustHille.supNorm`) and `|||P|||₁` (`BohnenblustHille.coeffSum`), the
Sidon constant `S(m, n)` (`BohnenblustHille.sidonConst`), the Bohr radius `K_n`
(`BohnenblustHille.bohrRadius`) and the symmetric multilinear form of a homogeneous polynomial
(`BohnenblustHille.polarForm`) come from the formalization of MR2811605. Here are the norms of
multilinear forms, the tetrahedral part, the constant `κ` and the Rademacher chaos.
-/

open MvPolynomial BohnenblustHille

@[expose] public noncomputable section

namespace SidonConstant

section Multilinear

variable {σ : Type*} [Fintype σ] {m : ℕ}

/-- The `m`-linear form `B(z⁽¹⁾, …, z⁽ᵐ⁾) = ∑_β b_β z⁽¹⁾_{β_1} ⋯ z⁽ᵐ⁾_{β_m}` with coefficients
`b_β`. -/
def multiForm (b : (Fin m → σ) → ℂ) (z : Fin m → σ → ℂ) : ℂ := ∑ β, b β * ∏ k, z k (β k)

/-- The norm `‖B‖_∞ = sup_{𝔻ⁿ × ⋯ × 𝔻ⁿ} |B(z⁽¹⁾, …, z⁽ᵐ⁾)|`. -/
def formSupNorm (b : (Fin m → σ) → ℂ) : ℝ :=
  ⨆ z : Fin m → polydisc σ, ‖multiForm b fun k ↦ (z k : σ → ℂ)‖

/-- The norm `|||B|||₁ = ∑_β |b_β|`. -/
def formCoeffSum (b : (Fin m → σ) → ℂ) : ℝ := ∑ β, ‖b β‖

/-- The coefficients of `T(B)`: those `b_β` for which the indices `β_1, …, β_m` are pairwise
distinct, that is, `β ∈ F`. -/
def formTetrahedral (b : (Fin m → σ) → ℂ) : (Fin m → σ) → ℂ :=
  Set.indicator {β | Function.Injective β} b

end Multilinear

section Tetrahedral

variable {σ : Type*}

/-- The tetrahedral part `T(P) = ∑_{α ∈ E} c_α z^α` of `P`: the monomials without a power of degree
`2` or higher in any of the variables. -/
def tetrahedralPart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ α ∈ P.support with ∀ i ∈ α.support, α i ≤ 1, monomial α (P.coeff α)

/-- The remainder `R(P) = P - T(P)`. -/
def remainderPart (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := P - tetrahedralPart P

/-- The constant `κ = (∏_p sinc(π / p))⁻¹` of Lemma 1; the product is over the prime numbers. -/
def kappa : ℝ := (∏' p : Nat.Primes, Real.sinc (Real.pi / (p : ℕ)))⁻¹

end Tetrahedral

section Chaos

variable {ι : Type*} [Fintype ι]

/-- The homogeneous chaos of order `m`, `∑_{i_1 < ⋯ < i_m} x_{i_1, …, i_m} ε_{i_1} ⋯ ε_{i_m}`. The
coefficients are indexed by the sets `{i_1, …, i_m}` with `m` elements. -/
def chaos (m : ℕ) (x : Finset ι → ℂ) (ε : ι → ℝ) : ℂ :=
  ∑ s ∈ Finset.univ.powersetCard m, x s * ∏ i ∈ s, (ε i : ℂ)

end Chaos

end SidonConstant
