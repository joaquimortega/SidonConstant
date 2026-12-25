/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SidonConstant.Defs

/-!
# The constant `κ`

The product `∏_p sinc(π / p)` over the prime numbers converges to a positive number, and `κ = (∏_p
sinc(π / p))⁻¹ = 2.209…` (Lemma 1 of J. Ortega-Cerdà, M. Ounaïes and K. Seip, *The Sidon constant
for homogeneous polynomials*, arXiv:0903.1455).

For the numerical value, `sinc(π / p)` is compared with `(1 - p⁻²)^{π²/6}`: the product of the
latter over all primes is `(6/π²)^{π²/6}`, by Euler's product for `ζ(2)`, and the quotients differ
from `1` by `O(p⁻⁴)`, so that a few primes are enough.
-/

open Real

@[expose] public noncomputable section

namespace SidonConstant

/-- `0 < sinc(π / p)` for every prime `p`. -/
theorem sinc_pi_div_prime_pos (p : Nat.Primes) : 0 < sinc (π / (p : ℕ)) := by
  sorry

/-- The product `∏_p sinc(π / p)` converges. -/
theorem multipliable_sinc_pi_div_prime :
    Multipliable fun p : Nat.Primes ↦ sinc (π / (p : ℕ)) := by
  sorry

/-- The infinite product is positive, so that `κ` is a positive number. -/
theorem tprod_sinc_pi_div_prime_pos : 0 < ∏' p : Nat.Primes, sinc (π / (p : ℕ)) := by
  sorry

/-- The partial products are at most `κ`. -/
theorem inv_prod_sinc_le_kappa (s : Finset Nat.Primes) :
    (∏ p ∈ s, sinc (π / (p : ℕ)))⁻¹ ≤ kappa := by
  sorry

/-- `1 ≤ κ`. -/
theorem one_le_kappa : 1 ≤ kappa := by
  sorry

/-- **The value of `κ` in Lemma 1**: `κ = 2.209…`. -/
theorem kappa_bounds : 2.209 < kappa ∧ kappa < 2.210 := by
  sorry

end SidonConstant
