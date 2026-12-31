import AmicableBoundedOmega.Counting
import OAI.NumberTheory.Vojta.Geometry.TruncatedBound
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-!
# Main theorem

For every `K` there are only finitely many amicable pairs `(m, n)` with `m` odd, `n` even and
at most `K` distinct primes dividing `mn`. The exponents are unrestricted.

`OppositeParity.finite_of_specs` proves this from three statements of OpenAI's
(`HeightSpec`, `ClosedPointTruncatedBound`, `CountSpec`). Here they are discharged by
OpenAI's own proofs `heightSpec`, `closedPointTruncatedBound` and `countSpec` from openai/math.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace AmicableBoundedOmega

/-- **Main theorem.** For every `K`, only finitely many pairs `(m, n)` with `m` odd and `n` even
satisfy `σ(m) = σ(n) = m + n` and have at most `K` distinct primes dividing `mn`. -/
theorem opposite_parity_amicable_finite (K : ℕ) :
    {mn : ℕ × ℕ | Odd mn.1 ∧ Even mn.2 ∧ mn.2 ≠ 0 ∧ σ 1 mn.1 = mn.1 + mn.2 ∧
      σ 1 mn.2 = mn.1 + mn.2 ∧ (mn.1 * mn.2).primeFactors.card ≤ K}.Finite :=
  OppositeParity.finite_of_specs OAI.NumberTheory.Vojta.Geometry.heightSpec
    OAI.NumberTheory.Vojta.Geometry.closedPointTruncatedBound
    OAI.NumberTheory.Vojta.Geometry.countSpec K

end AmicableBoundedOmega
