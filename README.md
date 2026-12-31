# Opposite-parity amicable pairs with a bounded number of distinct prime factors

David R. Jones · December 2026

## Main result

An amicable pair consists of distinct positive integers (m, n) with σ(m) = σ(n) = m + n, where σ is the sum of divisors. No amicable pair
with one odd and one even member is known.

**Theorem.** For every K there are only finitely many amicable pairs (m, n) with m odd, n even, and at most K
distinct primes dividing mn. The exponents of the primes are unrestricted.

```lean
theorem AmicableBoundedOmega.opposite_parity_amicable_finite (K : ℕ) :
    {mn : ℕ × ℕ | Odd mn.1 ∧ Even mn.2 ∧ mn.2 ≠ 0 ∧ σ 1 mn.1 = mn.1 + mn.2 ∧
      σ 1 mn.2 = mn.1 + mn.2 ∧ (mn.1 * mn.2).primeFactors.card ≤ K}.Finite
```

The Lean 4 proof with Mathlib discharges its geometric inputs and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). It gives no effective size bound in terms of K alone.

The proof uses three theorems of OpenAI, proved in Lean in [openai/math](https://github.com/openai/math):
a truncated form of Vojta's inequality for closed points (`closedPointTruncatedBound`), the properties of
heights (`heightSpec`), and the behaviour of truncated counting functions (`countSpec`). Their Lean sources
are included unchanged in `OAI/` (see [OAI/README.md](OAI/README.md)).

## Also proved

* **The power of two controls the size** (`AmicableBoundedOmega.TwoAdic.sum_lt_two_pow`). For every such pair,
  m + n < 2^((v₂(n) + 1)(6K)^(3K+1)), where v₂(n) is the exponent of 2 in n. This part is effective and uses
  Mathlib only.
* **A section theorem** (`AmicableBoundedOmega.ArcSection.qEff_of_rigid`). Let (Y, D) be a smooth projective
  model with SNC boundary over a field of characteristic zero, with an affine chart at infinity whose coordinates
  generate the function field. If no nonconstant polynomial curve passes through the generic point of the chart, then (K_Y + D)^a ⊗ H has a
  nonzero section of some positive power, for every a and every big H.

* **A marked prime forces a matching power** (`AmicableBoundedOmega.MarkedPrimeChart.marked_prime`). For every K
  and ε > 0 there are B and η > 0 such that, whenever σ(m) = σ(n) = m + n, at most K distinct primes divide mn,
  and q is a prime with v_q(n) > B and q^(v_q(n)) ≥ (m + n)^ε, then q^(v_q(m)) ≥ (m + n)^η. No parity condition is imposed, and
  q may vary with the pair. The Lean proof supplies the three OpenAI results above.
* **Unequal powers of two** (`AmicableBoundedOmega.MarkedPrimeChart.unequal_levels_size`,
  `unequal_levels_odd_count`). For pairs with σ(m) = σ(n) = m + n, at most K distinct primes dividing mn, and
  v₂(m) < v₂(n), all but finitely many have m + n ≤ (2^(v₂(m)))^C for a constant C depending on K. So the odd
  prime factors of mn, counted with multiplicity, are bounded in terms of K. The case v₂(m) = 0 gives the main
  theorem again (`odd_even_finite`), by a second route through the marked-prime theorem. For each fixed v₂(m) there
  are only finitely many such pairs, with v₂(n) free (`fixed_smaller_level_finite`). Finiteness when
  v₂(m) ≥ 1 remains open when both valuations vary.

## How the proof works

1. *Size.* By the bound above, the power of two in n is at least (m + n)^c for some c > 0 depending only on K.
2. *Families.* An infinite set of pairs contains a subfamily in which each odd prime is fixed or moves, and each
   exponent is fixed or tends to infinity. Its Zariski closure is an affine variety over ℚ.
3. *No polynomial curves.* The two divisor-sum equations and parity exclude nonconstant polynomial curves through
   the generic point of the closure.
4. *Geometry.* OpenAI's resolution of singularities gives a smooth projective model with SNC boundary. The
   section theorem supplies a nonzero section of some positive power of (K + D)^a ⊗ H for every natural a and big H.
5. *Heights.* OpenAI's truncated Vojta inequality on the larger boundary (infinity and the extra components
   where the power of two vanishes) gives a height bound that contradicts step 1 along the family.

## Building

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The project pins Lean v4.34.1 and Mathlib `d13f23b` (tag `v4.34.1`), the versions used by openai/math.
The two upstream modules `OAI.NumberTheory.Transcendence.Geo.Log.Space` and
`OAI.NumberTheory.Transcendence.Geo.Log.DR` can require several minutes and substantial memory.
If the build runs out of memory, retry with `LEAN_NUM_THREADS=1 lake build` on Linux or macOS.

A single import exposes every declaration in Table 1 of the paper.

```lean
import AmicableBoundedOmega

#check AmicableBoundedOmega.opposite_parity_amicable_finite
#check AmicableBoundedOmega.MarkedPrimeChart.marked_prime
#check AmicableBoundedOmega.MarkedPrimeChart.unequal_levels_size
#check AmicableBoundedOmega.UnequalLevel.sum_lt_two_pow
```

`CheckAxioms.lean` reports the axiom dependencies of all 17 declarations in Table 1,
the three geometric inputs and two intermediate results.

## Files

| File | Contents |
|---|---|
| `AmicableBoundedOmega/TwoAdicSize.lean` | The size bound in terms of the power of two |
| `AmicableBoundedOmega/GenericSubfamily.lean`, `Slots.lean`, `GenericClosure.lean` | Infinite families, their slots, and their Zariski closure |
| `AmicableBoundedOmega/AffineLineEnds.lean`, `PolynomialCurves.lean`, `AffineChart.lean`, `UntwistedChart.lean` | No polynomial curves through the generic point |
| `AmicableBoundedOmega/ArcSections.lean`, `LogCanonicalSections.lean`, `DenseFamilySections.lean` | The section theorem, adapted from OpenAI's arc argument |
| `AmicableBoundedOmega/BoundarySplit.lean`, `ProjectiveModel.lean`, `ModelChart.lean`, `Bigness.lean` | The projective model and its boundaries |
| `AmicableBoundedOmega/HeightMachine.lean`, `SizeBound.lean`, `LocalHeight.lean`, `Proximity.lean`, `Counting.lean`, `HeightContradiction.lean` | The height estimates and the contradiction |
| `AmicableBoundedOmega/Main.lean` | The main theorem |
| `AmicableBoundedOmega/MarkedChart/` | The height argument for an arbitrary chart with a marked coordinate (`MarkedChart.false_of_hyps`). The proximity place may vary with the point. This argument gives the second proof of Theorem A via Theorems B and C. |
| `AmicableBoundedOmega/MarkedPrime.lean`, `MarkedChart/Prime/` | The marked-prime theorem: slots of a marked family, its chart, no polynomial curves, the three hypotheses at the q-adic place, and `marked_prime`; its consequences for unequal powers of two (`UnequalLevels.lean`) |
| `AmicableBoundedOmega/UnequalLevelSize.lean`, `MinLevelPrime.lean` | Effective size bound for unequal powers of two, and the odd-multiplicity count under a size cap |
| `OAI/` | OpenAI's sources, unchanged |
| `CheckAxioms.lean` | Axiom report |

## Paper

[paper/opposite-parity-amicable.pdf](paper/opposite-parity-amicable.pdf) (source `paper/opposite-parity-amicable.tex`, CC BY 4.0)
states and proves the results above and describes the formalization.

## Relation to earlier work

We are unaware of an earlier proof of the opposite-parity finiteness theorem or of the marked-prime theorem.
No claim of priority is made. The [selected bibliography](literature/references.bib) accompanies the
discussion below and the references in the paper.

* **Fixed powers of two.** W. Borho, *Befreundete Zahlen mit gegebener Primteileranzahl*, Math. Ann. 209 (1974),
  183–193, doi:10.1007/BF01351847. Korollar 4.4 gives finiteness for opposite-parity pairs with prescribed numbers
  of prime factors when the power of two in mn is fixed; Satz 5.3 does the same for two prescribed unequal
  2-adic valuations. Borho had listed bounded power of two as a condition for opposite parity in Math. Nachr. 63
  (1974), 297–301, remark on Satz 6(b), p. 301. The main theorem removes this restriction, and `unequal_levels_size`
  leaves the larger valuation free. Borho's §3 (Satz 3.1, Korollar 3.2) is the classical form of the family
  extraction used here.
* **Coprime pairs and shared primes.** M. M. Artjuhov, *On problems of the theory of amicable numbers* (Russian),
  Acta Arith. 27 (1975), 281–291, doi:10.4064/aa-27-1-281-291, Theorem I, proves finiteness for bounded rank and
  bounded shared-prime kernel; with Borho this gives finiteness for coprime pairs of bounded rank; P. Pollack, *On relatively prime amicable pairs*, Mosc. J. Comb. Number Theory 5
  (2015), 36–51, makes it explicit. P. Pollack, *Finiteness theorems for perfect numbers and their kin*, Amer.
  Math. Monthly 119 (2012), 670–681 (errata 120 (2013), 482–483), Theorem 8 and Proposition 9, shows that in
  an infinite family of distinct pairs with bounded ω(mn), one fixed prime divides both members to arbitrarily high
  powers along a subsequence. The prime in `marked_prime` is prescribed and may vary with the pair.
* **Explicit estimates.** Yi Yu, *Erdős Problem 830: Finiteness of Amicable Pairs with Bounded Smaller
  Common-Prime Exponents*, Zenodo, 2 December 2026, doi:10.5281/zenodo.24738587, and *An Explicit Finiteness Bound
  for Amicable Pairs with Bounded Non-Largest-Prime Exponents*, Zenodo, 1 December 2026, doi:10.5281/zenodo.24702009
  (aiXiv 2612.00920, 2612.00247), contain the rational-approximation argument closely related to
  `TwoAdic.sum_lt_two_pow` and `UnequalLevel.sum_lt_two_pow`. The December 1 paper assumes bounded exponents except
  at each member’s largest prime. The December 2 paper assumes a bound on the smaller order at each shared prime unless it is largest in both members.
* **The section theorem.** Over ℂ its conclusion follows from S. Boucksom, J.-P. Demailly, M. Păun and
  T. Peternell, arXiv:math/0405285, Theorem 0.2, with J.-C. Chen and H.-H. Tseng, *On rational curves relative to
  a divisor*, arXiv:2611.05809 (2026), Theorem 1.1; for surfaces see S. Keel and J. McKernan, *Rational curves on
  quasi-projective surfaces*, arXiv:alg-geom/9707016. The Lean proof is algebraic: it adapts OpenAI's arc argument
  (`Vojta/Geometry/Arc/` and `DenseOpen/ArcCriterion.lean` in openai/math; the adapted files cite commit
  25d68c071, the included sources are at 0364b3e) with the twist removed and rigidity supplied directly.
* **Heights.** P. Vojta, *A more general abc conjecture*, arXiv:math/9806171, and OpenAI, *Vojta's conjecture
  and strong Bombieri–Lang* (11 December 2026, openai/math `preprints/`), with Lean proofs of `heightSpec`,
  `countSpec` and `closedPointTruncatedBound`.
* **Formal work.** A. Koutsoukou-Argyraki, *Amicable Numbers*, Isabelle Archive of Formal Proofs (2020);
  Z. Chen, H. Tang and J. Zhan, *Formalization of Amicable Numbers Theory*, arXiv:2601.07444 (Lean 4).

## What is not claimed

* An explicit bound on the pairs, or any statement about whether opposite-parity amicable pairs exist.
* Finiteness of same-parity pairs at bounded ω. For unequal 2-adic valuations with the smaller positive, the
  results bound the size in terms of the smaller power. The marked-prime theorem also applies at equal valuations,
  including odd–odd pairs, whenever a prime meets its hypotheses.
* Novelty or priority.

## License

The Lean code of this repository is licensed under the Apache License 2.0. The files in `OAI/` are OpenAI's,
also under the Apache License 2.0 ([OAI/LICENSE](OAI/LICENSE)).

## Provenance

The proof and its Lean formalization were developed with substantial assistance from AI systems, mainly Claude
(Anthropic), on top of OpenAI's Lean development. David R. Jones, who has a background in software engineering,
directed the work and is responsible for its content.
