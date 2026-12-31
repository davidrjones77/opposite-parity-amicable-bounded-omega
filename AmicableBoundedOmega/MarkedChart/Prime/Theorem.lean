import AmicableBoundedOmega.MarkedChart.Prime.Hyps
import OAI.NumberTheory.Vojta.Geometry.TruncatedBound
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-!
# The marked-prime theorem

For an amicable-type pair `σ(m) = σ(n) = m + n` with `ω(mn) ≤ K` and any prime `q`: if
`q` divides `n` to a high order `ℓ > B` and `q^ℓ ≥ (m + n)^ε`, then `q^{v_q(m)} ≥ (m + n)^η`.
No parity condition; `q` may vary with the pair. Proved from the marked chart of
`MarkedPrimeChart` via `MarkedChart.false_of_hyps`, with OpenAI's three `Prop`s
discharged by their proofs (openai/math `0364b3e`, included unchanged under `OAI/`).
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

open OAI.NumberTheory.Vojta.Geometry

lemma two_le_S {τ : ℕ × ℕ × ℕ} {K : ℕ} (hτ : τ ∈ Triples K) : 2 ≤ τ.1 + τ.2.1 := by
  have := hτ.1; have := hτ.2.1; omega

lemma Lt_pos {τ : ℕ × ℕ × ℕ} {K : ℕ} (hτ : τ ∈ Triples K) : 0 < Lt τ :=
  Real.log_pos (by have := two_le_S hτ; exact_mod_cast (by omega : 1 < τ.1 + τ.2.1))

/-- **Marked-prime theorem**, from the three specifications. -/
theorem marked_prime_of_specs (hs : HeightSpec) (hv : ClosedPointTruncatedBound)
    (hc : CountSpec) (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ m n q : ℕ, m ≠ 0 → n ≠ 0 → σ 1 m = m + n → σ 1 n = m + n →
        #(m * n).primeFactors ≤ K → q.Prime → B < n.factorization q →
        ((m + n : ℕ) : ℝ) ^ ε ≤ (q : ℝ) ^ n.factorization q →
        ((m + n : ℕ) : ℝ) ^ η ≤ (q : ℝ) ^ m.factorization q := by
  by_contra hcon
  push Not at hcon
  set η : ℕ → ℝ := fun k => min ε (1 / (k + 1)) with hηdef
  have hηpos (k : ℕ) : 0 < η k := lt_min hε (by positivity)
  have hbad (k : ℕ) : ∃ τ : ℕ × ℕ × ℕ, τ ∈ Triples K ∧ k < lOf τ ∧
      ε * Lt τ ≤ lOf τ * Real.log (qOf τ) ∧ jOf τ * Real.log (qOf τ) < η k * Lt τ := by
    obtain ⟨m, n, q, hm, hn, hσm, hσn, hK, hq, hB, hle, hlt⟩ := hcon k (η k) (hηpos k)
    have hS1 : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have hS0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
    have hjl : m.factorization q < n.factorization q := by
      by_contra h
      push Not at h
      have h1 : ((m + n : ℕ) : ℝ) ^ η k ≤ ((m + n : ℕ) : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hS1 (min_le_left _ _)
      have h2 : (q : ℝ) ^ n.factorization q ≤ (q : ℝ) ^ m.factorization q :=
        pow_le_pow_right₀ hq1 h
      linarith
    refine ⟨(m, n, q), ⟨hm, hn, hσm, hσn, hK, hq, hjl⟩, hB, ?_, ?_⟩
    · have := Real.log_le_log (Real.rpow_pos_of_pos hS0 _) hle
      rw [Real.log_rpow hS0, Real.log_pow] at this
      exact this
    · have := Real.log_lt_log (pow_pos (by linarith) _) hlt
      rw [Real.log_rpow hS0, Real.log_pow] at this
      exact this
  choose f hfT hfl hfε hfj using hbad
  set T := Set.range f
  have hTsub : T ⊆ Triples K := by rintro _ ⟨k, rfl⟩; exact hfT k
  have hTinf : T.Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image lOf).bddAbove
    have := hM ⟨f M, ⟨M, rfl⟩, rfl⟩
    have := hfl M
    omega
  obtain ⟨E, hET⟩ := exists_extracted hTsub hTinf
  have D : Decay E := by
    refine ⟨fun B => ?_, fun η' hη' => ?_, ⟨ε, hε, fun τ hτ => ?_⟩⟩
    · refine ((Set.finite_lt_nat B).image f).subset ?_
      rintro τ ⟨hτ, hB⟩
      obtain ⟨k, rfl⟩ := hET hτ
      exact ⟨k, by have := hfl k; simp only [Set.mem_ofPred_eq]; omega, rfl⟩
    · refine ((Set.finite_lt_nat ⌈η'⁻¹⌉₊).image f).subset ?_
      rintro τ ⟨hτ, hj⟩
      obtain ⟨k, rfl⟩ := hET hτ
      refine ⟨k, ?_, rfl⟩
      have hL := Lt_pos (hfT k)
      have h1 : η' < η k := lt_of_mul_lt_mul_right (hj.trans_lt (hfj k)) hL.le
      have h2 : η k ≤ 1 / (k + 1) := min_le_right _ _
      have h3 : η' * (k + 1) < 1 := by
        have := (lt_of_lt_of_le h1 h2)
        rwa [lt_div_iff₀ (by positivity)] at this
      have h4 : (k : ℝ) < η'⁻¹ := by
        rw [← one_div, lt_div_iff₀ hη']
        nlinarith
      have := Nat.le_ceil η'⁻¹
      simp only [Set.mem_ofPred_eq]
      exact_mod_cast h4.trans_le this
    · obtain ⟨k, rfl⟩ := hET hτ
      exact hfε k
  exact MarkedChart.false_of_hyps (chart E) hs hv hc (sizeHyp E) (proxHyp E D) (countHyp E D)
    (affineRigid E)

/-- **Marked-prime theorem.** For every `K` and `ε > 0` there are `B` and `η > 0` such that
for all `m, n` with `σ(m) = σ(n) = m + n`, `ω(mn) ≤ K`, and every prime `q` with
`v_q(n) > B` and `q^{v_q(n)} ≥ (m + n)^ε`: `q^{v_q(m)} ≥ (m + n)^η`. -/
theorem marked_prime (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ m n q : ℕ, m ≠ 0 → n ≠ 0 → σ 1 m = m + n → σ 1 n = m + n →
        #(m * n).primeFactors ≤ K → q.Prime → B < n.factorization q →
        ((m + n : ℕ) : ℝ) ^ ε ≤ (q : ℝ) ^ n.factorization q →
        ((m + n : ℕ) : ℝ) ^ η ≤ (q : ℝ) ^ m.factorization q :=
  marked_prime_of_specs heightSpec closedPointTruncatedBound countSpec K hε

end AmicableBoundedOmega.MarkedPrimeChart
