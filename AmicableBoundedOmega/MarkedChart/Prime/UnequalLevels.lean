import AmicableBoundedOmega.MarkedChart.Prime.Theorem
import AmicableBoundedOmega.UnequalLevelSize
import AmicableBoundedOmega.MinLevelPrime

/-!
# Unequal powers of two

Pairs `σ(m) = σ(n) = m + n` with `ω(mn) ≤ K` and `v₂(m) < v₂(n)`. Outside finitely many of them
the smaller power of two controls the size: `m + n ≤ (2^{v₂(m)})^C` (`unequal_levels_size`). Hence
the odd prime factors of `mn`, counted with multiplicity, are bounded in terms of `K`
(`unequal_levels_odd_count`). With `v₂(m) = 0` the size statement leaves only finitely many pairs.

Proof: `UnequalLevel.sum_lt_two_pow` puts `2^{v₂(n)}` above `(m+n)^ε`; `marked_prime` at `q = 2`
then gives `2^{v₂(m)} ≥ (m+n)^η` once `v₂(n)` is large, and bounded `v₂(n)` bounds `m + n`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

/-- The pairs with unequal powers of two. -/
def UnequalPairs (K : ℕ) : Set (ℕ × ℕ) :=
  {mn | mn.1 ≠ 0 ∧ mn.2 ≠ 0 ∧ σ 1 mn.1 = mn.1 + mn.2 ∧ σ 1 mn.2 = mn.1 + mn.2 ∧
    #(mn.1 * mn.2).primeFactors ≤ K ∧ mn.1.factorization 2 < mn.2.factorization 2}

lemma finite_sum_lt (N : ℕ) : {mn : ℕ × ℕ | mn.1 + mn.2 < N}.Finite :=
  ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset fun mn h => by
    simp only [Set.mem_ofPred_eq] at h
    exact ⟨by simp only [Set.mem_Iio]; omega, by simp only [Set.mem_Iio]; omega⟩

/-- **Size from the smaller power of two.** For every `K` there is `C` such that all but finitely
many pairs with `σ(m) = σ(n) = m + n`, `ω(mn) ≤ K` and `v₂(m) < v₂(n)` have
`m + n ≤ (2^{v₂(m)})^C`. -/
theorem unequal_levels_size (K : ℕ) : ∃ C : ℕ,
    {mn ∈ UnequalPairs K | (2 ^ mn.1.factorization 2) ^ C < mn.1 + mn.2}.Finite := by
  set D := (6 * K) ^ (3 * K + 1)
  set M := 2 * (D + 1)
  have hM : M ≠ 0 := by omega
  obtain ⟨B, η, hη, hB⟩ := marked_prime K (ε := ((M : ℕ) : ℝ)⁻¹) (by positivity)
  refine ⟨⌈η⁻¹⌉₊, (finite_sum_lt (2 ^ ((B + 1) * D))).subset ?_⟩
  rintro ⟨m, n⟩ ⟨⟨hm, hn, h1, h2, hK, hlt⟩, hbig⟩
  simp only [Set.mem_ofPred_eq]
  simp only at hbig hm hn h1 h2 hK hlt ⊢
  set a := m.factorization 2
  set b := n.factorization 2
  have hS : m + n < 2 ^ ((b + 1) * D) := UnequalLevel.sum_lt_two_pow hm hn h1 h2 hK hlt
  by_contra hfar
  push Not at hfar
  -- `b > B`: otherwise `m + n < 2^{(B+1)D}`.
  have hbB : B < b := by
    by_contra h
    push Not at h
    have : 2 ^ ((b + 1) * D) ≤ 2 ^ ((B + 1) * D) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    omega
  -- `2^b ≥ (m+n)^{1/M}`.
  have hb1 : 1 ≤ b := by omega
  have hSM : m + n ≤ (2 ^ b) ^ M := by
    rw [← pow_mul]
    refine hS.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := Nat.mul_le_mul_right D hb1
    simp only [M]
    nlinarith
  have hS0 : (0 : ℝ) ≤ ((m + n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : ((m + n : ℕ) : ℝ) ^ ((M : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ) ^ b := by
    have h := Real.rpow_le_rpow hS0 (by exact_mod_cast hSM : ((m + n : ℕ) : ℝ) ≤
      (((2 ^ b) ^ M : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ ((M : ℕ) : ℝ)⁻¹)
    push_cast at h
    rw [Real.pow_rpow_inv_natCast (by positivity) hM] at h
    exact_mod_cast h
  have hη2 := hB m n 2 hm hn h1 h2 hK Nat.prime_two hbB (by exact_mod_cast hε)
  -- `m + n ≤ (2^a)^C`.
  have hA1 : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have hfinal : ((m + n : ℕ) : ℝ) ≤ (((2 : ℕ) : ℝ) ^ a) ^ (⌈η⁻¹⌉₊ : ℕ) := by
    calc ((m + n : ℕ) : ℝ) = (((m + n : ℕ) : ℝ) ^ η) ^ η⁻¹ := (Real.rpow_rpow_inv hS0 hη.ne').symm
      _ ≤ (((2 : ℕ) : ℝ) ^ a) ^ η⁻¹ := Real.rpow_le_rpow (by positivity) hη2 (by positivity)
      _ ≤ (((2 : ℕ) : ℝ) ^ a) ^ ((⌈η⁻¹⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have : m + n ≤ (2 ^ a) ^ ⌈η⁻¹⌉₊ := by exact_mod_cast hfinal
  omega

/-- **Bounded odd multiplicity.** For every `K` there is `M` such that all but finitely many pairs
with `σ(m) = σ(n) = m + n`, `ω(mn) ≤ K` and `v₂(m) < v₂(n)` have fewer than `M` odd prime factors
of `mn`, counted with multiplicity. -/
theorem unequal_levels_odd_count (K : ℕ) : ∃ M : ℕ,
    {mn ∈ UnequalPairs K |
      M ≤ ∑ p ∈ (mn.1 * mn.2).primeFactors.erase 2, (mn.1 * mn.2).factorization p}.Finite := by
  obtain ⟨C, hC⟩ := unequal_levels_size K
  refine ⟨2 * C, hC.subset ?_⟩
  rintro ⟨m, n⟩ ⟨hP, hge⟩
  refine ⟨hP, ?_⟩
  obtain ⟨hm, hn, h1, h2, _, hlt⟩ := hP
  by_contra h
  push Not at h
  have := MinLevel.odd_count_add_two_lt hm hn h1 h2 hlt h
  have hge' : 2 * C ≤ ∑ p ∈ (m * n).primeFactors.erase 2, (m * n).factorization p := hge
  omega

/-- **The case `v₂(m) = 0`:** only finitely many pairs with `m` odd, `n` even, `ω(mn) ≤ K`. -/
theorem odd_even_finite (K : ℕ) :
    {mn ∈ UnequalPairs K | mn.1.factorization 2 = 0}.Finite := by
  obtain ⟨C, hC⟩ := unequal_levels_size K
  refine hC.subset ?_
  rintro ⟨m, n⟩ ⟨hP, h0⟩
  refine ⟨hP, ?_⟩
  simp only at h0 ⊢
  rw [h0, pow_zero, one_pow]
  obtain ⟨hm, hn, -⟩ := hP
  omega

/-- **A fixed smaller power of two.** For every `K` and `a`, only finitely many pairs with
`σ(m) = σ(n) = m + n`, `ω(mn) ≤ K` and `a = v₂(m) < v₂(n)`; the larger valuation is free. -/
theorem fixed_smaller_level_finite (K a : ℕ) :
    {mn ∈ UnequalPairs K | mn.1.factorization 2 = a}.Finite := by
  obtain ⟨C, hC⟩ := unequal_levels_size K
  refine (hC.union (finite_sum_lt ((2 ^ a) ^ C + 1))).subset ?_
  rintro ⟨m, n⟩ ⟨hP, ha⟩
  simp only at ha
  by_cases h : (2 ^ a) ^ C < m + n
  · exact Or.inl ⟨hP, by simpa [ha] using h⟩
  · right
    simp only [Set.mem_ofPred_eq]
    omega

end AmicableBoundedOmega.MarkedPrimeChart

