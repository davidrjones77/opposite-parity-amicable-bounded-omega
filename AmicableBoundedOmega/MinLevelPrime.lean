import AmicableBoundedOmega.TwoAdicSize

/-!
# The smaller two-adic level controls the odd prime factors

The floor in `Pair/SharedTwoAdicFloor.lean` gives p+1 ≥ 2^a for a shared
level a. Here we work directly with the two sigma equations, allowing also
equal members. When the levels differ, the larger level gives a strict
improvement. This allows a bound on the total odd multiplicity of m*n.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace AmicableBoundedOmega.MinLevel
open TwoAdic

variable {m n p k : ℕ}

private lemma two_upper (hk : k ≤ m.factorization 2) :
    g (blk m 2) ≤ (2:ℚ)^k / (2 * 2^k - 1) := by
  have h : (2:ℚ)^k ≤ 2 ^ (m.factorization 2) := pow_le_pow_right₀ (by norm_num) hk
  have h1 : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [blk, g_pow _ _ Nat.prime_two, pow_succ]
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma prime_upper (hp : p ∈ m.primeFactors) :
    g (blk m p) ≤ (p:ℚ) / (p+1) := by
  obtain ⟨hq, hd, hm⟩ := Nat.mem_primeFactors.mp hp
  have h1 : (1:ℚ) < p := by exact_mod_cast hq.one_lt
  have h : (p:ℚ) ≤ (p:ℚ) ^ (m.factorization p) := by
    simpa using pow_le_pow_right₀ h1.le ((hq.dvd_iff_one_le_factorization hm).mp hd)
  rw [blk, g_pow _ _ hq, pow_succ, div_le_div_iff₀ (by nlinarith) (by linarith)]
  linarith

/-- Delete all prime blocks except the two-block and possibly one odd prime. -/
private lemma both_upper (hm : m ≠ 0) (hk : 1 ≤ k) (h : k ≤ m.factorization 2) :
    g m ≤ (2:ℚ)^k / (2 * 2^k - 1) ∧
    ∀ p ∈ m.primeFactors, p ≠ 2 → g m ≤ (2:ℚ)^k / (2 * 2^k - 1) * (p / (p+1) : ℚ) := by
  have ht := (Nat.prime_two.dvd_iff_one_le_factorization hm).mpr (hk.trans h)
  have h2 : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ht,hm⟩
  have htail (T : Finset ℕ) (hT : T ⊆ m.primeFactors) : ∏ p ∈ T, g (blk m p) ≤ 1 :=
    prod_le_one₀ (fun _ _ => g_nonneg _) fun _ hp =>
      g_le_one (blk_pos (Nat.prime_of_mem_primeFactors (hT hp)))
  rw [g_eq_prod hm, ← mul_prod_erase _ _ h2]
  constructor
  · exact le_trans (mul_le_of_le_one_right (g_nonneg _) (htail _ (erase_subset ..))) (two_upper h)
  · intro p hp hne
    rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hne,hp⟩ : p ∈ m.primeFactors.erase 2)]
    apply mul_le_mul (two_upper h) _ (mul_nonneg (g_nonneg _) (prod_nonneg (fun _ _ => g_nonneg _)))
      ((g_nonneg _).trans (two_upper h))
    exact le_trans (mul_le_of_le_one_right (g_nonneg _)
      (htail _ ((erase_subset ..).trans (erase_subset ..)))) (prime_upper hp)

private lemma comparison {k l : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : σ 1 m = m+n) (h2 : σ 1 n = m+n)
    (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ m*n)
    (hk : 1 ≤ k) (hkl : k ≤ l) (ha : k ≤ m.factorization 2) (hb : l ≤ n.factorization 2) :
    1 ≤ (2:ℚ)^k / (2 * 2^k - 1) + 2^l / (2 * 2^l - 1) * (p / (p+1) : ℚ) := by
  have hg : g m + g n = 1 := by
    unfold g
    rw [h1,h2, ← add_div, ← Nat.cast_add]
    exact div_self (by exact_mod_cast (by omega : m+n ≠ 0))
  obtain ⟨hm1, hm2⟩ := both_upper hm hk ha
  obtain ⟨hn1, hn2⟩ := both_upper hn (hk.trans hkl) hb
  rcases hp.dvd_mul.mp hd with hx | hx
  · have h := hm2 p (Nat.mem_primeFactors.mpr ⟨hp,hx,hm⟩) ho
    have hu : (2:ℚ)^l / (2 * 2^l - 1) ≤ 2^k / (2 * 2^k - 1) := by
      have h3 : (2:ℚ)^k ≤ 2^l := pow_le_pow_right₀ (by norm_num) hkl
      have h4 : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hp1 : 0 ≤ 1 - (p / (p+1) : ℚ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith only [hg, h, hn1, mul_le_mul_of_nonneg_right hu hp1]
  · exact hg.ge.trans (add_le_add hm1 (hn2 p (Nat.mem_primeFactors.mpr ⟨hp,hx,hn⟩) ho))

/-- Shared-level prime floor, stated directly for the divisor-sum equations. -/
theorem two_pow_min_le_prime_add_one (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : σ 1 m = m+n) (h2 : σ 1 n = m+n)
    (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ m*n) :
    2 ^ min (m.factorization 2) (n.factorization 2) ≤ p+1 := by
  let k := min (m.factorization 2) (n.factorization 2)
  change 2^k ≤ _
  by_cases h : 1 ≤ k
  · have c := comparison hm hn h1 h2 hp ho hd h le_rfl (min_le_left ..) (min_le_right ..)
    have hA : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hden : (0:ℚ) < 2^k * 2 - 1 := by linarith
    field_simp at c
    exact_mod_cast (by linarith : (2:ℚ)^k ≤ p+1)
  · simp [show k = 0 by omega]

/-- If the levels differ, every odd prime exceeds the entire smaller 2-block. -/
theorem two_pow_lt_prime (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : σ 1 m = m+n) (h2 : σ 1 n = m+n)
    (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ m*n)
    (hlt : m.factorization 2 < n.factorization 2) :
    2 ^ m.factorization 2 < p := by
  let k := m.factorization 2
  change 2^k < p
  by_cases h : 2 ≤ k
  · have c := comparison (k:=k) (l:=k+1) hm hn h1 h2 hp ho hd (by omega) (by omega) le_rfl hlt
    rw [pow_succ] at c
    have hA : (4:ℚ) ≤ 2^k := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) h)
    have hden : (0:ℚ) < 2^k * 2 - 1 := by linarith
    have hden' : (0:ℚ) < 2^k * 2^2 - 1 := by linarith
    field_simp at c
    suffices (2:ℚ)^k < p by exact_mod_cast this
    by_contra! hle
    nlinarith only [c, hA, mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 3 * (2:ℚ)^k - 1 by linarith),
      mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ (2:ℚ)^k by positivity)]
  · have hsmall : 2^k ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hp.two_le; omega

/-- Under unequal levels and a size cap in the smaller 2-block, the total
number of odd prime factors across the two members, with multiplicity,
plus two is strictly less than twice the exponent of the cap. -/
theorem odd_count_add_two_lt (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : σ 1 m = m+n) (h2 : σ 1 n = m+n)
    (hlt : m.factorization 2 < n.factorization 2) {C : ℕ}
    (hsize : m+n ≤ (2 ^ m.factorization 2) ^ C) :
    (∑ p ∈ (m*n).primeFactors.erase 2, (m*n).factorization p) + 2 < 2*C := by
  let A := 2 ^ m.factorization 2
  have ha : 1 < A := by
    by_contra! h
    have h' : A ^ C ≤ 1 ^ C := Nat.pow_le_pow_left h _
    rw [one_pow] at h'
    have h'' : m+n ≤ 1 := hsize.trans h'
    omega
  have hn2 := (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr
    (by omega : 1 ≤ n.factorization 2)
  have ht : 2 ∈ (m*n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right hn2 _,mul_ne_zero hm hn⟩
  let T := (m*n).primeFactors.erase 2
  have ho : A ^ (∑ p ∈ T, (m*n).factorization p) ≤ ∏ p ∈ T, blk (m*n) p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    intro p hp
    obtain ⟨hne, hmemp⟩ := mem_erase.mp hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hmemp
    exact Nat.pow_le_pow_left (two_pow_lt_prime hm hn h1 h2 hprime hne hd hlt).le _
  have he : A^2 ≤ blk (m*n) 2 := by
    rw [blk, Nat.factorization_mul hm hn, Finsupp.add_apply]
    unfold A
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  apply (Nat.pow_lt_pow_iff_right ha).mp
  rw [pow_add, mul_comm 2 C, pow_mul]
  calc
    _ ≤ (∏ p ∈ T, blk (m*n) p) * blk (m*n) 2 := Nat.mul_le_mul ho he
    _ = m*n := (prod_erase_mul _ _ ht).trans (prod_blk_primeFactors (mul_ne_zero hm hn))
    _ < (m+n)^2 := by nlinarith [Nat.pos_of_ne_zero hm, Nat.pos_of_ne_zero hn]
    _ ≤ (A^C)^2 := Nat.pow_le_pow_left hsize _

end AmicableBoundedOmega.MinLevel
