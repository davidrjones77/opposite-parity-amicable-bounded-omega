import AmicableBoundedOmega.TwoAdicSize
import AmicableBoundedOmega.GenericSubfamily
import Mathlib.Data.Finset.Sort

/-!
# Slots of a hypothetical infinite family

Arithmetic extraction. From an infinite set
of opposite-parity amicable pairs with `ω(mn) ≤ K` we pass to an infinite subset on
which the number of odd primes is constant, the `i`-th odd prime (in increasing order)
and its two exponents are each constant or injective. A slot is *free* when its
prime moves and both its exponents are fixed. Every pair decomposes accordingly.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.OppositeParity

/-- Opposite-parity amicable pairs with `ω(mn) ≤ K`. -/
def Pairs (K : ℕ) : Set (ℕ × ℕ) :=
  {mn | Odd mn.1 ∧ Even mn.2 ∧ mn.2 ≠ 0 ∧ σ 1 mn.1 = mn.1 + mn.2 ∧
    σ 1 mn.2 = mn.1 + mn.2 ∧ #(mn.1 * mn.2).primeFactors ≤ K}

/-- The odd primes of the pair. -/
def oddPrimes (mn : ℕ × ℕ) : Finset ℕ := (mn.1 * mn.2).primeFactors.erase 2

/-- The `i`-th odd prime in increasing order, when there are exactly `r`. -/
noncomputable def slot (r : ℕ) (mn : ℕ × ℕ) (i : Fin r) : ℕ :=
  if h : #(oddPrimes mn) = r then (oddPrimes mn).orderEmbOfFin h i else 1

/-- Its exponent in the odd member. -/
noncomputable def expm (r : ℕ) (mn : ℕ × ℕ) (i : Fin r) : ℕ := mn.1.factorization (slot r mn i)
/-- Its exponent in the even member. -/
noncomputable def expn (r : ℕ) (mn : ℕ × ℕ) (i : Fin r) : ℕ := mn.2.factorization (slot r mn i)

section Single

variable {K r : ℕ} {mn : ℕ × ℕ}

lemma m0_of (h : mn ∈ Pairs K) : mn.1 ≠ 0 := by
  rintro h0; exact Nat.not_odd_zero (h0 ▸ h.1)

lemma slot_eq (hc : #(oddPrimes mn) = r) (i : Fin r) :
    slot r mn i = (oddPrimes mn).orderEmbOfFin hc i := by
  unfold slot; exact dite_eq_left_of_eq_true (eq_true hc)

lemma slot_mem (hc : #(oddPrimes mn) = r) (i : Fin r) : slot r mn i ∈ oddPrimes mn := by
  rw [slot_eq hc]; exact orderEmbOfFin_mem _ hc i

lemma slot_prime (hc : #(oddPrimes mn) = r) (i : Fin r) : (slot r mn i).Prime :=
  Nat.prime_of_mem_primeFactors (mem_of_mem_erase (slot_mem hc i))

lemma slot_ne_two (hc : #(oddPrimes mn) = r) (i : Fin r) : slot r mn i ≠ 2 :=
  ne_of_mem_erase (slot_mem hc i)

lemma slot_injective (hc : #(oddPrimes mn) = r) : Function.Injective (slot r mn) := by
  intro i j hij
  rw [slot_eq hc, slot_eq hc] at hij
  exact (orderEmbOfFin _ hc).injective hij

lemma prod_slot (hc : #(oddPrimes mn) = r) (g : ℕ → ℕ) :
    ∏ i, g (slot r mn i) = ∏ p ∈ oddPrimes mn, g p := by
  rw [← image_orderEmbOfFin_univ _ hc, prod_image fun i _ j _ h =>
    (orderEmbOfFin _ hc).injective h]
  apply prod_congr rfl; intro i _; rw [slot_eq hc]

/-- The odd member is the product of its blocks at the slots. -/
lemma m_eq (h : mn ∈ Pairs K) (hc : #(oddPrimes mn) = r) :
    mn.1 = ∏ i, slot r mn i ^ expm r mn i := by
  have hm0 := m0_of h
  unfold expm
  rw [prod_slot hc (fun p => p ^ mn.1.factorization p)]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_subset
  · intro p hp
    rw [oddPrimes, mem_erase, Nat.primeFactors_mul hm0 h.2.2.1]
    refine ⟨?_, mem_union_left _ hp⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr h.1) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

/-- The even member is the power of two times its blocks at the slots. -/
lemma n_eq (h : mn ∈ Pairs K) (hc : #(oddPrimes mn) = r) :
    mn.2 = 2 ^ mn.2.factorization 2 * ∏ i, slot r mn i ^ expn r mn i := by
  have hm0 := m0_of h
  have hn0 := h.2.2.1
  unfold expn
  rw [prod_slot hc (fun p => p ^ mn.2.factorization p)]
  have h2 : 2 ∉ oddPrimes mn := notMem_erase 2 _
  rw [← prod_insert (f := fun p => p ^ mn.2.factorization p) h2]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_subset
  · intro p hp
    rw [mem_insert, oddPrimes, mem_erase, Nat.primeFactors_mul hm0 hn0]
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · exact Or.inr ⟨hp2, mem_union_right _ hp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

lemma slot_dvd (h : mn ∈ Pairs K) (hc : #(oddPrimes mn) = r) (i : Fin r) :
    0 < expm r mn i ∨ 0 < expn r mn i := by
  have hmem := mem_of_mem_erase (slot_mem hc i)
  have hp := slot_prime hc i
  rw [Nat.primeFactors_mul (m0_of h) h.2.2.1, mem_union] at hmem
  unfold expm expn
  rcases hmem with hm | hn
  · exact Or.inl ((hp.dvd_iff_one_le_factorization (m0_of h)).mp (Nat.dvd_of_mem_primeFactors hm))
  · exact Or.inr ((hp.dvd_iff_one_le_factorization h.2.2.1).mp (Nat.dvd_of_mem_primeFactors hn))

lemma card_oddPrimes_le (h : mn ∈ Pairs K) : #(oddPrimes mn) ≤ K :=
  le_trans (card_erase_le) h.2.2.2.2.2

end Single

/-! ### Extraction -/

/-- An infinite subfamily with constant slot structure. -/
structure Extracted (K : ℕ) where
  r : ℕ
  S : Set (ℕ × ℕ)
  sub : S ⊆ Pairs K
  inf : S.Infinite
  card : ∀ mn ∈ S, #(oddPrimes mn) = r
  s : Finset (Fin r)
  e : Fin r → ℕ
  f : Fin r → ℕ
  he : ∀ mn ∈ S, ∀ i ∈ s, expm r mn i = e i
  hf : ∀ mn ∈ S, ∀ i ∈ s, expn r mn i = f i
  /-- Free primes move. -/
  moving : ∀ i ∈ s, Set.InjOn (fun mn => slot r mn i) S
  /-- Every other slot has a fixed prime or a diverging exponent. -/
  rest : ∀ i ∉ s, (∃ c, ∀ mn ∈ S, slot r mn i = c) ∨
    Set.InjOn (fun mn => expm r mn i) S ∨ Set.InjOn (fun mn => expn r mn i) S

/-- The slot data of one coordinate function, for the extraction lemma. -/
noncomputable def slotFn (r : ℕ) : Fin 3 × Fin r → ℕ × ℕ → ℕ
  | (0, i) => fun mn => slot r mn i
  | (1, i) => fun mn => expm r mn i
  | (2, i) => fun mn => expn r mn i

theorem exists_extracted {K : ℕ} (hinf : (Pairs K).Infinite) : Nonempty (Extracted K) := by
  classical
  -- a constant number of odd primes
  have hcover : Pairs K ⊆ ⋃ r ∈ Finset.range (K + 1), {mn ∈ Pairs K | #(oddPrimes mn) = r} := by
    intro mn h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le (card_oddPrimes_le h), h, rfl⟩
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Finset.range (K + 1),
      {mn ∈ Pairs K | #(oddPrimes mn) = r}.Infinite := by
    by_contra hc
    push Not at hc
    exact hinf ((Set.Finite.biUnion (Finset.finite_toSet _) fun r hr => hc r hr).subset hcover)
  obtain ⟨S, hS, hSinf, hci⟩ := GenericSubfamily.exists_const_or_injOn Finset.univ _ hr (slotFn r)
  have hsub : S ⊆ Pairs K := fun x hx => (hS hx).1
  have hcard : ∀ mn ∈ S, #(oddPrimes mn) = r := fun x hx => (hS hx).2
  let free : Fin r → Prop := fun i => Set.InjOn (fun mn => slot r mn i) S ∧
    (∃ c, ∀ mn ∈ S, expm r mn i = c) ∧ (∃ c, ∀ mn ∈ S, expn r mn i = c)
  let s := Finset.univ.filter free
  let e : Fin r → ℕ := fun i => if h : free i then h.2.1.choose else 0
  let f : Fin r → ℕ := fun i => if h : free i then h.2.2.choose else 0
  refine ⟨⟨r, S, hsub, hSinf, hcard, s, e, f, ?_, ?_, ?_, ?_⟩⟩
  · intro mn hmn i hi
    have hfr : free i := (Finset.mem_filter.mp hi).2
    simp only [e, dite_eq_left_of_eq_true (eq_true hfr)]
    exact hfr.2.1.choose_spec mn hmn
  · intro mn hmn i hi
    have hfr : free i := (Finset.mem_filter.mp hi).2
    simp only [f, dite_eq_left_of_eq_true (eq_true hfr)]
    exact hfr.2.2.choose_spec mn hmn
  · intro i hi; exact (Finset.mem_filter.mp hi).2.1
  · intro i hi
    have hnf : ¬ free i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h0 := hci (0, i) (Finset.mem_univ _)
    have h1 := hci (1, i) (Finset.mem_univ _)
    have h2 := hci (2, i) (Finset.mem_univ _)
    simp only [slotFn] at h0 h1 h2
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · right
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd ⟨h0, h1, h2⟩ hnf
        · exact Or.inr h2
      · exact Or.inl h1

end AmicableBoundedOmega.OppositeParity
