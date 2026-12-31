import AmicableBoundedOmega.GenericSubfamily
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Slots of a marked family

A *marked triple* `(m, n, q)` is an amicable pair (`σ(m) = σ(n) = m + n`, any parity) with
`ω(mn) ≤ K` and a prime `q` whose order in `m` is strictly below its order in `n`. The other
primes of `mn` are the *slots*. From an infinite set of marked triples we pass to an infinite
subset on which the number of slots is constant and the `i`-th slot prime (in increasing order)
and its two exponents are each constant or injective. A slot is *free* when its prime moves and
both its exponents are fixed.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

/-- Marked triples `(m, n, q)`. -/
def Triples (K : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ σ 1 t.1 = t.1 + t.2.1 ∧ σ 1 t.2.1 = t.1 + t.2.1 ∧
    #(t.1 * t.2.1).primeFactors ≤ K ∧ t.2.2.Prime ∧
    t.1.factorization t.2.2 < t.2.1.factorization t.2.2}

/-- The order `j` of `q` in `m`. -/
noncomputable def jOf (t : ℕ × ℕ × ℕ) : ℕ := t.1.factorization t.2.2
/-- The order `ℓ` of `q` in `n`. -/
noncomputable def lOf (t : ℕ × ℕ × ℕ) : ℕ := t.2.1.factorization t.2.2

/-- The slot primes: the primes of `mn` other than `q`. -/
def slotPrimes (t : ℕ × ℕ × ℕ) : Finset ℕ := (t.1 * t.2.1).primeFactors.erase t.2.2

/-- The `i`-th slot prime in increasing order, when there are exactly `r`. -/
noncomputable def slot (r : ℕ) (t : ℕ × ℕ × ℕ) (i : Fin r) : ℕ :=
  if h : #(slotPrimes t) = r then (slotPrimes t).orderEmbOfFin h i else 1

/-- Its exponent in `m`. -/
noncomputable def expm (r : ℕ) (t : ℕ × ℕ × ℕ) (i : Fin r) : ℕ := t.1.factorization (slot r t i)
/-- Its exponent in `n`. -/
noncomputable def expn (r : ℕ) (t : ℕ × ℕ × ℕ) (i : Fin r) : ℕ :=
  t.2.1.factorization (slot r t i)

section Single

variable {K r : ℕ} {t : ℕ × ℕ × ℕ}

lemma slot_eq (hc : #(slotPrimes t) = r) (i : Fin r) :
    slot r t i = (slotPrimes t).orderEmbOfFin hc i := by
  unfold slot; exact dite_eq_left_of_eq_true (eq_true hc)

lemma slot_mem (hc : #(slotPrimes t) = r) (i : Fin r) : slot r t i ∈ slotPrimes t := by
  rw [slot_eq hc]; exact orderEmbOfFin_mem _ hc i

lemma slot_prime (hc : #(slotPrimes t) = r) (i : Fin r) : (slot r t i).Prime :=
  Nat.prime_of_mem_primeFactors (mem_of_mem_erase (slot_mem hc i))

lemma slot_ne_q (hc : #(slotPrimes t) = r) (i : Fin r) : slot r t i ≠ t.2.2 :=
  ne_of_mem_erase (slot_mem hc i)

lemma slot_injective (hc : #(slotPrimes t) = r) : Function.Injective (slot r t) := by
  intro i j hij
  rw [slot_eq hc, slot_eq hc] at hij
  exact (orderEmbOfFin _ hc).injective hij

lemma prod_slot (hc : #(slotPrimes t) = r) (g : ℕ → ℕ) :
    ∏ i, g (slot r t i) = ∏ p ∈ slotPrimes t, g p := by
  rw [← image_orderEmbOfFin_univ _ hc, prod_image fun i _ j _ h =>
    (orderEmbOfFin _ hc).injective h]
  apply prod_congr rfl; intro i _; rw [slot_eq hc]

private lemma split_member {N q : ℕ} {P : Finset ℕ} (hN : N ≠ 0)
    (hP : ∀ p ∈ N.primeFactors, p ≠ q → p ∈ P) (hqP : q ∉ P) :
    N = q ^ N.factorization q * ∏ p ∈ P, p ^ N.factorization p := by
  rw [← prod_insert (f := fun p => p ^ N.factorization p) hqP]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_subset
  · intro p hp
    rw [mem_insert]
    by_cases hpq : p = q
    · exact Or.inl hpq
    · exact Or.inr (hP p hp hpq)
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

/-- `m = q^j · ∏ slots`. -/
lemma m_eq (h : t ∈ Triples K) (hc : #(slotPrimes t) = r) :
    t.1 = t.2.2 ^ jOf t * ∏ i, slot r t i ^ expm r t i := by
  unfold expm jOf
  rw [prod_slot hc (fun p => p ^ t.1.factorization p)]
  apply split_member h.1 _ (notMem_erase _ _)
  intro p hp hpq
  refine mem_erase.mpr ⟨hpq, ?_⟩
  rw [Nat.primeFactors_mul h.1 h.2.1]
  exact mem_union_left _ hp

/-- `n = q^ℓ · ∏ slots`. -/
lemma n_eq (h : t ∈ Triples K) (hc : #(slotPrimes t) = r) :
    t.2.1 = t.2.2 ^ lOf t * ∏ i, slot r t i ^ expn r t i := by
  unfold expn lOf
  rw [prod_slot hc (fun p => p ^ t.2.1.factorization p)]
  apply split_member h.2.1 _ (notMem_erase _ _)
  intro p hp hpq
  refine mem_erase.mpr ⟨hpq, ?_⟩
  rw [Nat.primeFactors_mul h.1 h.2.1]
  exact mem_union_right _ hp

lemma slot_dvd (h : t ∈ Triples K) (hc : #(slotPrimes t) = r) (i : Fin r) :
    0 < expm r t i ∨ 0 < expn r t i := by
  have hmem := mem_of_mem_erase (slot_mem hc i)
  have hp := slot_prime hc i
  rw [Nat.primeFactors_mul h.1 h.2.1, mem_union] at hmem
  unfold expm expn
  rcases hmem with hm | hn
  · exact Or.inl ((hp.dvd_iff_one_le_factorization h.1).mp (Nat.dvd_of_mem_primeFactors hm))
  · exact Or.inr ((hp.dvd_iff_one_le_factorization h.2.1).mp (Nat.dvd_of_mem_primeFactors hn))

lemma card_slotPrimes_le (h : t ∈ Triples K) : #(slotPrimes t) ≤ K :=
  le_trans (card_erase_le) h.2.2.2.2.1

end Single

/-! ### Extraction -/

/-- An infinite subfamily with constant slot structure. -/
structure Extracted (K : ℕ) where
  r : ℕ
  S : Set (ℕ × ℕ × ℕ)
  sub : S ⊆ Triples K
  inf : S.Infinite
  card : ∀ t ∈ S, #(slotPrimes t) = r
  s : Finset (Fin r)
  e : Fin r → ℕ
  f : Fin r → ℕ
  he : ∀ t ∈ S, ∀ i ∈ s, expm r t i = e i
  hf : ∀ t ∈ S, ∀ i ∈ s, expn r t i = f i
  /-- Free primes move. -/
  moving : ∀ i ∈ s, Set.InjOn (fun t => slot r t i) S
  /-- Every other slot has a fixed prime or a diverging exponent. -/
  rest : ∀ i ∉ s, (∃ c, ∀ t ∈ S, slot r t i = c) ∨
    Set.InjOn (fun t => expm r t i) S ∨ Set.InjOn (fun t => expn r t i) S

/-- The slot data of one coordinate function, for the extraction lemma. -/
noncomputable def slotFn (r : ℕ) : Fin 3 × Fin r → ℕ × ℕ × ℕ → ℕ
  | (0, i) => fun t => slot r t i
  | (1, i) => fun t => expm r t i
  | (2, i) => fun t => expn r t i

/-- Every infinite set of marked triples contains an extracted subfamily. -/
theorem exists_extracted {K : ℕ} {T : Set (ℕ × ℕ × ℕ)} (hT : T ⊆ Triples K)
    (hinf : T.Infinite) : ∃ E : Extracted K, E.S ⊆ T := by
  classical
  have hcover : T ⊆ ⋃ r ∈ Finset.range (K + 1), {t ∈ T | #(slotPrimes t) = r} := by
    intro t h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le (card_slotPrimes_le (hT h)), h, rfl⟩
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Finset.range (K + 1),
      {t ∈ T | #(slotPrimes t) = r}.Infinite := by
    by_contra hc
    push Not at hc
    exact hinf ((Set.Finite.biUnion (Finset.finite_toSet _) fun r hr => hc r hr).subset hcover)
  obtain ⟨S, hS, hSinf, hci⟩ := GenericSubfamily.exists_const_or_injOn Finset.univ _ hr (slotFn r)
  have hsubT : S ⊆ T := fun x hx => (hS hx).1
  have hcard : ∀ t ∈ S, #(slotPrimes t) = r := fun x hx => (hS hx).2
  let free : Fin r → Prop := fun i => Set.InjOn (fun t => slot r t i) S ∧
    (∃ c, ∀ t ∈ S, expm r t i = c) ∧ (∃ c, ∀ t ∈ S, expn r t i = c)
  let s := Finset.univ.filter free
  let e : Fin r → ℕ := fun i => if h : free i then h.2.1.choose else 0
  let f : Fin r → ℕ := fun i => if h : free i then h.2.2.choose else 0
  refine ⟨⟨r, S, hsubT.trans hT, hSinf, hcard, s, e, f, ?_, ?_, ?_, ?_⟩, hsubT⟩
  · intro t ht i hi
    have hfr : free i := (Finset.mem_filter.mp hi).2
    simp only [e, dite_eq_left_of_eq_true (eq_true hfr)]
    exact hfr.2.1.choose_spec t ht
  · intro t ht i hi
    have hfr : free i := (Finset.mem_filter.mp hi).2
    simp only [f, dite_eq_left_of_eq_true (eq_true hfr)]
    exact hfr.2.2.choose_spec t ht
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

end AmicableBoundedOmega.MarkedPrimeChart
