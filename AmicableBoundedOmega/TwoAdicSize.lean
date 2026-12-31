import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# The power of two has positive logarithmic size, effectively

For an opposite-parity amicable pair `(m, n)` (`m` odd, `n` even,
`σ(m) = σ(n) = m + n`) with `ω(mn) ≤ K`,
`m + n < 2 ^ ((v₂(n) + 1) * (6K) ^ (3K + 1))`.

This is the arithmetic extraction step
(first proof §2), with the limits replaced by an explicit scale gap. Exponents are
unrestricted and the members need not be coprime.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.TwoAdic

/-- The block of `N` at `p`. -/
def blk (N p : ℕ) : ℕ := p ^ N.factorization p

/-- Reciprocal abundancy. -/
noncomputable def g (x : ℕ) : ℚ := (x : ℚ) / (σ 1 x : ℚ)

lemma blk_pos {N p : ℕ} (hp : p.Prime) : 0 < blk N p := pow_pos hp.pos _

lemma sigma_blk_prod (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    σ 1 (∏ p ∈ S, blk N p) = ∏ p ∈ S, σ 1 (blk N p) := by
  apply isMultiplicative_sigma.map_prod
  intro p hp q hq hpq
  exact Nat.coprime_pow_primes _ _ (hS p hp) (hS q hq) hpq

lemma prod_blk_primeFactors {N : ℕ} (hN : N ≠ 0) : ∏ p ∈ N.primeFactors, blk N p = N := by
  unfold blk
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hN

lemma g_prod (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    g (∏ p ∈ S, blk N p) = ∏ p ∈ S, g (blk N p) := by
  unfold g
  rw [sigma_blk_prod N S hS, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]

lemma g_eq_prod {N : ℕ} (hN : N ≠ 0) : g N = ∏ p ∈ N.primeFactors, g (blk N p) := by
  conv_lhs => rw [← prod_blk_primeFactors hN]
  exact g_prod N _ fun p hp => Nat.prime_of_mem_primeFactors hp

lemma sigma_pos' {x : ℕ} (hx : 0 < x) : (0 : ℚ) < σ 1 x := by
  exact_mod_cast sigma_pos_iff.mpr hx

lemma self_le_sigma {x : ℕ} (hx : 0 < x) : x ≤ σ 1 x := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self x hx.ne')

lemma sigma_le_sq (x : ℕ) : σ 1 x ≤ x * x := by
  rw [sigma_one_apply]
  calc ∑ d ∈ x.divisors, d ≤ ∑ _d ∈ x.divisors, x :=
        sum_le_sum fun d hd => Nat.divisor_le hd
    _ = #x.divisors * x := by rw [sum_const, smul_eq_mul]
    _ ≤ x * x := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self x)

lemma g_nonneg (x : ℕ) : 0 ≤ g x := by unfold g; positivity

lemma g_le_one {x : ℕ} (hx : 0 < x) : g x ≤ 1 := by
  unfold g
  rw [div_le_one (sigma_pos' hx)]
  exact_mod_cast self_le_sigma hx

lemma g_pos {x : ℕ} (hx : 0 < x) : 0 < g x := by
  unfold g; exact div_pos (by exact_mod_cast hx) (sigma_pos' hx)

/-- The geometric identity for a prime-power block, in ℚ. -/
lemma sigma_pow_mul (p a : ℕ) (hp : p.Prime) :
    (σ 1 (p ^ a) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  push_cast
  exact geom_sum_mul _ _

lemma g_pow (p a : ℕ) (hp : p.Prime) :
    g (p ^ a) = (p : ℚ) ^ a * ((p : ℚ) - 1) / ((p : ℚ) ^ (a + 1) - 1) := by
  unfold g
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [← sigma_pow_mul p a hp, mul_div_mul_right _ _ (sub_ne_zero.mpr hp1.ne'), Nat.cast_pow]

/-- For a block with prime `p` the reciprocal abundancy is at least `1 - 1/p`. -/
lemma one_sub_le_g (p a : ℕ) (hp : p.Prime) : 1 - 1 / (p : ℚ) ≤ g (p ^ a) := by
  rw [g_pow p a hp]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpa : (1 : ℚ) ≤ (p : ℚ) ^ a := one_le_pow₀ hp1.le
  have hden : 0 < (p : ℚ) ^ (a + 1) - 1 := by
    rw [pow_succ]; nlinarith
  rw [le_div_iff₀ hden]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  rw [pow_succ]
  nlinarith

/-- A block of size at least `B` has reciprocal abundancy at most `(1 - 1/p)(1 + 1/B)`. -/
lemma g_le_of_large (p a : ℕ) (hp : p.Prime) {B : ℚ} (hB : 1 ≤ B) (hpa : B ≤ (p : ℚ) ^ a) :
    g (p ^ a) ≤ (1 - 1 / (p : ℚ)) * (1 + 1 / B) := by
  rw [g_pow p a hp]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hB0 : 0 < B := by linarith
  have hden : 0 < (p : ℚ) ^ (a + 1) - 1 := by
    rw [pow_succ]; nlinarith
  rw [div_le_iff₀ hden]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  rw [pow_succ]
  set P := (p : ℚ) ^ a
  have hk : 0 ≤ (B + 1) * (P * p - 1) - P * p * B := by nlinarith
  have := mul_nonneg hk (by linarith : (0:ℚ) ≤ (p:ℚ) - 1)
  nlinarith

/-- `(1 + x)^K ≤ 1 + (2^K - 1) x` on `[0, 1]`. -/
lemma one_add_pow_le (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (K : ℕ) :
    (1 + x) ^ K ≤ 1 + ((2 : ℚ) ^ K - 1) * x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    have : (1 + x) ^ K * (1 + x) ≤ (1 + ((2:ℚ) ^ K - 1) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hx2 : x * x ≤ x := by nlinarith
    have := mul_le_mul_of_nonneg_left hx2 (by linarith : (0:ℚ) ≤ (2:ℚ) ^ K - 1)
    nlinarith


/-! ### The scale split of one member -/

section Member

variable (A : ℕ)

/-- Primes whose block is small. -/
def Sd (N : ℕ) : Finset ℕ := N.primeFactors.filter (fun p => blk N p < A)
/-- Primes whose block is not small. -/
def Sr (N : ℕ) : Finset ℕ := N.primeFactors.filter (fun p => ¬ blk N p < A)
/-- Large blocks at small primes. -/
def Se (N : ℕ) : Finset ℕ := (Sr A N).filter (fun p => p < A)
/-- Large blocks at large primes. -/
def Sf (N : ℕ) : Finset ℕ := (Sr A N).filter (fun p => ¬ p < A)

/-- The product of the small blocks. -/
def dpart (N : ℕ) : ℕ := ∏ p ∈ Sd A N, blk N p

/-- The truncated reciprocal abundancy. -/
noncomputable def T (N : ℕ) : ℚ := g (dpart A N) * ∏ p ∈ Se A N, (1 - 1 / (p : ℚ))

/-- Numerator and denominator of `T`. -/
def anum (N : ℕ) : ℕ := dpart A N * ∏ p ∈ Se A N, (p - 1)
def bden (N : ℕ) : ℕ := σ 1 (dpart A N) * ∏ p ∈ Se A N, p

/-- No block and no prime of `N` lies in `[A, B)`. -/
def Gap (B N : ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, ¬ (A ≤ blk N p ∧ blk N p < B) ∧ ¬ (A ≤ p ∧ p < B)

variable {A}

lemma mem_Sd {N p : ℕ} : p ∈ Sd A N ↔ p ∈ N.primeFactors ∧ blk N p < A := mem_filter
lemma mem_Se {N p : ℕ} : p ∈ Se A N ↔ (p ∈ N.primeFactors ∧ ¬ blk N p < A) ∧ p < A := by
  unfold Se Sr; rw [mem_filter, mem_filter]
lemma mem_Sf {N p : ℕ} : p ∈ Sf A N ↔ (p ∈ N.primeFactors ∧ ¬ blk N p < A) ∧ ¬ p < A := by
  unfold Sf Sr; rw [mem_filter, mem_filter]

lemma prime_of_Sd {N p : ℕ} (h : p ∈ Sd A N) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_Sd.mp h).1
lemma prime_of_Se {N p : ℕ} (h : p ∈ Se A N) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_Se.mp h).1.1
lemma prime_of_Sf {N p : ℕ} (h : p ∈ Sf A N) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_Sf.mp h).1.1

lemma g_split {N : ℕ} (hN : N ≠ 0) :
    g N = (∏ p ∈ Sd A N, g (blk N p)) * (∏ p ∈ Se A N, g (blk N p)) *
      ∏ p ∈ Sf A N, g (blk N p) := by
  rw [g_eq_prod hN, mul_assoc, Se, Sf, prod_filter_mul_prod_filter_not, Sd, Sr,
    prod_filter_mul_prod_filter_not]

lemma card_split (N : ℕ) :
    #(Sd A N) + (#(Se A N) + #(Sf A N)) = #N.primeFactors := by
  rw [Se, Sf, card_filter_add_card_filter_not, Sd, Sr,
    card_filter_add_card_filter_not]

lemma g_dpart (N : ℕ) : g (dpart A N) = ∏ p ∈ Sd A N, g (blk N p) :=
  g_prod N _ fun _ hp => prime_of_Sd hp

lemma dpart_pos (N : ℕ) : 0 < dpart A N :=
  prod_pos fun _ hp => blk_pos (prime_of_Sd hp)

lemma bden_pos (N : ℕ) : 0 < bden A N :=
  Nat.mul_pos (sigma_pos_iff.mpr (dpart_pos N)) (prod_pos fun _ hp => (prime_of_Se hp).pos)

lemma T_eq (N : ℕ) : T A N = (anum A N : ℚ) / (bden A N : ℚ) := by
  unfold T anum bden
  have hs := sigma_pos' (dpart_pos (A := A) N)
  have hprod : ∏ p ∈ Se A N, (1 - 1 / (p : ℚ)) =
      (∏ p ∈ Se A N, ((p - 1 : ℕ) : ℚ)) / ∏ p ∈ Se A N, (p : ℚ) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hp1 := (prime_of_Se hp).one_le
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (prime_of_Se hp).ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp
  rw [hprod, g]
  push_cast
  rw [div_mul_div_comm]

lemma T_nonneg (N : ℕ) : 0 ≤ T A N := by
  rw [T_eq]; positivity

lemma T_le_one (N : ℕ) : T A N ≤ 1 := by
  unfold T
  have h0 : ∀ p ∈ Se A N, 0 ≤ 1 - 1 / (p : ℚ) := fun p hp => by
    have hp : (1 : ℚ) ≤ p := by exact_mod_cast (prime_of_Se hp).one_le
    rw [sub_nonneg]; exact div_le_one_of_le₀ hp (by linarith)
  have h1 : ∀ p ∈ Se A N, 1 - 1 / (p : ℚ) ≤ 1 := fun p _ => by
    have : 0 ≤ 1 / (p : ℚ) := by positivity
    linarith
  calc g (dpart A N) * ∏ p ∈ Se A N, (1 - 1 / (p : ℚ)) ≤ 1 * 1 :=
        mul_le_mul (g_le_one (dpart_pos N)) (prod_le_one₀ h0 h1) (prod_nonneg h0) zero_le_one
    _ = 1 := one_mul 1

lemma blk_ge_of_not_lt {B N p : ℕ} (hgap : Gap A B N) (h : p ∈ N.primeFactors)
    (hb : ¬ blk N p < A) : B ≤ blk N p := by
  by_contra hc; exact (hgap p h).1 ⟨not_lt.mp hb, not_le.mp hc⟩

lemma prime_ge_of_not_lt {B N p : ℕ} (hgap : Gap A B N) (h : p ∈ N.primeFactors)
    (hb : ¬ p < A) : B ≤ p := by
  by_contra hc; exact (hgap p h).2 ⟨not_lt.mp hb, not_le.mp hc⟩

/-- Comparison of a member's reciprocal abundancy with its truncation. -/
lemma member_bounds {B K N : ℕ} (hN : N ≠ 0) (hK : #N.primeFactors ≤ K) (hB : 1 ≤ B)
    (hgap : Gap A B N) :
    T A N * (1 - ((2:ℚ) ^ K - 1) / B) ≤ g N ∧ g N ≤ T A N * (1 + ((2:ℚ) ^ K - 1) / B) := by
  have hBq : (1 : ℚ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℚ) < B := by linarith
  set E := ∏ p ∈ Se A N, (1 - 1 / (p : ℚ)) with hE
  set Gd := ∏ p ∈ Sd A N, g (blk N p)
  set Ge := ∏ p ∈ Se A N, g (blk N p)
  set Gf := ∏ p ∈ Sf A N, g (blk N p)
  have hT : T A N = Gd * E := by rw [T, g_dpart]
  have hsplit : g N = Gd * Ge * Gf := g_split hN
  have hc := card_split (A := A) N
  have hone : ∀ p : ℕ, p.Prime → 0 ≤ 1 - 1 / (p : ℚ) := fun p hp => by
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
    rw [sub_nonneg]; exact div_le_one_of_le₀ this (by linarith)
  have hE0 : 0 ≤ E := prod_nonneg fun p hp => hone p (prime_of_Se hp)
  have hGd0 : 0 ≤ Gd := prod_nonneg fun _ _ => g_nonneg _
  have hGe0 : 0 ≤ Ge := prod_nonneg fun _ _ => g_nonneg _
  -- the blocks at small primes
  have hGe_lo : E ≤ Ge := Finset.prod_le_prod₀ (fun p hp => hone p (prime_of_Se hp))
    fun p hp => one_sub_le_g p _ (prime_of_Se hp)
  have hGe_hi : Ge ≤ E * (1 + 1 / (B : ℚ)) ^ #(Se A N) := by
    rw [hE, ← prod_const, ← prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => g_nonneg _)
    intro p hp
    have hm := mem_Se.mp hp
    have hb := blk_ge_of_not_lt hgap hm.1.1 hm.1.2
    exact g_le_of_large p _ (prime_of_Se hp) hBq (by exact_mod_cast hb)
  -- the blocks at large primes
  have hGf_hi : Gf ≤ 1 := prod_le_one₀ (fun _ _ => g_nonneg _)
    fun p hp => g_le_one (blk_pos (prime_of_Sf hp))
  have hGf_lo : (1 - 1 / (B : ℚ)) ^ #(Sf A N) ≤ Gf := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by
      rw [sub_nonneg]; exact div_le_one_of_le₀ hBq hB0.le)
    intro p hp
    have hm := mem_Sf.mp hp
    have hpB : (B : ℚ) ≤ p := by exact_mod_cast prime_ge_of_not_lt hgap hm.1.1 hm.2
    refine le_trans ?_ (one_sub_le_g p _ (prime_of_Sf hp))
    have := one_div_le_one_div_of_le hB0 hpB
    linarith
  -- numerical comparisons
  have hKq : (K : ℚ) ≤ (2:ℚ) ^ K - 1 := by
    have : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have : ((K + 1 : ℕ) : ℚ) ≤ ((2 ^ K : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  have hBer : 1 - (#(Sf A N) : ℚ) / B ≤ (1 - 1 / (B : ℚ)) ^ #(Sf A N) := by
    have h := one_add_mul_le_pow (a := -(1 / (B : ℚ)))
      (by have : 1 / (B:ℚ) ≤ 1 := div_le_one_of_le₀ hBq hB0.le; linarith) (#(Sf A N))
    rw [← sub_eq_add_neg] at h
    calc 1 - (#(Sf A N) : ℚ) / B = 1 + (#(Sf A N) : ℚ) * -(1 / B) := by ring
      _ ≤ _ := h
  have htK : ((#(Sf A N) : ℕ) : ℚ) ≤ K := by exact_mod_cast (by omega : #(Sf A N) ≤ K)
  have hsK : #(Se A N) ≤ K := by omega
  have hpow : (1 + 1 / (B : ℚ)) ^ #(Se A N) ≤ 1 + ((2:ℚ) ^ K - 1) / B := by
    refine le_trans (one_add_pow_le _ (by positivity) (div_le_one_of_le₀ hBq hB0.le) _) ?_
    have : (2:ℚ) ^ #(Se A N) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hsK
    have : ((2:ℚ) ^ #(Se A N) - 1) * (1 / B) ≤ ((2:ℚ) ^ K - 1) * (1 / B) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [div_eq_mul_one_div ((2:ℚ) ^ K - 1)]
    linarith
  have hlow : 1 - ((2:ℚ) ^ K - 1) / B ≤ Gf := by
    have : (#(Sf A N) : ℚ) / B ≤ ((2:ℚ) ^ K - 1) / B :=
      div_le_div_of_nonneg_right (by linarith) hB0.le
    linarith
  constructor
  · rw [hT, hsplit]
    have h1 : Gd * E * (1 - ((2:ℚ) ^ K - 1) / B) ≤ Gd * E * Gf :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg hGd0 hE0)
    have h2 : Gd * E * Gf ≤ Gd * Ge * Gf := by
      by_cases hGf : 0 ≤ Gf
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGe_lo hGd0) hGf
      · exact absurd (prod_nonneg fun _ _ => g_nonneg _) hGf
    linarith
  · rw [hT, hsplit]
    have hGf0 : 0 ≤ Gf := prod_nonneg fun _ _ => g_nonneg _
    calc Gd * Ge * Gf ≤ Gd * Ge * 1 := mul_le_mul_of_nonneg_left hGf_hi (mul_nonneg hGd0 hGe0)
      _ = Gd * Ge := mul_one _
      _ ≤ Gd * (E * (1 + 1 / (B : ℚ)) ^ #(Se A N)) := mul_le_mul_of_nonneg_left hGe_hi hGd0
      _ ≤ Gd * (E * (1 + ((2:ℚ) ^ K - 1) / B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hE0) hGd0
      _ = Gd * E * (1 + ((2:ℚ) ^ K - 1) / B) := by ring

end Member

/-! ### Divisibility facts for one member -/

section MemberDvd
variable {A : ℕ}

lemma sigma_dpart_dvd {N : ℕ} (hN : N ≠ 0) : σ 1 (dpart A N) ∣ σ 1 N := by
  have h := prod_filter_mul_prod_filter_not N.primeFactors (fun p => blk N p < A)
    (f := fun p => σ 1 (blk N p))
  rw [dpart, sigma_blk_prod N _ fun _ hp => prime_of_Sd hp]
  conv_rhs => rw [← prod_blk_primeFactors hN,
    sigma_blk_prod N _ fun _ hp => Nat.prime_of_mem_primeFactors hp, ← h]
  exact dvd_mul_right _ _

lemma dpart_le {N : ℕ} : dpart A N ≤ A ^ #(Sd A N) :=
  prod_le_pow_card _ _ _ fun _ hp => (mem_Sd.mp hp).2.le

lemma prod_Se_le {N : ℕ} : ∏ p ∈ Se A N, p ≤ A ^ #(Se A N) :=
  prod_le_pow_card _ _ _ fun _ hp => (mem_Se.mp hp).2.le

lemma bden_le {N K : ℕ} (hA : 1 ≤ A) (hK : #N.primeFactors ≤ K) : bden A N ≤ A ^ (2 * K) := by
  have hc := card_split (A := A) N
  calc bden A N ≤ (dpart A N * dpart A N) * ∏ p ∈ Se A N, p :=
        Nat.mul_le_mul_right _ (sigma_le_sq _)
    _ ≤ (A ^ #(Sd A N) * A ^ #(Sd A N)) * A ^ #(Se A N) :=
        Nat.mul_le_mul (Nat.mul_le_mul dpart_le dpart_le) prod_Se_le
    _ = A ^ (2 * #(Sd A N) + #(Se A N)) := by ring
    _ ≤ A ^ (2 * K) := Nat.pow_le_pow_right hA (by omega)

lemma Sd_Se_disjoint {N p : ℕ} (h1 : p ∈ Sd A N) (h2 : p ∈ Se A N) : False :=
  (mem_Se.mp h2).1.2 (mem_Sd.mp h1).2

end MemberDvd

/-- Distance from one of a sum of two fractions. -/
lemma one_div_le_abs {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : (a:ℚ) / b + c / d ≠ 1) :
    1 / ((b:ℚ) * d) ≤ |(a:ℚ) / b + c / d - 1| := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have he : (a:ℚ) / b + c / d - 1 = (((a * d + c * b : ℤ) - b * d : ℤ) : ℚ) / ((b:ℚ) * d) := by
    push_cast; field_simp
  set z : ℤ := (a * d + c * b : ℤ) - b * d
  have hz : z ≠ 0 := by
    intro hz; apply h
    have : (a:ℚ) / b + c / d - 1 = 0 := by rw [he, hz]; simp
    linarith
  rw [he, abs_div, abs_of_pos (mul_pos hb' hd')]
  apply div_le_div_of_nonneg_right _ (mul_pos hb' hd').le
  have : (1:ℤ) ≤ |z| := Int.one_le_abs hz
  exact_mod_cast this

lemma prod_odd' {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ p ∈ s, Odd (f p)) : Odd (∏ p ∈ s, f p) :=
  Finset.prod_induction f Odd (fun _ _ ha hb => ha.mul hb) odd_one h


lemma g_lt_one {x : ℕ} (hx : 1 < x) : g x < 1 := by
  unfold g
  rw [div_lt_one (sigma_pos' (by omega))]
  have h : x + 1 ≤ σ 1 x := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, add_comm x 1]
    apply Nat.add_le_add_right
    exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hx)
  exact_mod_cast (by omega : x < σ 1 x)

section Final
variable {A : ℕ}

lemma Sd_eq_of_empty {N : ℕ} (he : Se A N = ∅) (hf : Sf A N = ∅) :
    Sd A N = N.primeFactors := by
  ext p
  rw [mem_Sd]
  refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
  by_contra hb
  by_cases hpA : p < A
  · have : p ∈ Se A N := mem_Se.mpr ⟨⟨hp, hb⟩, hpA⟩
    rw [he] at this; exact notMem_empty _ this
  · have : p ∈ Sf A N := mem_Sf.mpr ⟨⟨hp, hb⟩, hpA⟩
    rw [hf] at this; exact notMem_empty _ this

lemma g_le_T {N : ℕ} (hN : N ≠ 0) (he : Se A N = ∅) : g N ≤ T A N := by
  rw [g_split hN, T, g_dpart, he, prod_empty, prod_empty, mul_one]
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => g_nonneg _)
  exact prod_le_one₀ (fun _ _ => g_nonneg _) fun p hp => g_le_one (blk_pos (prime_of_Sf hp))

lemma g_lt_T {N : ℕ} (hN : N ≠ 0) (he : Se A N = ∅) (hf : (Sf A N).Nonempty) :
    g N < T A N := by
  rw [g_split hN, T, g_dpart, he, prod_empty, prod_empty, mul_one]
  apply mul_lt_of_lt_one_right (prod_pos fun p hp => g_pos (blk_pos (prime_of_Sd hp)))
  obtain ⟨p, hp⟩ := hf
  rw [← mul_prod_erase _ _ hp]
  have hp' := prime_of_Sf hp
  have h1 : 1 < blk N p := by
    unfold blk
    have : 1 ≤ N.factorization p :=
      (hp'.dvd_iff_one_le_factorization hN).mp
        (Nat.dvd_of_mem_primeFactors (mem_Sf.mp hp).1.1)
    exact Nat.one_lt_pow (by omega) hp'.one_lt
  have hlt := g_lt_one h1
  have hle : ∏ q ∈ (Sf A N).erase p, g (blk N q) ≤ 1 :=
    prod_le_one₀ (fun _ _ => g_nonneg _) fun q hq =>
      g_le_one (blk_pos (prime_of_Sf (mem_of_mem_erase hq)))
  have h0 : 0 ≤ ∏ q ∈ (Sf A N).erase p, g (blk N q) := prod_nonneg fun _ _ => g_nonneg _
  calc g (blk N p) * ∏ q ∈ (Sf A N).erase p, g (blk N q) ≤ g (blk N p) * 1 :=
        mul_le_mul_of_nonneg_left hle (g_nonneg _)
    _ < 1 := by rw [mul_one]; exact hlt

end Final

/-! ### The pair -/

section Pair

variable {m n K A : ℕ}

/-- The hypotheses on the pair, at a scale `A` with gap up to `A^(6K)`. -/
structure Setting (m n K A : ℕ) : Prop where
  odd : Odd m
  even : Even n
  n0 : n ≠ 0
  sm : σ 1 m = m + n
  sn : σ 1 n = m + n
  card : #(m * n).primeFactors ≤ K
  two : 2 ^ (n.factorization 2 + 1) ≤ A
  gapm : Gap A (A ^ (6 * K)) m
  gapn : Gap A (A ^ (6 * K)) n

namespace Setting

variable (S : Setting m n K A)
include S

lemma m0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero S.odd)

lemma k_pos : 1 ≤ n.factorization 2 := by
  have h2 : 2 ∣ n := even_iff_two_dvd.mp S.even
  have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two S.n0).mp h2
  exact this

lemma A4 : 4 ≤ A := by
  have := S.two
  have h : 2 ^ 2 ≤ 2 ^ (n.factorization 2 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := S.k_pos; omega)
  omega

lemma K1 : 1 ≤ K := by
  have h2 : 2 ∈ (m * n).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_mul_of_dvd_right (even_iff_two_dvd.mp S.even) _,
      mul_ne_zero S.m0 S.n0⟩
  have := S.card
  have : 0 < #(m * n).primeFactors := card_pos.mpr ⟨2, h2⟩
  omega

lemma cardm : #m.primeFactors ≤ K :=
  le_trans (card_le_card (by rw [Nat.primeFactors_mul S.m0 S.n0]; exact subset_union_left))
    S.card
lemma cardn : #n.primeFactors ≤ K :=
  le_trans (card_le_card (by rw [Nat.primeFactors_mul S.m0 S.n0]; exact subset_union_right))
    S.card

lemma sum_odd : Odd (m + n) := S.odd.add_even S.even

lemma g_sum : g m + g n = 1 := by
  unfold g
  rw [S.sm, S.sn, ← add_div]
  have : ((m + n : ℕ) : ℚ) ≠ 0 := by
    have := S.sum_odd.pos; exact_mod_cast this.ne'
  push_cast at this ⊢
  exact div_self this

lemma odd_sigma_dpart_m : Odd (σ 1 (dpart A m)) :=
  Odd.of_dvd_nat (S.sm ▸ S.sum_odd) (sigma_dpart_dvd S.m0)
lemma odd_sigma_dpart_n : Odd (σ 1 (dpart A n)) :=
  Odd.of_dvd_nat (S.sn ▸ S.sum_odd) (sigma_dpart_dvd S.n0)

lemma two_mem_Sd : 2 ∈ Sd A n := by
  rw [mem_Sd, Nat.mem_primeFactors]
  refine ⟨⟨Nat.prime_two, even_iff_two_dvd.mp S.even, S.n0⟩, ?_⟩
  unfold blk
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)) S.two

lemma odd_of_Se_m {p : ℕ} (hp : p ∈ Se A m) : Odd p := by
  have hp' := (mem_Se.mp hp).1.1
  exact Odd.of_dvd_nat S.odd (Nat.dvd_of_mem_primeFactors hp')

lemma odd_of_Se_n {p : ℕ} (hp : p ∈ Se A n) : Odd p := by
  rcases (prime_of_Se hp).eq_two_or_odd' with rfl | h
  · exact (Sd_Se_disjoint S.two_mem_Sd hp).elim
  · exact h

lemma odd_bden_m : Odd (bden A m) := by
  unfold bden
  exact S.odd_sigma_dpart_m.mul (prod_odd' (fun p hp => S.odd_of_Se_m hp))

lemma odd_bden_n : Odd (bden A n) := by
  unfold bden
  exact S.odd_sigma_dpart_n.mul (prod_odd' (fun p hp => S.odd_of_Se_n hp))

lemma even_anum_n : Even (anum A n) := by
  unfold anum
  apply Even.mul_right
  rw [even_iff_two_dvd]
  refine dvd_trans ?_ (dvd_prod_of_mem _ S.two_mem_Sd)
  unfold blk
  exact dvd_pow_self 2 (by have := S.k_pos; omega)

lemma one_le_pow_six : 1 ≤ A ^ (6 * K) := Nat.one_le_pow _ _ (by have := S.A4; omega)

/-- The truncations sum to one exactly. -/
lemma T_sum : T A m + T A n = 1 := by
  by_contra h
  have hB := S.one_le_pow_six
  obtain ⟨lm, um⟩ := member_bounds S.m0 S.cardm hB S.gapm
  obtain ⟨ln, un⟩ := member_bounds S.n0 S.cardn hB S.gapn
  have hgs := S.g_sum
  set Bq : ℚ := ((A ^ (6 * K) : ℕ) : ℚ) with hBq
  have hBpos : (0:ℚ) < Bq := by rw [hBq]; exact_mod_cast hB
  set δ : ℚ := ((2:ℚ) ^ K - 1) / Bq
  have hK2 : (1:ℚ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hδ : 0 ≤ δ := div_nonneg (by linarith) hBpos.le
  have tm0 := T_nonneg (A := A) m
  have tm1 := T_le_one (A := A) m
  have tn0 := T_nonneg (A := A) n
  have tn1 := T_le_one (A := A) n
  have e1 : T A m * δ ≤ δ := by nlinarith
  have e2 : T A n * δ ≤ δ := by nlinarith
  have habs : |T A m + T A n - 1| ≤ 2 * δ := by
    rw [abs_le]; constructor <;> nlinarith
  rw [T_eq, T_eq] at h habs
  have hlow := one_div_le_abs (bden_pos m) (bden_pos n) h
  set bm := bden A m
  set bn := bden A n
  have hbm : (0:ℚ) < bm := by exact_mod_cast bden_pos (A := A) m
  have hbn : (0:ℚ) < bn := by exact_mod_cast bden_pos (A := A) n
  have hA1 : 1 ≤ A := by have := S.A4; omega
  have hQ : (bm : ℚ) * bn ≤ ((A ^ (4 * K) : ℕ) : ℚ) := by
    have h1 := bden_le (A := A) hA1 S.cardm
    have h2 := bden_le (A := A) hA1 S.cardn
    have : bm * bn ≤ A ^ (2 * K) * A ^ (2 * K) := Nat.mul_le_mul h1 h2
    rw [← pow_add] at this
    have : bm * bn ≤ A ^ (4 * K) := by rwa [show 2 * K + 2 * K = 4 * K by ring] at this
    exact_mod_cast this
  have h2K : (2:ℚ) ^ (K + 1) ≤ ((A ^ (2 * K) : ℕ) : ℚ) := by
    have : 2 ^ (K + 1) ≤ A ^ (2 * K) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by have := S.K1; omega))
        (Nat.pow_le_pow_left (by have := S.A4; omega) _)
    exact_mod_cast this
  -- combine
  have hQpos : (0:ℚ) < bm * bn := mul_pos hbm hbn
  have key : Bq ≤ 2 * ((2:ℚ) ^ K - 1) * (bm * bn) := by
    have := le_trans hlow habs
    rw [div_le_iff₀ hQpos] at this
    have h' : 1 ≤ 2 * δ * (bm * bn) := by linarith
    have : 2 * δ * (bm * bn) = 2 * ((2:ℚ) ^ K - 1) * (bm * bn) / Bq := by
      simp only [δ]; ring
    rw [this, le_div_iff₀ hBpos] at h'
    linarith
  have hsplit : Bq = ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) := by
    rw [hBq, ← Nat.cast_mul, ← pow_add]; congr 2; ring
  have hlt : 2 * ((2:ℚ) ^ K - 1) < 2 ^ (K + 1) := by rw [pow_succ]; linarith
  have : 2 * ((2:ℚ) ^ K - 1) * (bm * bn) < ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) := by
    calc 2 * ((2:ℚ) ^ K - 1) * (bm * bn) < 2 ^ (K + 1) * (bm * bn) :=
          mul_lt_mul_of_pos_right hlt hQpos
      _ ≤ ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) :=
          mul_le_mul h2K hQ hQpos.le (by positivity)
  linarith

/-- The cleared identity. -/
lemma eqn : anum A m * bden A n + anum A n * bden A m = bden A m * bden A n := by
  have h := S.T_sum
  rw [T_eq, T_eq] at h
  have hbm : ((bden A m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (bden_pos (A := A) m).ne'
  have hbn : ((bden A n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (bden_pos (A := A) n).ne'
  field_simp at h
  have h' : anum A m * bden A n + bden A m * anum A n = bden A m * bden A n := by exact_mod_cast h
  rw [mul_comm (bden A m) (anum A n)] at h'
  exact h'

/-- Parity at 2 forbids large blocks at small primes in the odd member. -/
lemma Se_m_empty : Se A m = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
  have hpe : Even (p - 1) := Nat.Odd.sub_odd (S.odd_of_Se_m hp) odd_one
  have ham : Even (anum A m) := by
    unfold anum
    apply Even.mul_left
    rw [even_iff_two_dvd] at hpe ⊢
    exact dvd_trans hpe (dvd_prod_of_mem _ hp)
  have hl : Even (anum A m * bden A n + anum A n * bden A m) :=
    (ham.mul_right _).add (S.even_anum_n.mul_right _)
  rw [S.eqn] at hl
  exact (Nat.not_even_iff_odd.mpr (S.odd_bden_m.mul S.odd_bden_n)) hl

/-- The largest prime of a large block at a small prime in the even member. -/
lemma Se_n_empty : Se A n = ∅ := by
  by_contra hne
  have hSe : (Se A n).Nonempty := nonempty_iff_ne_empty.mpr hne
  set P := (Se A n).max' hSe with hPdef
  have hPmem : P ∈ Se A n := max'_mem _ _
  have hP : P.Prime := prime_of_Se hPmem
  have hPm := mem_Se.mp hPmem
  have hPA : P < A := hPm.2
  have hBn : A ^ (6 * K) ≤ blk n P := blk_ge_of_not_lt S.gapn hPm.1.1 hPm.1.2
  -- the equation with the odd member truncated to its small part
  have he := S.eqn
  have hm0 := S.Se_m_empty
  simp only [anum, bden, hm0, prod_empty, mul_one] at he
  set c := σ 1 (dpart A m)
  set dm := dpart A m
  set an := dpart A n * ∏ p ∈ Se A n, (p - 1)
  set bn := σ 1 (dpart A n) * ∏ p ∈ Se A n, p
  -- P does not divide the numerator of the even member
  have hPan : ¬ P ∣ an := by
    intro hdiv
    rcases (Nat.Prime.dvd_mul hP).mp hdiv with h | h
    · obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finsetProd_iff hP.prime _).mp h
      have hq' := prime_of_Sd hq
      have : P = q := (Nat.prime_dvd_prime_iff_eq hP hq').mp (hP.dvd_of_dvd_pow hPq)
      exact Sd_Se_disjoint (this ▸ hq) hPmem
    · obtain ⟨p, hp, hPp⟩ := (Prime.dvd_finsetProd_iff hP.prime _).mp h
      have hle : p ≤ P := le_max' _ _ hp
      have hp2 := (prime_of_Se hp).two_le
      have := Nat.le_of_dvd (by omega) hPp
      omega
  have hPbn : P ∣ bn := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hPmem) _
  -- the odd member's exponent at P
  set v := m.factorization P
  have hdm : P ^ v ∣ dm := by
    by_cases hmP : P ∈ m.primeFactors
    · have hsd : P ∈ Sd A m := by
        rw [mem_Sd]; refine ⟨hmP, ?_⟩
        by_contra hb
        have : P ∈ Se A m := mem_Se.mpr ⟨⟨hmP, hb⟩, hPA⟩
        rw [hm0] at this; exact absurd this (notMem_empty _)
      exact dvd_prod_of_mem (fun p => blk m p) hsd
    · have : v = 0 := Finsupp.notMem_support_iff.mp hmP
      rw [this, pow_zero]; exact one_dvd _
  have hcd : dm ≤ c := self_le_sigma (dpart_pos m)
  have hlin : c * an = bn * (c - dm) := by
    rw [Nat.mul_sub]
    have h1 : dm * bn + an * c = c * bn := he
    have h2 : an * c = c * bn - dm * bn := by omega
    rw [mul_comm c an, h2, mul_comm bn c, mul_comm bn dm]
  have hind : ∀ j ≤ v + 1, P ^ j ∣ c := by
    intro j
    induction j with
    | zero => intro _; exact (pow_zero P).symm ▸ one_dvd c
    | succ j ih =>
      intro hj
      have hc := ih (by omega)
      have hd : P ^ j ∣ dm := dvd_trans (pow_dvd_pow P (by omega)) hdm
      have h1 : P ^ (j + 1) ∣ bn * (c - dm) := by
        rw [pow_succ, mul_comm]; exact mul_dvd_mul hPbn (Nat.dvd_sub hc hd)
      rw [← hlin] at h1
      have hcop : Nat.Coprime (P ^ (j + 1)) an :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hP).mpr hPan)
      exact hcop.dvd_of_dvd_mul_right h1
  have hPc := hind (v + 1) le_rfl
  have hPsum : P ^ (v + 1) ∣ m + n := S.sm ▸ dvd_trans hPc (sigma_dpart_dvd S.m0)
  -- the even member has a deeper block at P
  have hPv : P ^ v < A := by
    by_cases hmP : P ∈ m.primeFactors
    · have hsd : P ∈ Sd A m := by
        rw [mem_Sd]; refine ⟨hmP, ?_⟩
        by_contra hb
        have : P ∈ Se A m := mem_Se.mpr ⟨⟨hmP, hb⟩, hPA⟩
        rw [hm0] at this; exact absurd this (notMem_empty _)
      exact (mem_Sd.mp hsd).2
    · have : v = 0 := Finsupp.notMem_support_iff.mp hmP
      rw [this, pow_zero]; have := S.A4; omega
  have hAB : A ≤ A ^ (6 * K) := by
    have := S.K1
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (6 * K) := Nat.pow_le_pow_right (by have := S.A4; omega) (by omega)
  have hvn : v < n.factorization P := by
    have : P ^ v < P ^ n.factorization P := by unfold blk at hBn; omega
    exact (Nat.pow_lt_pow_iff_right hP.one_lt).mp this
  have hPn : P ^ (v + 1) ∣ n :=
    dvd_trans (pow_dvd_pow P hvn) (Nat.ordProj_dvd n P)
  have hPm : P ^ (v + 1) ∣ m := (Nat.dvd_add_left hPn).mp hPsum
  have := (hP.pow_dvd_iff_le_factorization S.m0).mp hPm
  omega

lemma Sf_m_empty : Sf A m = ∅ := by
  by_contra hne
  have h1 := g_lt_T S.m0 S.Se_m_empty (nonempty_iff_ne_empty.mpr hne)
  have h2 := g_le_T S.n0 S.Se_n_empty
  have := S.g_sum; have := S.T_sum; linarith

lemma Sf_n_empty : Sf A n = ∅ := by
  by_contra hne
  have h1 := g_lt_T S.n0 S.Se_n_empty (nonempty_iff_ne_empty.mpr hne)
  have h2 := g_le_T S.m0 S.Se_m_empty
  have := S.g_sum; have := S.T_sum; linarith

lemma le_of_small {N : ℕ} (hN : N ≠ 0) (he : Se A N = ∅) (hf : Sf A N = ∅)
    (hK : #N.primeFactors ≤ K) : N ≤ A ^ K := by
  have hd : dpart A N = N := by
    rw [dpart, Sd_eq_of_empty he hf, prod_blk_primeFactors hN]
  rw [← hd]
  refine le_trans dpart_le (Nat.pow_le_pow_right (by have := S.A4; omega) ?_)
  rw [Sd_eq_of_empty he hf]; exact hK

/-- The conclusion at a scale with a gap. -/
theorem lt_pow : m + n < A ^ (6 * K) := by
  have h1 := S.le_of_small S.m0 S.Se_m_empty S.Sf_m_empty S.cardm
  have h2 := S.le_of_small S.n0 S.Se_n_empty S.Sf_n_empty S.cardn
  have hA := S.A4
  have hK := S.K1
  calc m + n ≤ 2 * A ^ K := by omega
    _ < A * A ^ K := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = A ^ (K + 1) := by ring
    _ ≤ A ^ (6 * K) := Nat.pow_le_pow_right (by omega) (by omega)

end Setting
end Pair

/-! ### Choosing the scale -/

/-- The scales `2^((k+1)(6K)^j)`. -/
def thr (k K j : ℕ) : ℕ := 2 ^ ((k + 1) * (6 * K) ^ j)

lemma thr_succ (k K j : ℕ) : thr k K (j + 1) = thr k K j ^ (6 * K) := by
  unfold thr; rw [← pow_mul, pow_succ, mul_assoc]

lemma thr_mono {k K i j : ℕ} (hK : 1 ≤ K) (h : i ≤ j) : thr k K i ≤ thr k K j := by
  unfold thr
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

/-- Among `3K + 1` consecutive scale intervals one misses a set of at most `3K` numbers. -/
lemma exists_gap {k K : ℕ} (hK : 1 ≤ K) (V : Finset ℕ) (hV : #V ≤ 3 * K) :
    ∃ j ≤ 3 * K, ∀ v ∈ V, ¬ (thr k K j ≤ v ∧ v < thr k K (j + 1)) := by
  by_contra hc
  push Not at hc
  choose f hfV hf using hc
  have hinj : Set.InjOn (fun j : ℕ => if h : j ≤ 3 * K then f j h else 0)
      (range (3 * K + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ 3 * K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj' : j ≤ 3 * K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [hi', hj', dite_true] at hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have a := (hf i hi').2
      have b := (hf j hj').1
      have := thr_mono (k := k) hK (show i + 1 ≤ j by omega)
      rw [hij] at a; omega
    · have a := (hf j hj').2
      have b := (hf i hi').1
      have := thr_mono (k := k) hK (show j + 1 ≤ i by omega)
      rw [← hij] at a; omega
  have hmaps : ∀ j ∈ range (3 * K + 1), (fun j : ℕ => if h : j ≤ 3 * K then f j h else 0) j ∈ V := by
    intro j hj
    have hj' : j ≤ 3 * K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [hj', dite_true]; exact hfV j hj'
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at this
  omega

/-- **Effective size of the power of two.** For an opposite-parity amicable pair
with `ω(mn) ≤ K`, `m + n < 2^((v₂(n) + 1)(6K)^(3K+1))`. No coprimality,
exponent or shape restriction. -/
theorem sum_lt_two_pow {m n K : ℕ} (hm : Odd m) (hn : Even n) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n) (hK : #(m * n).primeFactors ≤ K) :
    m + n < 2 ^ ((n.factorization 2 + 1) * (6 * K) ^ (3 * K + 1)) := by
  set k := n.factorization 2
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have hK1 : 1 ≤ K := by
    have h2 : 2 ∈ (m * n).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, dvd_mul_of_dvd_right (even_iff_two_dvd.mp hn) _, mul_ne_zero hm0 hn0⟩
    have : 0 < #(m * n).primeFactors := card_pos.mpr ⟨2, h2⟩
    omega
  set P := (m * n).primeFactors
  set V := P ∪ P.image (blk m) ∪ P.image (blk n)
  have hV : #V ≤ 3 * K := by
    calc #V ≤ #(P ∪ P.image (blk m)) + #(P.image (blk n)) := card_union_le _ _
      _ ≤ (#P + #(P.image (blk m))) + #(P.image (blk n)) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (#P + #P) + #P := Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
      _ ≤ 3 * K := by omega
  obtain ⟨j, hj, hgap⟩ := exists_gap (k := k) hK1 V hV
  have hsub : ∀ {N : ℕ}, N.primeFactors ⊆ P → (∀ p ∈ P, blk N p ∈ V) →
      Gap (thr k K j) (thr k K j ^ (6 * K)) N := by
    intro N hN hb p hp
    rw [← thr_succ]
    exact ⟨hgap _ (hb p (hN hp)), hgap _ (mem_union_left _ (mem_union_left _ (hN hp)))⟩
  have hPm : m.primeFactors ⊆ P := by
    simp only [P, Nat.primeFactors_mul hm0 hn0]; exact subset_union_left
  have hPn : n.primeFactors ⊆ P := by
    simp only [P, Nat.primeFactors_mul hm0 hn0]; exact subset_union_right
  have S : Setting m n K (thr k K j) :=
    { odd := hm, even := hn, n0 := hn0, sm := h1, sn := h2, card := hK
      two := by
        unfold thr
        apply Nat.pow_le_pow_right (by norm_num)
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      gapm := hsub hPm fun p hp => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))
      gapn := hsub hPn fun p hp => mem_union_right _ (mem_image_of_mem _ hp) }
  have := S.lt_pow
  rw [← thr_succ] at this
  exact lt_of_lt_of_le this (thr_mono hK1 (by omega))

/-- The same bound with `padicValNat`. -/
theorem sum_lt_two_pow' {m n K : ℕ} (hm : Odd m) (hn : Even n) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n) (hK : #(m * n).primeFactors ≤ K) :
    m + n < 2 ^ ((padicValNat 2 n + 1) * (6 * K) ^ (3 * K + 1)) := by
  rw [← Nat.factorization_def n Nat.prime_two]
  exact sum_lt_two_pow hm hn hn0 h1 h2 hK

/-- Logarithmic form: `log(m+n) < (v₂(n)+1)(6K)^(3K+1) log 2`, so
`v₂(n) ≥ c_K log(m+n) - 1` with `c_K = 1/((6K)^(3K+1) log 2)`. -/
theorem log_sum_lt {m n K : ℕ} (hm : Odd m) (hn : Even n) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n) (hK : #(m * n).primeFactors ≤ K) :
    Real.log (m + n) <
      ((padicValNat 2 n + 1) * (6 * K) ^ (3 * K + 1) : ℕ) * Real.log 2 := by
  have h := sum_lt_two_pow' hm hn hn0 h1 h2 hK
  have hpos : (0:ℝ) < m + n := by
    have : 0 < m + n := by omega
    exact_mod_cast this
  rw [← Real.log_pow]
  apply Real.log_lt_log hpos
  exact_mod_cast h

/-- At a fixed power of two and bounded `ω`, there are finitely many pairs. -/
theorem finite_at_level (K k : ℕ) :
    {mn : ℕ × ℕ | Odd mn.1 ∧ Even mn.2 ∧ mn.2 ≠ 0 ∧ σ 1 mn.1 = mn.1 + mn.2 ∧
      σ 1 mn.2 = mn.1 + mn.2 ∧ #(mn.1 * mn.2).primeFactors ≤ K ∧
      mn.2.factorization 2 = k}.Finite := by
  set C := 2 ^ ((k + 1) * (6 * K) ^ (3 * K + 1))
  apply ((Set.finite_Iio C).prod (Set.finite_Iio C)).subset
  rintro ⟨m, n⟩ ⟨hm, hn, hn0, h1, h2, hK, hk⟩
  have := sum_lt_two_pow hm hn hn0 h1 h2 hK
  rw [hk] at this
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

end AmicableBoundedOmega.TwoAdic
