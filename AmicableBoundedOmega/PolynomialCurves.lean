module

public import AmicableBoundedOmega.AffineLineEnds
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial curves through the open specified by the endpoint tests

The four scalar factors give the ratios of member to divisor sum for the
fixed odd parts. The coordinate for the 2-block is x = 2^(k+1).
An exponent may be zero on either side. The formulas are cleared of
denominators so the argument applies to curves through the interior zeros.
-/

open Polynomial Finset

namespace AmicableBoundedOmega.AffineLine

variable {ι R S : Type*}

section Blocks

variable [CommSemiring R]

/-- The variable part of a member after retaining the given indices. -/
def blocks (s : Finset ι) (e : ι → ℕ) (p : ι → R) : R :=
  ∏ i ∈ s, p i ^ e i

/-- The corresponding product of geometric sums. -/
def sums (s : Finset ι) (e : ι → ℕ) (p : ι → R) : R :=
  ∏ i ∈ s, ∑ j ∈ range (e i + 1), p i ^ j

/-- Cleared identity for the two ratios, including a factor x/(2w)
on the second side. At a moving 2-block's pole we set x = w = 1. -/
def balance (s : Finset ι) (e f : ι → ℕ) (a b c d x w : R) (p : ι → R) : Prop :=
  (a * blocks s e p) * (2 * w * (d * sums s f p)) +
    (x * (c * blocks s f p)) * (b * sums s e p) =
    (b * sums s e p) * (2 * w * (d * sums s f p))

end Blocks

variable [CommRing R] [CommRing S]

/-- The reciprocal-abundancy identity, with the 2-block present. -/
def Equation (s : Finset ι) (e f : ι → ℕ) (a b c d x : R) (p : ι → R) : Prop :=
  balance s e f a b c d x (x-1) p

/-- Exclude both kinds of endpoint equality. When the 2-block is fixed
at least one other coordinate must move. -/
def Good [DecidableEq ι] (s : Finset ι) (e f : ι → ℕ) (a b c d x : R) (p : ι → R) : Prop :=
  (∀ I ⊆ s, I.Nonempty → ¬ Equation (s \ I) e f a b c d x p) ∧
    (∀ I ⊆ s, ¬ balance (s \ I) e f a b c d 1 1 p)

theorem Equation.map {s : Finset ι} {e f : ι → ℕ} {a b c d x : R} {p : ι → R}
    (h : Equation s e f a b c d x p) (φ : R →+* S) :
    Equation s e f (φ a) (φ b) (φ c) (φ d) (φ x) (fun i => φ (p i)) := by
  unfold Equation balance blocks sums at *
  simpa only [map_mul, map_add, map_prod, map_pow, map_sum, map_sub, map_one, map_ofNat]
    using congrArg φ h

theorem Good.map [DecidableEq ι] {s : Finset ι} {e f : ι → ℕ} {a b c d x : R} {p : ι → R}
    (h : Good s e f a b c d x p) (φ : R →+* S) (hφ : Function.Injective φ) :
    Good s e f (φ a) (φ b) (φ c) (φ d) (φ x) (fun i => φ (p i)) := by
  constructor
  · intro I hi hn he
    apply h.1 I hi hn
    unfold Equation balance blocks sums at *
    apply hφ
    simpa only [map_mul, map_add, map_prod, map_pow, map_sum, map_sub, map_one, map_ofNat] using he
  · intro I hi he
    apply h.2 I hi
    unfold balance blocks sums at *
    apply hφ
    simpa only [map_mul, map_add, map_prod, map_pow, map_sum, map_one, map_ofNat] using he

variable {K : Type*} [Field K]

private theorem of_degree_zero {q : K[X]} (h : ¬ 0 < q.natDegree) :
    q = C (q.eval 0) := by
  rw [← coeff_zero_eq_eval_zero]
  exact eq_C_of_natDegree_eq_zero (by omega)

private theorem split_product [DecidableEq ι] {s I : Finset ι} (hi : I ⊆ s)
    {p : ι → K[X]} (hc : ∀ i ∈ s \ I, p i = C ((p i).eval 0)) (e : ι → ℕ) :
    blocks s e p = C (blocks (s \ I) e (fun i => (p i).eval 0)) * blocks I e p ∧
    sums s e p = C (sums (s \ I) e (fun i => (p i).eval 0)) * sums I e p := by
  constructor
  · unfold blocks
    rw [← prod_sdiff (f := fun i => p i ^ e i) hi, map_prod]
    congr 1
    exact prod_congr rfl fun i h => by rw [map_pow, ← hc i h]
  · unfold sums
    rw [← prod_sdiff (f := fun i => ∑ j ∈ range (e i + 1), p i ^ j) hi, map_prod]
    congr 1
    apply prod_congr rfl
    intro i h
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [map_pow, ← hc i h]

/-- With the nonconstant prime slots separated, remove their blocks,
and remove any matching leading terms in the 2-block. -/
private theorem remove_matching [DecidableEq ι] {s I : Finset ι} {e f : ι → ℕ}
    {a b c d x w : K} {p : ι → K[X]} {u v : K[X]} (hi : I ⊆ s)
    (hc : ∀ i ∈ s \ I, p i = C ((p i).eval 0)) (hm : ∀ i ∈ I, 0 < (p i).natDegree)
    (huv : Matched u v)
    (h : balance s e f (C a) (C b) (C c) (C d) (C x * u) (C w * v) p) :
    balance (s \ I) e f a b c d x w (fun i => (p i).eval 0) := by
  have match_odd (g : ι → ℕ) : Matched (blocks I g p) (sums I g p) :=
    product I _ _ fun i h => prime_block (hm i h) _
  unfold balance at *
  rw [(split_product hi hc e).1, (split_product hi hc e).2,
      (split_product hi hc f).1, (split_product hi hc f).2] at h
  apply end_identity (match_odd e) (huv.mul (match_odd f))
  simp only [map_mul, C_ofNat]
  convert h using 1 <;> ring

/-- Every polynomial trajectory through the good locus is constant on
the 2-block and on all indexed prime slots, over an arbitrary field. -/
theorem polynomial_constant [DecidableEq ι] (s : Finset ι) (e f : ι → ℕ)
    (a b c d : K) (x : K[X]) (p : ι → K[X])
    (hid : Equation s e f (C a) (C b) (C c) (C d) x p)
    (hop : Good s e f a b c d (x.eval 0) (fun i => (p i).eval 0)) :
    x = C (x.eval 0) ∧ ∀ i ∈ s, p i = C ((p i).eval 0) := by
  let I := s.filter fun i => 0 < (p i).natDegree
  have hi : I ⊆ s := filter_subset _ _
  have hm : ∀ i ∈ I, 0 < (p i).natDegree := fun _ h => (mem_filter.mp h).2
  have hc : ∀ i ∈ s \ I, p i = C ((p i).eval 0) := by
    intro i h
    obtain ⟨hs, hn⟩ := mem_sdiff.mp h
    exact of_degree_zero fun hpos => hn (mem_filter.mpr ⟨hs, hpos⟩)
  by_cases h : 0 < x.natDegree
  · exfalso
    apply hop.2 I hi
    apply remove_matching hi hc hm (two_block h)
    simpa only [Equation, C_1, one_mul] using hid
  · have hx := of_degree_zero h
    refine ⟨hx, fun i hs => hc i (mem_sdiff.mpr ⟨hs, ?_⟩)⟩
    intro hI
    apply hop.1 I hi ⟨i, hI⟩
    have h11 : Matched (1 : K[X]) 1 := ⟨one_ne_zero, rfl, rfl⟩
    apply remove_matching hi hc hm h11
    unfold Equation at hid
    rw [mul_one, mul_one, map_sub, C_1, ← hx]
    exact hid


section Arithmetic

open ArithmeticFunction

variable {s : Finset ι} {p : ι → ℕ}

private theorem prime_coprime (hp : ∀ i ∈ s, (p i).Prime)
    (hinj : Set.InjOn p s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    (p i).Coprime (p j) :=
  (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr fun h => hne (hinj hi hj h)

private theorem actual_sigma (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    {u : ℕ} {e : ι → ℕ} (hu : u.Coprime (blocks s e p)) :
    sigma 1 (u * blocks s e p) = sigma 1 u * sums s e p := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hu]
  have h : (s : Set ι).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e i)) :=
    fun _ hi _ hj hn => (prime_coprime hp hinj hi hj hn).pow _ _
  unfold blocks sums
  rw [isMultiplicative_sigma.map_prod _ _ h]
  exact congrArg (sigma 1 u * ·) (prod_congr rfl fun i hi => sigma_one_apply_prime_pow (hp i hi))

private theorem blocks_cut [DecidableEq ι] (u : ℕ) (e : ι → ℕ) (p : ι → ℕ)
    {I : Finset ι} (hi : I ⊆ s) :
    u * blocks s e p = u * blocks (s \ I) e p * blocks I e p := by
  rw [mul_assoc, show blocks (s \ I) e p * blocks I e p = blocks s e p from prod_sdiff hi]

private theorem cut [DecidableEq ι] (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    {u : ℕ} {e : ι → ℕ} (hu : u.Coprime (blocks s e p)) {I : Finset ι} (hi : I ⊆ s) :
    (u * blocks (s \ I) e p).Coprime (blocks I e p) ∧
      sigma 1 (u * blocks (s \ I) e p) = sigma 1 u * sums (s \ I) e p := by
  have he : blocks (s \ I) e p * blocks I e p = blocks s e p := prod_sdiff hi
  rw [← he, Nat.coprime_mul_iff_right] at hu
  refine ⟨Nat.coprime_mul_iff_left.mpr ⟨hu.2, ?_⟩, actual_sigma
    (fun i h => hp i (sdiff_subset h)) (hinj.mono (Finset.coe_subset.mpr sdiff_subset)) hu.1⟩
  apply Nat.coprime_prod_left_iff.mpr
  intro i h
  obtain ⟨hi', hx⟩ := mem_sdiff.mp h
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  exact (prime_coprime hp hinj hi' (hi hj) (by rintro rfl; exact hx hj)).pow _ _

private theorem nontrivial (hp : ∀ i ∈ s, (p i).Prime) {I : Finset ι} (hi : I ⊆ s)
    {e : ι → ℕ} {i : ι} (hI : i ∈ I) (he : 0 < e i) :
    1 < blocks I e p := by
  have hpos : 0 < blocks I e p := prod_pos fun j hj => pow_pos (hp j (hi hj)).pos _
  exact (hp i (hi hI)).one_lt.trans_le ((Nat.le_self_pow he.ne' _).trans
    (Nat.le_of_dvd hpos (dvd_prod_of_mem (fun j => p j ^ e j) hI)))

private theorem of_cast_balance [CharZero K] {a b c d x w : ℕ} {e f : ι → ℕ}
    (h : balance s e f (a : K) (b : K) (c : K) (d : K) (x : K) (w : K)
      (fun i => (p i : K))) :
    balance s e f a b c d x w p := by
  unfold balance blocks sums at *
  apply (Nat.cast_injective (R := K))
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, Nat.cast_add,
    Nat.cast_ofNat] using h

/-- Arithmetic points solve the cleared equation in characteristic zero. -/
theorem equation_of_pair [CharZero K] (s : Finset ι) (e f : ι → ℕ) (p : ι → ℕ)
    (a c k : ℕ) (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    (ha : a.Coprime (blocks s e p)) (hc : c.Coprime (blocks s f p))
    (hn : Odd (c * blocks s f p))
    (hs : sigma 1 (a * blocks s e p) = a * blocks s e p + 2^k * (c * blocks s f p))
    (ht : sigma 1 (2^k * (c * blocks s f p)) = a * blocks s e p + 2^k * (c * blocks s f p)) :
    Equation s e f (a : K) (sigma 1 a : ℕ) (c : K) (sigma 1 c : ℕ) (2^(k+1) : K)
      (fun i => (p i : K)) := by
  rw [actual_sigma hp hinj ha] at hs
  have ht2 : sigma 1 (2^k) + 1 = 2^(k+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
    simpa using Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^(k+1) from pow_pos (by decide : 0 < (2:ℕ)) (k+1))
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr hn).pow_left k),
    actual_sigma hp hinj hc] at ht
  have h2 : (2:K)^(k+1) - 1 = (sigma 1 (2^k) : ℕ) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast ht2.symm
  have hh : balance s e f a (sigma 1 a) c (sigma 1 c) (2^(k+1)) (sigma 1 (2^k)) p := by
    unfold balance
    rw [hs, mul_assoc 2 (sigma 1 (2^k)), ht, pow_succ]
    ring
  unfold Equation
  rw [h2]
  unfold balance blocks sums at *
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, Nat.cast_add,
    Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → K) hh

/-- Every arithmetic pair in this decomposition satisfies both families of
open conditions in characteristic zero. The two members may share factors.
Only coprimality *within* each member is needed. -/
theorem good_of_pair [DecidableEq ι] [CharZero K] (s : Finset ι) (e f : ι → ℕ) (p : ι → ℕ)
    (a c k : ℕ) (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    (he : ∀ i ∈ s, 0 < e i ∨ 0 < f i)
    (ha : a.Coprime (blocks s e p)) (hc : c.Coprime (blocks s f p))
    (hk : 0 < k) (hm : Odd (a * blocks s e p)) (hn : Odd (c * blocks s f p))
    (hs : sigma 1 (a * blocks s e p) = a * blocks s e p + 2^k * (c * blocks s f p))
    (ht : sigma 1 (2^k * (c * blocks s f p)) = a * blocks s e p + 2^k * (c * blocks s f p)) :
    Good s e f (a : K) (sigma 1 a : ℕ) (c : K) (sigma 1 c : ℕ) (2^(k+1) : K)
      (fun i => (p i : K)) := by
  have p2 : 0 < (2:ℕ)^k := pow_pos (by decide) _
  have t2 : sigma 1 (2^k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
    simp
  have div2 : (2^k).Coprime (c * blocks s f p) :=
    (Nat.coprime_two_left.mpr hn).pow_left _
  constructor
  · intro I hi hI hbad
    have ba := cut hp hinj ha hi
    have bc := cut hp hinj hc hi
    have em := blocks_cut a e p hi
    have en := blocks_cut c f p hi
    rw [em] at hm hs ht
    rw [en] at hn hs ht div2
    rw [Nat.coprime_mul_iff_right] at div2
    rw [← mul_assoc (2^k)] at hs ht
    have hmove : 1 < blocks I e p ∨ 1 < blocks I f p := by
      obtain ⟨i, hi'⟩ := hI
      exact (he i (hi hi')).imp (nontrivial hp hi hi') (nontrivial hp hi hi')
    have hlt := fixed_two (Nat.pos_of_mul_pos_right hm.pos)
      (Nat.mul_pos p2 (Nat.pos_of_mul_pos_right hn.pos))
      (Nat.pos_of_mul_pos_left hm.pos) (Nat.pos_of_mul_pos_left hn.pos) hmove ba.1
      (Nat.coprime_mul_iff_left.mpr ⟨div2.2, bc.1⟩) hs ht
    rw [isMultiplicative_sigma.map_mul_of_coprime div2.1, ba.2, bc.2, t2] at hlt
    unfold Equation at hbad
    have hbad' : balance (s \ I) e f a (sigma 1 a) c (sigma 1 c) (2^(k+1)) (2^(k+1)-1) p := by
      apply of_cast_balance (K := K)
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact hbad
    unfold balance at hbad'
    rw [pow_succ 2 k] at hbad' hlt
    nlinarith only [hlt, hbad']
  · intro I hi hbad
    have ba := cut hp hinj ha hi
    have bc := cut hp hinj hc hi
    have em := blocks_cut a e p hi
    have en := blocks_cut c f p hi
    have hdiv : sigma 1 (a * blocks (s \ I) e p) ∣ sigma 1 (a * blocks s e p) := by
      rw [em, isMultiplicative_sigma.map_mul_of_coprime ba.1]
      exact dvd_mul_right _ _
    have hodd := hn.of_dvd_nat (show c * blocks (s \ I) f p ∣ c * blocks s f p by
      rw [en]; exact dvd_mul_right _ _)
    have hne := moving_two hodd hm
      ((even_two.pow_of_ne_zero hk.ne').mul_right (c * blocks s f p)) hdiv hs
    rw [ba.2, bc.2] at hne
    have hbad' : balance (s \ I) e f a (sigma 1 a) c (sigma 1 c) 1 1 p := by
      apply of_cast_balance (K := K)
      simpa only [Nat.cast_one] using hbad
    exact hne (by simpa only [balance, one_mul, mul_one] using hbad')

end Arithmetic

end AmicableBoundedOmega.AffineLine
