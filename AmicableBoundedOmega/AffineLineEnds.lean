module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The two possible identities at the end of an affine line

A nonconstant polynomial parameter for a prime block has the same leading
term in the member and in its divisor sum. The moving power of two is paired
with its predecessor, after absorbing the extra 2 into the fixed coefficient.
The last two theorems exclude the resulting identities at arithmetic points.
The geometric steps are summarized in the README.
-/

open Polynomial Finset ArithmeticFunction

namespace AmicableBoundedOmega.AffineLine

variable {K : Type*} [Field K]

/-- Two nonzero polynomials with the same leading term. -/
structure Matched (p q : K[X]) : Prop where
  ne : p ≠ 0
  deg : p.natDegree = q.natDegree
  lc : p.leadingCoeff = q.leadingCoeff

theorem Matched.right {p q : K[X]} (h : Matched p q) : q ≠ 0 :=
  leadingCoeff_ne_zero.mp (h.lc ▸ leadingCoeff_ne_zero.mpr h.ne)

theorem Matched.mul {p q r s : K[X]} (h : Matched p q) (g : Matched r s) :
    Matched (p*r) (q*s) where
  ne := mul_ne_zero h.ne g.ne
  deg := by rw [natDegree_mul h.ne g.ne, natDegree_mul h.right g.right, h.deg, g.deg]
  lc := by rw [leadingCoeff_mul, leadingCoeff_mul, h.lc, g.lc]

/-- Includes exponent zero, for a slot absent from this member. -/
theorem prime_block {p : K[X]} (hp : 0 < p.natDegree) (e : ℕ) :
    Matched (p^e) (∑ j ∈ range (e+1), p^j) := by
  have hn : p ≠ 0 := by intro h; simp [h] at hp
  induction e with
  | zero => simp only [pow_zero, zero_add, sum_range_one]; exact ⟨one_ne_zero, rfl, rfl⟩
  | succ e ih =>
    have hlt : (∑ j ∈ range (e+1), p^j).natDegree < (p^(e+1)).natDegree := by
      rw [← ih.deg, natDegree_pow, natDegree_pow, Nat.add_mul, one_mul]
      omega
    rw [sum_range_succ _ (e+1)]
    exact ⟨pow_ne_zero _ hn, (natDegree_add_eq_right_of_natDegree_lt hlt).symm,
      (leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)).symm⟩

theorem two_block {p : K[X]} (hp : 0 < p.natDegree) : Matched p (p-1) := by
  have hlt : (1 : K[X]).natDegree < p.natDegree := by simpa using hp
  exact ⟨by intro h; simp [h] at hp, (natDegree_sub_eq_left_of_natDegree_lt hlt).symm,
    (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).symm⟩

theorem product {ι : Type*} (s : Finset ι) (p q : ι → K[X])
    (h : ∀ i ∈ s, Matched (p i) (q i)) :
    Matched (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero, rfl, rfl⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- Clear the two denominators of the reciprocal identity and take the
coefficient in the common top degree. This allows cancellation on the left. -/
theorem end_identity {p q r s : K[X]} (h : Matched p q) (g : Matched r s)
    {a b c d : K} (he : C (a*d) * (p*s) + C (c*b) * (q*r) = C (b*d) * (q*s)) :
    a*d + c*b = b*d := by
  have h1 := congrArg (fun f : K[X] => f.coeff (q.natDegree + s.natDegree)) he
  change (C (a*d) * (p*s) + C (c*b) * (q*r)).coeff _ = (C (b*d) * (q*s)).coeff _ at h1
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_degree_add_degree q s,
    ← h.deg, coeff_mul_degree_add_degree p s, h.deg, ← g.deg,
    coeff_mul_degree_add_degree q r, h.lc, g.lc, ← add_mul] at h1
  exact mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr h.right)
    (leadingCoeff_ne_zero.mpr g.right)) h1

/-- For a varying power of two, the remaining odd parts a,b give a/σ(a)
and b/(2σ(b)). Only the oddness of b and σ(a) is needed. -/
theorem moving_two {a b m n : ℕ} (hb : Odd b) (hm : Odd m) (hn : Even n)
    (hd : sigma 1 a ∣ sigma 1 m) (he : sigma 1 m = m+n) :
    a * (2 * sigma 1 b) + b * sigma 1 a ≠ sigma 1 a * (2 * sigma 1 b) := by
  have hs : Odd (sigma 1 m) := he.symm ▸ hm.add_even hn
  have h := Nat.odd_iff.mp (hb.mul (hs.of_dvd_nat hd))
  rw [← mul_assoc, mul_comm a 2, mul_assoc, ← mul_assoc (sigma 1 a),
    mul_comm (sigma 1 a) 2, mul_assoc]
  omega

private theorem proper {x : ℕ} (hx : 1 < x) : x < sigma 1 x := by
  have hsub : ({1, x} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
  have h : 1+x ≤ sigma 1 x := by
    rw [sigma_one_apply]
    simpa only [sum_pair hx.ne] using sum_le_sum_of_subset (f := fun i => i) hsub
  omega

/-- With the 2-block fixed, stripping any nonempty collection of coprime
blocks makes the reciprocal sum strictly greater than one. -/
theorem fixed_two {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hmove : 1 < u ∨ 1 < v) (h₁ : a.Coprime u) (h₂ : b.Coprime v)
    (hm : sigma 1 (a*u) = a*u+b*v) (hn : sigma 1 (b*v) = a*u+b*v) :
    sigma 1 a * sigma 1 b < a * sigma 1 b + b * sigma 1 a := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h₁] at hm
  rw [isMultiplicative_sigma.map_mul_of_coprime h₂] at hn
  have hle (x : ℕ) (hx : 0 < x) : x ≤ sigma 1 x := by
    by_cases he : x = 1
    · simp [he]
    exact (proper (by omega : 1 < x)).le
  have p₁ := sigma_pos 1 a ha.ne'
  have p₂ := sigma_pos 1 b hb.ne'
  have hlt : a * u + b * v <
      a * sigma 1 u + b * sigma 1 v := by
    rcases hmove with h | h
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (proper h) ha)
        (Nat.mul_le_mul_left _ (hle v hv))
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (hle u hu))
        (Nat.mul_lt_mul_of_pos_left (proper h) hb)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a*u+b*v))
  -- Multiply by the common divisor sum and use both identities.
  have ha' := congrArg (fun x => a * sigma 1 b * x) hm
  have hb' := congrArg (fun x => b * sigma 1 a * x) hn
  have h' := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos p₁ p₂)
  linarith only [ha', hb', h']

end AmicableBoundedOmega.AffineLine
