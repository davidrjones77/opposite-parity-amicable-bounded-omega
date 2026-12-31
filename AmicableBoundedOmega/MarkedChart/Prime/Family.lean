import AmicableBoundedOmega.MarkedChart.Prime.Slots
import AmicableBoundedOmega.MarkedChart.Basic
import AmicableBoundedOmega.MarkedPrime

/-!
# The chart of a marked family

Coordinates of an extracted family of marked triples `(m, n, q)` with `j = v_q(m) < ℓ = v_q(n)`:
the constant `1`; the marked coordinate `x = q^(ℓ+1)` (no inverse); `q`, `q - 1`, `q^(j+1)`
with their inverses; the free slot primes (no inverse); at every other slot `p^(a+1)`,
`p^(b+1)`, `p`, `p - 1` with their inverses. The closure of a generic subfamily is a
`MarkedChart.Chart`, and the `MarkedPrime.MarkedFamily` structure on its function field
gives polynomial rigidity (`affineRigid`).
-/

open ArithmeticFunction Finset MvPolynomial
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

open ArcSection AffineLine MarkedChart

/-- Coordinate labels. -/
inductive Coord (r : ℕ)
  | one | two | mq | mqi | mq1 | mq1i | mj | mji
  | free (i : Fin r)
  | zm (i : Fin r) | zmi (i : Fin r) | zn (i : Fin r) | zni (i : Fin r)
  | pp (i : Fin r) | ppi (i : Fin r) | qq (i : Fin r) | qqi (i : Fin r)
  deriving DecidableEq

/-- Free slots get the affine coordinate only; other slots the torus pairs only. -/
def Coord.Valid {r : ℕ} (s : Finset (Fin r)) : Coord r → Prop
  | .free i => i ∈ s
  | .zm i | .zmi i | .zn i | .zni i | .pp i | .ppi i | .qq i | .qqi i => i ∉ s
  | _ => True

/-- An injection into a finite type. -/
def Coord.code {r : ℕ} : Coord r → Fin 8 ⊕ (Fin 9 × Fin r)
  | .one => .inl 0 | .two => .inl 1 | .mq => .inl 2 | .mqi => .inl 3
  | .mq1 => .inl 4 | .mq1i => .inl 5 | .mj => .inl 6 | .mji => .inl 7
  | .free i => .inr (0, i)
  | .zm i => .inr (1, i) | .zmi i => .inr (2, i) | .zn i => .inr (3, i) | .zni i => .inr (4, i)
  | .pp i => .inr (5, i) | .ppi i => .inr (6, i) | .qq i => .inr (7, i) | .qqi i => .inr (8, i)

lemma Coord.code_injective {r : ℕ} : Function.Injective (Coord.code (r := r)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Coord.code]

instance {r : ℕ} : Finite (Coord r) := Finite.of_injective _ Coord.code_injective

/-- The inverse partner of a coordinate (itself for `one`, `two` and the free primes). -/
def Coord.partner {r : ℕ} : Coord r → Coord r
  | .mq => .mqi | .mqi => .mq | .mq1 => .mq1i | .mq1i => .mq1 | .mj => .mji | .mji => .mj
  | .zm i => .zmi i | .zmi i => .zm i | .zn i => .zni i | .zni i => .zn i
  | .pp i => .ppi i | .ppi i => .pp i | .qq i => .qqi i | .qqi i => .qq i
  | c => c

lemma Coord.partner_valid {r : ℕ} {s : Finset (Fin r)} {c : Coord r} (h : c.Valid s) :
    c.partner.Valid s := by
  cases c <;> exact h

variable {K : ℕ} (E : Extracted K)

/-- The coordinate type of the family. -/
abbrev Idx : Type := {c : Coord E.r // c.Valid E.s}

instance : Finite (Idx E) := Subtype.finite

/-- The marked prime and its two orders. -/
abbrev qOf (t : ℕ × ℕ × ℕ) : ℕ := t.2.2

/-- Coordinate values at a triple. -/
noncomputable def val (t : ℕ × ℕ × ℕ) : Coord E.r → ℚ
  | .one => 1
  | .two => (qOf t : ℚ) ^ (lOf t + 1)
  | .mq => qOf t
  | .mqi => (qOf t : ℚ)⁻¹
  | .mq1 => (qOf t : ℚ) - 1
  | .mq1i => ((qOf t : ℚ) - 1)⁻¹
  | .mj => (qOf t : ℚ) ^ (jOf t + 1)
  | .mji => ((qOf t : ℚ) ^ (jOf t + 1))⁻¹
  | .free i => slot E.r t i
  | .zm i => (slot E.r t i : ℚ) ^ (expm E.r t i + 1)
  | .zmi i => ((slot E.r t i : ℚ) ^ (expm E.r t i + 1))⁻¹
  | .zn i => (slot E.r t i : ℚ) ^ (expn E.r t i + 1)
  | .zni i => ((slot E.r t i : ℚ) ^ (expn E.r t i + 1))⁻¹
  | .pp i => slot E.r t i
  | .ppi i => (slot E.r t i : ℚ)⁻¹
  | .qq i => (slot E.r t i : ℚ) - 1
  | .qqi i => ((slot E.r t i : ℚ) - 1)⁻¹

/-- Evaluation at a triple. -/
noncomputable def ev (t : ℕ × ℕ × ℕ) : MvPolynomial (Idx E) ℚ →+* ℚ :=
  MvPolynomial.eval fun c => val E t c.1

lemma ev_X (t : ℕ × ℕ × ℕ) (c : Idx E) : ev E t (X c) = val E t c.1 := by
  simp [ev]

def oneI : Idx E := ⟨.one, trivial⟩
def twoIdx : Idx E := ⟨.two, trivial⟩
/-- The free coordinate at a free slot (junk `1` elsewhere). -/
def freeI (i : Fin E.r) : Idx E := if h : i ∈ E.s then ⟨.free i, h⟩ else oneI E

section Values

variable {E} {t : ℕ × ℕ × ℕ} (ht : t ∈ E.S)
include ht

lemma q_prime : (qOf t).Prime := (E.sub ht).2.2.2.2.2.1

lemma j_lt_l : jOf t < lOf t := (E.sub ht).2.2.2.2.2.2

lemma q_cast_ne : (qOf t : ℚ) ≠ 0 := by exact_mod_cast (q_prime ht).ne_zero

lemma q_cast_sub_ne : (qOf t : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) < qOf t := by exact_mod_cast (q_prime ht).one_lt
  linarith

lemma slot_cast_ne (i : Fin E.r) : (slot E.r t i : ℚ) ≠ 0 := by
  exact_mod_cast (slot_prime (E.card t ht) i).ne_zero

lemma slot_cast_sub_ne (i : Fin E.r) : (slot E.r t i : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) < slot E.r t i := by exact_mod_cast (slot_prime (E.card t ht) i).one_lt
  linarith

lemma val_ne_zero (c : Coord E.r) : val E t c ≠ 0 := by
  have hq := q_cast_ne ht
  have hq1 := q_cast_sub_ne ht
  have hp := slot_cast_ne ht
  have hp1 := slot_cast_sub_ne ht
  cases c <;> simp [val, hq, hq1, hp, hp1]

lemma val_partner {c : Coord E.r} (hc : c ≠ .one ∧ c ≠ .two ∧ ∀ i, c ≠ .free i) :
    val E t c * val E t c.partner = 1 := by
  have hq := q_cast_ne ht
  have hq1 := q_cast_sub_ne ht
  have hp := slot_cast_ne ht
  have hp1 := slot_cast_sub_ne ht
  cases c <;> simp_all [val, Coord.partner]

end Values

/-! ### Injectivity of the evaluation -/

lemma ev_injOn : Set.InjOn (ev E) E.S := by
  intro t ht t' ht' h
  have hv (c : Idx E) : val E t c.1 = val E t' c.1 := by
    rw [← ev_X, ← ev_X, h]
  have hq : qOf t = qOf t' := by
    have := hv ⟨.mq, trivial⟩; simp only [val] at this; exact_mod_cast this
  have hq2 := (q_prime ht).two_le
  have hpow {a b : ℕ} (hab : (qOf t : ℚ) ^ a = (qOf t' : ℚ) ^ b) : a = b := by
    rw [← hq] at hab
    exact Nat.pow_right_injective hq2 (by exact_mod_cast hab)
  have hj : jOf t = jOf t' := by
    have := hpow (hv ⟨.mj, trivial⟩); omega
  have hl : lOf t = lOf t' := by
    have := hpow (hv ⟨.two, trivial⟩); omega
  have hslot (i : Fin E.r) : slot E.r t i = slot E.r t' i := by
    by_cases hi : i ∈ E.s
    · have := hv ⟨.free i, hi⟩; simp only [val] at this; exact_mod_cast this
    · have := hv ⟨.pp i, hi⟩; simp only [val] at this; exact_mod_cast this
  have hexp (i : Fin E.r) : expm E.r t i = expm E.r t' i ∧ expn E.r t i = expn E.r t' i := by
    by_cases hi : i ∈ E.s
    · exact ⟨(E.he t ht i hi).trans (E.he t' ht' i hi).symm,
        (E.hf t ht i hi).trans (E.hf t' ht' i hi).symm⟩
    · have h2 := (slot_prime (E.card t ht) i).two_le
      have hpw {a b : ℕ} (hab : (slot E.r t i : ℚ) ^ a = (slot E.r t' i : ℚ) ^ b) : a = b := by
        rw [← hslot i] at hab
        exact Nat.pow_right_injective h2 (by exact_mod_cast hab)
      exact ⟨by have := hpw (hv ⟨.zm i, hi⟩); omega, by have := hpw (hv ⟨.zn i, hi⟩); omega⟩
  have hm : t.1 = t'.1 := by
    rw [m_eq (E.sub ht) (E.card t ht), m_eq (E.sub ht') (E.card t' ht'), hj]
    simp only [qOf] at hq
    rw [hq]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hslot i, (hexp i).1]
  have hn : t.2.1 = t'.2.1 := by
    rw [n_eq (E.sub ht) (E.card t ht), n_eq (E.sub ht') (E.card t' ht'), hl]
    simp only [qOf] at hq
    rw [hq]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hslot i, (hexp i).2]
  exact Prod.ext hm (Prod.ext hn hq)

/-- The set of evaluation maps. -/
def evals : Set (MvPolynomial (Idx E) ℚ →+* ℚ) := ev E '' E.S

lemma evals_infinite : (evals E).Infinite := (Set.infinite_image_iff (ev_injOn E)).mpr E.inf

lemma generic_spec : ∃ S ⊆ evals E, S.Infinite ∧ (GenericSubfamily.vanishing S).IsPrime ∧
    ∀ f ∉ GenericSubfamily.vanishing S, {ρ ∈ S | ρ f = 0}.Finite :=
  GenericSubfamily.exists_generic _ (evals_infinite E)

/-- The generic subfamily. -/
noncomputable def gen : Set (MvPolynomial (Idx E) ℚ →+* ℚ) := (generic_spec E).choose

lemma gen_sub : gen E ⊆ evals E := (generic_spec E).choose_spec.1
lemma gen_inf : (gen E).Infinite := (generic_spec E).choose_spec.2.1

lemma gen_ev {ρ : MvPolynomial (Idx E) ℚ →+* ℚ} (hρ : ρ ∈ gen E) : ∃ t ∈ E.S, ρ = ev E t := by
  obtain ⟨t, ht, rfl⟩ := gen_sub E hρ
  exact ⟨t, ht, rfl⟩

/-- The ideal of the arithmetic closure. -/
noncomputable abbrev ideal : Ideal (MvPolynomial (Idx E) ℚ) := GenericSubfamily.vanishing (gen E)

instance : (ideal E).IsPrime := (generic_spec E).choose_spec.2.2.1

/-- A polynomial vanishing at every triple vanishes on the closure. -/
lemma mk_eq_zero {g : MvPolynomial (Idx E) ℚ} (hg : ∀ t ∈ E.S, ev E t g = 0) :
    Ideal.Quotient.mk (ideal E) g = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  intro ρ hρ
  obtain ⟨t, ht, rfl⟩ := gen_ev E hρ
  exact hg t ht

/-- Points of the closure, as maps out of the coordinate ring. -/
def pts : Set (MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ) :=
  {t | ∃ ρ, ∃ hρ : ρ ∈ gen E, t = Ideal.Quotient.lift (ideal E) ρ
    (fun _ ha => (GenericSubfamily.mem_vanishing.mp ha) ρ hρ)}

lemma comp_mk_injective : Function.Injective
    (fun t : MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ => t.comp (Ideal.Quotient.mk (ideal E))) := by
  intro a b h
  exact RingHom.ext fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun g : MvPolynomial (Idx E) ℚ →+* ℚ => g P) h

lemma pts_comp {t : MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ} (ht : t ∈ pts E) :
    t.comp (Ideal.Quotient.mk (ideal E)) ∈ gen E := by
  obtain ⟨ρ, hρ, rfl⟩ := ht
  have : (Ideal.Quotient.lift (ideal E) ρ
      (fun _ ha => (GenericSubfamily.mem_vanishing.mp ha) ρ hρ)).comp (Ideal.Quotient.mk (ideal E)) = ρ :=
    RingHom.ext fun _ => rfl
  rw [this]; exact hρ

lemma pts_infinite : (pts E).Infinite := by
  intro hfin
  apply gen_inf E
  refine (hfin.image fun t => t.comp (Ideal.Quotient.mk (ideal E))).subset ?_
  intro ρ hρ
  exact ⟨_, ⟨ρ, hρ, rfl⟩, RingHom.ext fun _ => rfl⟩

lemma pts_zeros (f : MvPolynomial (Idx E) ℚ ⧸ ideal E) (hf : f ≠ 0) :
    {t ∈ pts E | t f = 0}.Finite := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective f
  apply Set.Finite.of_finite_image _ (comp_mk_injective E).injOn
  refine ((generic_spec E).choose_spec.2.2.2 P fun h =>
    hf (Ideal.Quotient.eq_zero_iff_mem.mpr h)).subset ?_
  rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
  exact ⟨pts_comp E ht, h0⟩

/-- The triple behind a point (junk `0` off the points). -/
noncomputable def triOf (t : MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ) : ℕ × ℕ × ℕ :=
  open Classical in if h : ∃ τ ∈ E.S, t.comp (Ideal.Quotient.mk (ideal E)) = ev E τ then h.choose else 0

lemma triOf_spec {t : MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ} (ht : t ∈ pts E) :
    triOf E t ∈ E.S ∧ t.comp (Ideal.Quotient.mk (ideal E)) = ev E (triOf E t) := by
  have h : ∃ τ ∈ E.S, t.comp (Ideal.Quotient.mk (ideal E)) = ev E τ := by
    obtain ⟨τ, hτ, e⟩ := gen_ev E (pts_comp E ht)
    exact ⟨τ, hτ, e⟩
  unfold triOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

lemma triOf_injOn : Set.InjOn (triOf E) (pts E) := by
  intro a ha b hb h
  apply comp_mk_injective E
  simp only
  rw [(triOf_spec E ha).2, (triOf_spec E hb).2, h]

/-- The size `L = log(m + n)` at a point. -/
noncomputable def Lp (t : MvPolynomial (Idx E) ℚ ⧸ ideal E →+* ℚ) : ℝ :=
  Real.log ((triOf E t).1 + (triOf E t).2.1 : ℕ)

lemma finite_sum_le (N : ℕ) : {τ ∈ E.S | τ.1 + τ.2.1 ≤ N}.Finite := by
  refine ((Set.finite_Iic N).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))).subset ?_
  rintro τ ⟨hτ, hN⟩
  have h := E.sub hτ
  have hqn : qOf τ ∣ τ.2.1 := by
    have hl : 0 < lOf τ := lt_of_le_of_lt (Nat.zero_le _) (j_lt_l hτ)
    exact (Nat.Prime.dvd_iff_one_le_factorization (q_prime hτ) h.2.1).mpr hl
  have hq : τ.2.2 ≤ τ.2.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.1) hqn
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

lemma Lp_large (B : ℝ) : {t ∈ pts E | Lp E t ≤ B}.Finite := by
  apply Set.Finite.of_finite_image _ ((triOf_injOn E).mono fun t ht => ht.1)
  refine (finite_sum_le E ⌈Real.exp B⌉₊).subset ?_
  rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
  refine ⟨(triOf_spec E ht).1, ?_⟩
  have hpos : (0 : ℝ) < ((triOf E t).1 + (triOf E t).2.1 : ℕ) := by
    have h := E.sub (triOf_spec E ht).1
    have : 0 < (triOf E t).1 := Nat.pos_of_ne_zero h.1
    exact_mod_cast (show 0 < (triOf E t).1 + (triOf E t).2.1 by omega)
  have := (Real.log_le_iff_le_exp hpos).mp hB
  exact_mod_cast this.trans (Nat.le_ceil _)

lemma one_eq : Ideal.Quotient.mk (ideal E) (X (oneI E)) = 1 := by
  have : Ideal.Quotient.mk (ideal E) (X (oneI E) - 1) = 0 :=
    mk_eq_zero E fun t _ => by rw [map_sub, ev_X, map_one]; simp [oneI, val]
  rwa [map_sub, map_one, sub_eq_zero] at this

lemma coord_ne (c : Idx E) : Ideal.Quotient.mk (ideal E) (X c) ≠ 0 := by
  intro h
  obtain ⟨ρ, hρ⟩ := (gen_inf E).nonempty
  obtain ⟨t, ht, rfl⟩ := gen_ev E hρ
  have h0 := (Ideal.Quotient.eq_zero_iff_mem.mp h) _ hρ
  rw [ev_X] at h0
  exact val_ne_zero ht c.1 h0

/-- **The chart of the family.** -/
noncomputable abbrev chart : Chart where
  ι := Idx E
  fin := Fintype.ofFinite _
  dec := Classical.decEq _
  I := ideal E
  pts := pts E
  pts_infinite := pts_infinite E
  pts_zeros := pts_zeros E
  one := oneI E
  one_eq := one_eq E
  mark := twoIdx E
  coord_ne := coord_ne E
  L := Lp E
  L_large := Lp_large E

end AmicableBoundedOmega.MarkedPrimeChart
