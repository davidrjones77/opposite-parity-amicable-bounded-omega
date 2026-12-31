import AmicableBoundedOmega.DenseFamilySections
import AmicableBoundedOmega.Slots
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The generic arithmetic family

From an infinite set of opposite-parity amicable pairs with `ω(mn) ≤ K` we build the
affine coordinate system of the pairs, the arithmetic
closure of a generic subfamily as a prime quotient of a polynomial ring over `ℚ`,
and the `DensePairs` structure of `DenseFamilySections.lean` on its fraction field.
Consequently polynomial rigidity holds at the generic point.

Coordinates: the constant `1`; `x = 2^(v₂(n)+1)` (no inverse); the free primes
(no inverse); at every other slot the torus pairs `p^(a+1)`, `p^(b+1)`, `p`, `p-1`
with their inverses. A non-free slot has a fixed prime or a divergent exponent
(`Extracted.rest`).
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.OppositeParity

open ArcSection AffineLine

/-- Coordinate labels. -/
inductive Coord (r : ℕ)
  | one | two
  | free (i : Fin r)
  | zm (i : Fin r) | zmi (i : Fin r) | zn (i : Fin r) | zni (i : Fin r)
  | pp (i : Fin r) | ppi (i : Fin r) | qq (i : Fin r) | qqi (i : Fin r)
  deriving DecidableEq

/-- Free slots get the affine coordinate only; other slots the torus pairs only. -/
def Coord.Valid {r : ℕ} (s : Finset (Fin r)) : Coord r → Prop
  | .one => True
  | .two => True
  | .free i => i ∈ s
  | .zm i | .zmi i | .zn i | .zni i | .pp i | .ppi i | .qq i | .qqi i => i ∉ s

/-- An injection into a finite type. -/
def Coord.code {r : ℕ} : Coord r → Option (Option (Fin 9 × Fin r))
  | .one => none
  | .two => some none
  | .free i => some (some (0, i))
  | .zm i => some (some (1, i))
  | .zmi i => some (some (2, i))
  | .zn i => some (some (3, i))
  | .zni i => some (some (4, i))
  | .pp i => some (some (5, i))
  | .ppi i => some (some (6, i))
  | .qq i => some (some (7, i))
  | .qqi i => some (some (8, i))

lemma Coord.code_injective {r : ℕ} : Function.Injective (Coord.code (r := r)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Coord.code]

instance {r : ℕ} : Finite (Coord r) := Finite.of_injective _ Coord.code_injective

variable {K : ℕ} (E : Extracted K)

/-- The coordinate type of the family. -/
abbrev Idx : Type := {c : Coord E.r // c.Valid E.s}

instance : Finite (Idx E) := Subtype.finite
noncomputable instance : DecidableEq (Idx E) := Classical.decEq _

/-- Coordinate values at a pair. -/
noncomputable def val (mn : ℕ × ℕ) : Coord E.r → ℚ
  | .one => 1
  | .two => 2 ^ (mn.2.factorization 2 + 1)
  | .free i => slot E.r mn i
  | .zm i => (slot E.r mn i : ℚ) ^ (expm E.r mn i + 1)
  | .zmi i => ((slot E.r mn i : ℚ) ^ (expm E.r mn i + 1))⁻¹
  | .zn i => (slot E.r mn i : ℚ) ^ (expn E.r mn i + 1)
  | .zni i => ((slot E.r mn i : ℚ) ^ (expn E.r mn i + 1))⁻¹
  | .pp i => slot E.r mn i
  | .ppi i => (slot E.r mn i : ℚ)⁻¹
  | .qq i => (slot E.r mn i : ℚ) - 1
  | .qqi i => ((slot E.r mn i : ℚ) - 1)⁻¹

/-- Evaluation at a pair. -/
noncomputable def ev (mn : ℕ × ℕ) : MvPolynomial (Idx E) ℚ →+* ℚ :=
  MvPolynomial.eval fun c => val E mn c.1

lemma ev_X (mn : ℕ × ℕ) (c : Idx E) : ev E mn (MvPolynomial.X c) = val E mn c.1 := by
  simp [ev]

/-- The two-coordinate. -/
def twoIdx : Idx E := ⟨.two, trivial⟩

/-- The set of evaluation maps. -/
def evals : Set (MvPolynomial (Idx E) ℚ →+* ℚ) := ev E '' E.S

lemma evals_infinite : (evals E).Infinite := by
  intro hfin
  have himg := hfin.image fun ρ => ρ (MvPolynomial.X (twoIdx E))
  have hlev : (Set.image (fun mn : ℕ × ℕ => mn.2.factorization 2) E.S).Finite := by
    apply (himg.preimage (f := fun l : ℕ => (2:ℚ) ^ (l + 1)) ?_).subset
    · rintro _ ⟨mn, hmn, rfl⟩
      exact ⟨ev E mn, ⟨mn, hmn, rfl⟩, by
        show ev E mn (MvPolynomial.X (twoIdx E)) = _
        rw [ev_X]; rfl⟩
    · intro a _ b _ h
      have := pow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num) h
      simpa using this
  apply E.inf
  apply (hlev.biUnion fun l _ => TwoAdic.finite_at_level K l).subset
  intro mn hmn
  have h := E.sub hmn
  exact Set.mem_biUnion ⟨mn, hmn, rfl⟩ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2, rfl⟩

/-- A generic infinite subfamily of evaluations. -/
lemma generic_spec : ∃ S ⊆ evals E, S.Infinite ∧ (GenericSubfamily.vanishing S).IsPrime ∧
    ∀ f ∉ GenericSubfamily.vanishing S, {ρ ∈ S | ρ f = 0}.Finite :=
  GenericSubfamily.exists_generic _ (evals_infinite E)

/-- The generic subfamily. -/
noncomputable def gen : Set (MvPolynomial (Idx E) ℚ →+* ℚ) := (generic_spec E).choose

lemma gen_sub : gen E ⊆ evals E := (generic_spec E).choose_spec.1
lemma gen_inf : (gen E).Infinite := (generic_spec E).choose_spec.2.1

/-- The ideal of the arithmetic closure. -/
noncomputable abbrev ideal : Ideal (MvPolynomial (Idx E) ℚ) := GenericSubfamily.vanishing (gen E)

instance : (ideal E).IsPrime := (generic_spec E).choose_spec.2.2.1

/-- The coordinate ring of the closure. -/
abbrev Ring := MvPolynomial (Idx E) ℚ ⧸ ideal E

instance : IsDomain (Ring E) := Ideal.Quotient.isDomain _

/-- The function field of the closure. -/
abbrev Fn := FractionRing (Ring E)

/-- The coordinate functions. -/
noncomputable def coord (c : Idx E) : Ring E := Ideal.Quotient.mk _ (MvPolynomial.X c)

/-- The coordinates in the function field. -/
noncomputable def x (c : Idx E) : Fn E := algebraMap (Ring E) (Fn E) (coord E c)

/-- Points of the closure, as maps out of the coordinate ring. -/
def points : Set (Ring E →+* ℚ) :=
  {t | ∃ ρ, ∃ hρ : ρ ∈ gen E, t = Ideal.Quotient.lift (ideal E) ρ (fun _ ha => (GenericSubfamily.mem_vanishing.mp ha) ρ hρ)}

/-! ### One pair in the slot decomposition -/

section Point

variable {E}

/-- The odd part of the odd member away from the free slots. -/
noncomputable def uOf (mn : ℕ × ℕ) : ℕ := ∏ i ∈ E.sᶜ, slot E.r mn i ^ expm E.r mn i
/-- The odd part of the even member away from the free slots. -/
noncomputable def vOf (mn : ℕ × ℕ) : ℕ := ∏ i ∈ E.sᶜ, slot E.r mn i ^ expn E.r mn i
/-- The prime labels, with junk `1` off the free slots. -/
noncomputable def pOf (mn : ℕ × ℕ) (i : Fin E.r) : ℕ := if i ∈ E.s then slot E.r mn i else 1

variable {mn : ℕ × ℕ} (hmn : mn ∈ E.S)
include hmn

lemma blocks_m : blocks E.s E.e (pOf (E := E) mn) = ∏ i ∈ E.s, slot E.r mn i ^ expm E.r mn i := by
  unfold blocks; apply prod_congr rfl; intro i hi
  simp only [pOf, hi, ite_true, E.he mn hmn i hi]

lemma blocks_n : blocks E.s E.f (pOf (E := E) mn) = ∏ i ∈ E.s, slot E.r mn i ^ expn E.r mn i := by
  unfold blocks; apply prod_congr rfl; intro i hi
  simp only [pOf, hi, ite_true, E.hf mn hmn i hi]

lemma m_split : mn.1 = uOf (E := E) mn * blocks E.s E.e (pOf (E := E) mn) := by
  rw [blocks_m hmn, uOf, mul_comm, prod_mul_prod_compl]
  exact m_eq (E.sub hmn) (E.card mn hmn)

lemma n_split : mn.2 = 2 ^ mn.2.factorization 2 * (vOf (E := E) mn * blocks E.s E.f (pOf (E := E) mn)) := by
  rw [blocks_n hmn, vOf, mul_comm (∏ i ∈ E.sᶜ, _), prod_mul_prod_compl]
  exact n_eq (E.sub hmn) (E.card mn hmn)

lemma coprime_slots (g g' : Fin E.r → ℕ) :
    (∏ i ∈ E.sᶜ, slot E.r mn i ^ g i).Coprime (∏ i ∈ E.s, slot E.r mn i ^ g' i) := by
  have hc := E.card mn hmn
  apply Nat.Coprime.prod_left; intro i hi
  apply Nat.Coprime.prod_right; intro j hj
  apply Nat.coprime_pow_primes _ _ (slot_prime hc i) (slot_prime hc j)
  intro h
  have := slot_injective hc h
  subst this
  exact (mem_compl.mp hi) hj

lemma sigma_uOf : σ 1 (uOf (E := E) mn) = ∏ i ∈ E.sᶜ, σ 1 (slot E.r mn i ^ expm E.r mn i) := by
  have hc := E.card mn hmn
  apply isMultiplicative_sigma.map_prod
  intro i _ j _ hij
  exact Nat.coprime_pow_primes _ _ (slot_prime hc i) (slot_prime hc j)
    fun h => hij (slot_injective hc h)

lemma sigma_vOf : σ 1 (vOf (E := E) mn) = ∏ i ∈ E.sᶜ, σ 1 (slot E.r mn i ^ expn E.r mn i) := by
  have hc := E.card mn hmn
  apply isMultiplicative_sigma.map_prod
  intro i _ j _ hij
  exact Nat.coprime_pow_primes _ _ (slot_prime hc i) (slot_prime hc j)
    fun h => hij (slot_injective hc h)

/-- The pair in the form required by `DensePairs`. -/
lemma pairAt : PairAt E.s E.e E.f (uOf (E := E) mn) (σ 1 (uOf (E := E) mn) : ℕ)
    (vOf (E := E) mn) (σ 1 (vOf (E := E) mn) : ℕ) ((2:ℚ) ^ (mn.2.factorization 2 + 1))
    (fun i => (pOf (E := E) mn i : ℚ)) := by
  have h := E.sub hmn
  have hc := E.card mn hmn
  have hm := m_split hmn
  have hn := n_split hmn
  refine ⟨pOf (E := E) mn, uOf (E := E) mn, vOf (E := E) mn, mn.2.factorization 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i hi; simp only [pOf, hi, ite_true]; exact slot_prime hc i
  · intro i hi j hj hij
    simp only [pOf, mem_coe.mp hi, mem_coe.mp hj, ite_true] at hij
    exact slot_injective hc hij
  · rw [blocks_m hmn]; exact coprime_slots hmn _ _
  · rw [blocks_n hmn]; exact coprime_slots hmn _ _
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two h.2.2.1).mp
      (even_iff_two_dvd.mp h.2.1)
  · rw [← hm]; exact h.1
  · rw [vOf, blocks_n hmn, mul_comm, prod_mul_prod_compl]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro i _
    exact ((slot_prime hc i).eq_two_or_odd'.resolve_left (slot_ne_two hc i)).pow
  · rw [← hm, ← hn]; exact h.2.2.2.1
  · rw [← hm, ← hn]; exact h.2.2.2.2.1

end Point

/-! ### The head functions and the `DensePairs` structure -/

section Assembly

open MvPolynomial

/-- A torus coordinate at a non-free slot (junk `1` at free slots). -/
def tI (mk : Fin E.r → Coord E.r) (hv : ∀ i, i ∉ E.s → (mk i).Valid E.s) (i : Fin E.r) : Idx E :=
  if h : i ∈ E.s then ⟨.one, trivial⟩ else ⟨mk i, hv i h⟩

/-- The free coordinate at a free slot (junk `1` elsewhere). -/
def freeI (i : Fin E.r) : Idx E := if h : i ∈ E.s then ⟨.free i, h⟩ else ⟨.one, trivial⟩

def oneI : Idx E := ⟨.one, trivial⟩

abbrev zmI := tI E Coord.zm fun _ h => h
abbrev zmiI := tI E Coord.zmi fun _ h => h
abbrev znI := tI E Coord.zn fun _ h => h
abbrev zniI := tI E Coord.zni fun _ h => h
abbrev ppI := tI E Coord.pp fun _ h => h
abbrev ppiI := tI E Coord.ppi fun _ h => h
abbrev qqI := tI E Coord.qq fun _ h => h
abbrev qqiI := tI E Coord.qqi fun _ h => h

lemma tI_val {mk : Fin E.r → Coord E.r} {hv : ∀ i, i ∉ E.s → (mk i).Valid E.s} {i : Fin E.r}
    (hi : i ∉ E.s) : (tI E mk hv i).1 = mk i := by
  simp [tI, hi]

lemma zmI_val {i : Fin E.r} (hi : i ∉ E.s) : (zmI E i).1 = Coord.zm i := tI_val E hi
lemma zmiI_val {i : Fin E.r} (hi : i ∉ E.s) : (zmiI E i).1 = Coord.zmi i := tI_val E hi
lemma znI_val {i : Fin E.r} (hi : i ∉ E.s) : (znI E i).1 = Coord.zn i := tI_val E hi
lemma zniI_val {i : Fin E.r} (hi : i ∉ E.s) : (zniI E i).1 = Coord.zni i := tI_val E hi
lemma ppI_val {i : Fin E.r} (hi : i ∉ E.s) : (ppI E i).1 = Coord.pp i := tI_val E hi
lemma ppiI_val {i : Fin E.r} (hi : i ∉ E.s) : (ppiI E i).1 = Coord.ppi i := tI_val E hi
lemma qqI_val {i : Fin E.r} (hi : i ∉ E.s) : (qqI E i).1 = Coord.qq i := tI_val E hi
lemma qqiI_val {i : Fin E.r} (hi : i ∉ E.s) : (qqiI E i).1 = Coord.qqi i := tI_val E hi

noncomputable def Apoly : MvPolynomial (Idx E) ℚ := ∏ i ∈ E.sᶜ, X (zmI E i) * X (ppiI E i)
noncomputable def Bpoly : MvPolynomial (Idx E) ℚ := ∏ i ∈ E.sᶜ, (X (zmI E i) - 1) * X (qqiI E i)
noncomputable def Cpoly : MvPolynomial (Idx E) ℚ := ∏ i ∈ E.sᶜ, X (znI E i) * X (ppiI E i)
noncomputable def Dpoly : MvPolynomial (Idx E) ℚ := ∏ i ∈ E.sᶜ, (X (znI E i) - 1) * X (qqiI E i)

variable {E}

lemma slot_cast_ne {mn : ℕ × ℕ} (hmn : mn ∈ E.S) (i : Fin E.r) : (slot E.r mn i : ℚ) ≠ 0 := by
  exact_mod_cast (slot_prime (E.card mn hmn) i).ne_zero

lemma slot_cast_sub_ne {mn : ℕ × ℕ} (hmn : mn ∈ E.S) (i : Fin E.r) :
    (slot E.r mn i : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) < slot E.r mn i := by exact_mod_cast (slot_prime (E.card mn hmn) i).one_lt
  linarith

lemma sigma_cast (p a : ℕ) (hp : p.Prime) :
    (σ 1 (p ^ a) : ℚ) = ((p : ℚ) ^ (a + 1) - 1) * ((p : ℚ) - 1)⁻¹ := by
  have h := TwoAdic.sigma_pow_mul p a hp
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    linarith
  rw [← h, mul_assoc, mul_inv_cancel₀ hp1, mul_one]

lemma ev_A {mn : ℕ × ℕ} (hmn : mn ∈ E.S) : ev E mn (Apoly E) = (uOf (E := E) mn : ℚ) := by
  rw [Apoly, map_prod, uOf, Nat.cast_prod]
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  simp only [map_mul, ev_X, zmI_val E hi', ppiI_val E hi', val, Nat.cast_pow]
  rw [pow_succ, mul_assoc, mul_inv_cancel₀ (slot_cast_ne hmn i), mul_one]

lemma ev_C {mn : ℕ × ℕ} (hmn : mn ∈ E.S) : ev E mn (Cpoly E) = (vOf (E := E) mn : ℚ) := by
  rw [Cpoly, map_prod, vOf, Nat.cast_prod]
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  simp only [map_mul, ev_X, znI_val E hi', ppiI_val E hi', val, Nat.cast_pow]
  rw [pow_succ, mul_assoc, mul_inv_cancel₀ (slot_cast_ne hmn i), mul_one]

lemma ev_B {mn : ℕ × ℕ} (hmn : mn ∈ E.S) :
    ev E mn (Bpoly E) = (σ 1 (uOf (E := E) mn) : ℚ) := by
  rw [Bpoly, map_prod, sigma_uOf hmn, Nat.cast_prod]
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  simp only [map_mul, map_sub, map_one, ev_X, zmI_val E hi', qqiI_val E hi', val]
  rw [sigma_cast _ _ (slot_prime (E.card mn hmn) i)]

lemma ev_D {mn : ℕ × ℕ} (hmn : mn ∈ E.S) :
    ev E mn (Dpoly E) = (σ 1 (vOf (E := E) mn) : ℚ) := by
  rw [Dpoly, map_prod, sigma_vOf hmn, Nat.cast_prod]
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  simp only [map_mul, map_sub, map_one, ev_X, znI_val E hi', qqiI_val E hi', val]
  rw [sigma_cast _ _ (slot_prime (E.card mn hmn) i)]

lemma gen_ev {ρ : MvPolynomial (Idx E) ℚ →+* ℚ} (hρ : ρ ∈ gen E) : ∃ mn ∈ E.S, ρ = ev E mn := by
  obtain ⟨mn, hmn, rfl⟩ := gen_sub E hρ
  exact ⟨mn, hmn, rfl⟩

/-- A polynomial vanishing at every pair vanishes on the closure. -/
lemma mk_eq_zero {g : MvPolynomial (Idx E) ℚ} (hg : ∀ mn ∈ E.S, ev E mn g = 0) :
    Ideal.Quotient.mk (ideal E) g = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  intro ρ hρ
  obtain ⟨mn, hmn, rfl⟩ := gen_ev hρ
  exact hg mn hmn

lemma x_mul_x {c c' : Idx E} (h : ∀ mn ∈ E.S, val E mn c.1 * val E mn c'.1 = 1) :
    x E c * x E c' = 1 := by
  have : Ideal.Quotient.mk (ideal E) (X c * X c' - 1) = 0 :=
    mk_eq_zero fun mn hmn => by rw [map_sub, map_mul, ev_X, ev_X, map_one, h mn hmn, sub_self]
  rw [map_sub, map_one, sub_eq_zero] at this
  simp only [x, coord, ← map_mul, this, map_one]

lemma x_one : x E (oneI E) = 1 := by
  have : Ideal.Quotient.mk (ideal E) (X (oneI E) - 1) = 0 :=
    mk_eq_zero fun mn hmn => by rw [map_sub, ev_X, map_one]; simp [oneI, val]
  rw [map_sub, map_one, sub_eq_zero] at this
  simp only [x, coord, this, map_one]

lemma gen_mem {c c' : Idx E} (h : ∀ mn ∈ E.S, val E mn c.1 * val E mn c'.1 = 1) :
    x E c ∈ headRing ℚ (x E) :=
  Algebra.subset_adjoin ⟨c, c', rfl, x_mul_x h⟩

lemma tI_mem (mk mk' : Fin E.r → Coord E.r) (hv : ∀ i, i ∉ E.s → (mk i).Valid E.s)
    (hv' : ∀ i, i ∉ E.s → (mk' i).Valid E.s) {i : Fin E.r} (hi : i ∉ E.s)
    (h : ∀ mn ∈ E.S, val E mn (mk i) * val E mn (mk' i) = 1) :
    x E (tI E mk hv i) ∈ headRing ℚ (x E) :=
  gen_mem (c' := tI E mk' hv' i) (by rw [tI_val E hi, tI_val E hi]; exact h)

lemma zm_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (zmI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.zmi _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact mul_inv_cancel₀ (pow_ne_zero _ (slot_cast_ne hmn i))
lemma zn_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (znI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.zni _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact mul_inv_cancel₀ (pow_ne_zero _ (slot_cast_ne hmn i))
lemma zmi_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (zmiI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.zm _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact inv_mul_cancel₀ (pow_ne_zero _ (slot_cast_ne hmn i))
lemma zni_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (zniI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.zn _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact inv_mul_cancel₀ (pow_ne_zero _ (slot_cast_ne hmn i))
lemma pp_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (ppI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.ppi _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact mul_inv_cancel₀ (slot_cast_ne hmn i)
lemma ppi_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (ppiI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.pp _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact inv_mul_cancel₀ (slot_cast_ne hmn i)
lemma qq_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (qqI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.qqi _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact mul_inv_cancel₀ (slot_cast_sub_ne hmn i)
lemma qqi_mem {i : Fin E.r} (hi : i ∉ E.s) : x E (qqiI E i) ∈ headRing ℚ (x E) :=
  tI_mem _ Coord.qq _ (fun _ h => h) hi fun mn hmn => by
    simp only [val]; exact inv_mul_cancel₀ (slot_cast_sub_ne hmn i)

lemma inc_mk (g : MvPolynomial (Idx E) ℚ) :
    algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ g) =
      MvPolynomial.aeval (x E) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    show algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (algebraMap ℚ _ a)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p c hp => rw [map_mul, map_mul, hp, map_mul, aeval_X]; rfl

lemma A_mem : algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (Apoly E)) ∈ headRing ℚ (x E) := by
  rw [inc_mk, Apoly, map_prod]
  refine Subalgebra.prod_mem _ fun i hi => ?_
  rw [map_mul, aeval_X, aeval_X]
  exact mul_mem (zm_mem (mem_compl.mp hi)) (ppi_mem (mem_compl.mp hi))

lemma C_mem : algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (Cpoly E)) ∈ headRing ℚ (x E) := by
  rw [inc_mk, Cpoly, map_prod]
  refine Subalgebra.prod_mem _ fun i hi => ?_
  rw [map_mul, aeval_X, aeval_X]
  exact mul_mem (zn_mem (mem_compl.mp hi)) (ppi_mem (mem_compl.mp hi))

lemma B_mem : algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (Bpoly E)) ∈ headRing ℚ (x E) := by
  rw [inc_mk, Bpoly, map_prod]
  refine Subalgebra.prod_mem _ fun i hi => ?_
  rw [map_mul, map_sub, map_one, aeval_X, aeval_X]
  exact mul_mem (sub_mem (zm_mem (mem_compl.mp hi)) (one_mem _)) (qqi_mem (mem_compl.mp hi))

lemma D_mem : algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (Dpoly E)) ∈ headRing ℚ (x E) := by
  rw [inc_mk, Dpoly, map_prod]
  refine Subalgebra.prod_mem _ fun i hi => ?_
  rw [map_mul, map_sub, map_one, aeval_X, aeval_X]
  exact mul_mem (sub_mem (zn_mem (mem_compl.mp hi)) (one_mem _)) (qqi_mem (mem_compl.mp hi))


lemma coords_mem (c : Idx E) : x E c ∈ headRing ℚ (x E) ∨ c = twoIdx E ∨
    ∃ j ∈ E.s, c = freeI E j := by
  obtain ⟨c0, hv⟩ := c
  cases c0 with
  | one => left; rw [show (⟨Coord.one, hv⟩ : Idx E) = oneI E from rfl, x_one]; exact one_mem _
  | two => right; left; rfl
  | free i =>
    right; right
    have hi : i ∈ E.s := hv
    exact ⟨i, hi, by simp [freeI, hi]⟩
  | zm i => left; have hi : i ∉ E.s := hv
            rw [show (⟨Coord.zm i, hv⟩ : Idx E) = zmI E i from Subtype.ext (zmI_val E hi).symm]
            exact zm_mem hi
  | zmi i => left; have hi : i ∉ E.s := hv
             rw [show (⟨Coord.zmi i, hv⟩ : Idx E) = zmiI E i from Subtype.ext (zmiI_val E hi).symm]
             exact zmi_mem hi
  | zn i => left; have hi : i ∉ E.s := hv
            rw [show (⟨Coord.zn i, hv⟩ : Idx E) = znI E i from Subtype.ext (znI_val E hi).symm]
            exact zn_mem hi
  | zni i => left; have hi : i ∉ E.s := hv
             rw [show (⟨Coord.zni i, hv⟩ : Idx E) = zniI E i from Subtype.ext (zniI_val E hi).symm]
             exact zni_mem hi
  | pp i => left; have hi : i ∉ E.s := hv
            rw [show (⟨Coord.pp i, hv⟩ : Idx E) = ppI E i from Subtype.ext (ppI_val E hi).symm]
            exact pp_mem hi
  | ppi i => left; have hi : i ∉ E.s := hv
             rw [show (⟨Coord.ppi i, hv⟩ : Idx E) = ppiI E i from Subtype.ext (ppiI_val E hi).symm]
             exact ppi_mem hi
  | qq i => left; have hi : i ∉ E.s := hv
            rw [show (⟨Coord.qq i, hv⟩ : Idx E) = qqI E i from Subtype.ext (qqI_val E hi).symm]
            exact qq_mem hi
  | qqi i => left; have hi : i ∉ E.s := hv
             rw [show (⟨Coord.qqi i, hv⟩ : Idx E) = qqiI E i from Subtype.ext (qqiI_val E hi).symm]
             exact qqi_mem hi

lemma val_freeI (mn : ℕ × ℕ) (i : Fin E.r) : val E mn (freeI E i).1 = (pOf (E := E) mn i : ℚ) := by
  by_cases hi : i ∈ E.s
  · simp [freeI, pOf, hi, val]
  · simp [freeI, pOf, hi, val]

variable (E)

/-- **The generic arithmetic family** as a `DensePairs` structure on the
function field of the arithmetic closure. -/
noncomputable def densePairs : DensePairs ℚ (x E) (Fin E.r) where
  R := Ring E
  inc := algebraMap (Ring E) (Fn E)
  inj := IsFractionRing.injective _ _
  coord := coord E
  generic _ := rfl
  s := E.s
  e := E.e
  f := E.f
  active i hi := by
    obtain ⟨mn, hmn⟩ := E.inf.nonempty
    rcases slot_dvd (E.sub hmn) (E.card mn hmn) i with h | h
    · exact Or.inl (E.he mn hmn i hi ▸ h)
    · exact Or.inr (E.hf mn hmn i hi ▸ h)
  two := twoIdx E
  prime := freeI E
  a := Ideal.Quotient.mk _ (Apoly E)
  b := Ideal.Quotient.mk _ (Bpoly E)
  c := Ideal.Quotient.mk _ (Cpoly E)
  d := Ideal.Quotient.mk _ (Dpoly E)
  ha := A_mem
  hb := B_mem
  hc := C_mem
  hd := D_mem
  coords := coords_mem
  points := points E
  dense z w h := GenericSubfamily.separates z w fun ρ hρ => h _ ⟨ρ, hρ, rfl⟩
  pairs := by
    rintro t ⟨ρ, hρ, rfl⟩
    obtain ⟨mn, hmn, rfl⟩ := gen_ev hρ
    simp only [Ideal.Quotient.lift_mk, coord]
    rw [ev_A hmn, ev_B hmn, ev_C hmn, ev_D hmn, ev_X]
    have hfun : (fun i => ev E mn (MvPolynomial.X (freeI E i))) =
        fun i => (pOf (E := E) mn i : ℚ) := by
      funext i; rw [ev_X, val_freeI]
    rw [hfun]
    exact pairAt hmn

end Assembly

/-- The coordinates generate the function field. -/
theorem adjoin_eq_top {K : ℕ} (E : Extracted K) :
    IntermediateField.adjoin ℚ (Set.range (x E)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Ring E) z
  have hmem : ∀ w : Ring E, algebraMap (Ring E) (Fn E) w ∈
      IntermediateField.adjoin ℚ (Set.range (x E)) := by
    intro w
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [inc_mk]
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  exact div_mem (hmem a) (hmem b)

/-- The generic subfamily eventually avoids every proper closed subset:
a function nonzero on the closure vanishes at only finitely many of its points. -/
theorem finite_zeros {K : ℕ} (E : Extracted K) (g : MvPolynomial (Idx E) ℚ)
    (hg : Ideal.Quotient.mk (ideal E) g ≠ 0) : {ρ ∈ gen E | ρ g = 0}.Finite :=
  (generic_spec E).choose_spec.2.2.2 g fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mpr h)

end AmicableBoundedOmega.OppositeParity

