import AmicableBoundedOmega.MarkedChart.Prime.Family
import AmicableBoundedOmega.TwoAdicSize

/-!
# Polynomial rigidity of a marked chart

The head coefficients `a = u`, `b = σ(u)`, `c = 2(q-1)v`, `d = qσ(v)` of
`MarkedPrime.MarkedAt` (with `u = q^j ∏ p^a`, `v = ∏ p^b` over the non-free slots) are
polynomials in the invertible coordinates, so the family is a `MarkedPrime.MarkedFamily` on
the function field of the closure. `MarkedPrime.MarkedFamily.shape` and `rigid_of_shape` give
polynomial rigidity at the generic point.
-/

open ArithmeticFunction Finset MvPolynomial
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

open ArcSection AffineLine MarkedChart

variable {K : ℕ} (E : Extracted K)

/-- A slot coordinate at a non-free slot (junk `1` at free slots). -/
def tI (mk : Fin E.r → Coord E.r) (hv : ∀ i, i ∉ E.s → (mk i).Valid E.s) (i : Fin E.r) : Idx E :=
  if h : i ∈ E.s then oneI E else ⟨mk i, hv i h⟩

abbrev zmI := tI E Coord.zm fun _ h => h
abbrev znI := tI E Coord.zn fun _ h => h
abbrev ppiI := tI E Coord.ppi fun _ h => h
abbrev qqiI := tI E Coord.qqi fun _ h => h

def mI (c : Coord E.r) (h : c.Valid E.s) : Idx E := ⟨c, h⟩

lemma tI_val {mk : Fin E.r → Coord E.r} {hv : ∀ i, i ∉ E.s → (mk i).Valid E.s} {i : Fin E.r}
    (hi : i ∉ E.s) : (tI E mk hv i).1 = mk i := by
  simp [tI, hi]

lemma zmI_val {i : Fin E.r} (hi : i ∉ E.s) : (zmI E i).1 = Coord.zm i := tI_val E hi
lemma znI_val {i : Fin E.r} (hi : i ∉ E.s) : (znI E i).1 = Coord.zn i := tI_val E hi
lemma ppiI_val {i : Fin E.r} (hi : i ∉ E.s) : (ppiI E i).1 = Coord.ppi i := tI_val E hi
lemma qqiI_val {i : Fin E.r} (hi : i ∉ E.s) : (qqiI E i).1 = Coord.qqi i := tI_val E hi

noncomputable def Apoly : MvPolynomial (Idx E) ℚ :=
  X (mI E .mj trivial) * X (mI E .mqi trivial) * ∏ i ∈ E.sᶜ, X (zmI E i) * X (ppiI E i)
noncomputable def Bpoly : MvPolynomial (Idx E) ℚ :=
  (X (mI E .mj trivial) - 1) * X (mI E .mq1i trivial) *
    ∏ i ∈ E.sᶜ, (X (zmI E i) - 1) * X (qqiI E i)
noncomputable def Cpoly : MvPolynomial (Idx E) ℚ :=
  2 * X (mI E .mq1 trivial) * ∏ i ∈ E.sᶜ, X (znI E i) * X (ppiI E i)
noncomputable def Dpoly : MvPolynomial (Idx E) ℚ :=
  X (mI E .mq trivial) * ∏ i ∈ E.sᶜ, (X (znI E i) - 1) * X (qqiI E i)

/-! ### One triple -/

lemma sigma_cast (p a : ℕ) (hp : p.Prime) :
    (σ 1 (p ^ a) : ℚ) = ((p : ℚ) ^ (a + 1) - 1) * ((p : ℚ) - 1)⁻¹ := by
  have h := TwoAdic.sigma_pow_mul p a hp
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    linarith
  rw [← h, mul_assoc, mul_inv_cancel₀ hp1, mul_one]



section Point

variable {E}

/-- `q^j` times the non-free part of `m`. -/
noncomputable def uOf (t : ℕ × ℕ × ℕ) : ℕ := qOf t ^ jOf t * ∏ i ∈ E.sᶜ, slot E.r t i ^ expm E.r t i
/-- The non-free part of `n`, without `q`. -/
noncomputable def vOf (t : ℕ × ℕ × ℕ) : ℕ := ∏ i ∈ E.sᶜ, slot E.r t i ^ expn E.r t i
/-- The prime labels, with junk `1` off the free slots. -/
noncomputable def pOf (t : ℕ × ℕ × ℕ) (i : Fin E.r) : ℕ := if i ∈ E.s then slot E.r t i else 1

variable {t : ℕ × ℕ × ℕ} (ht : t ∈ E.S)
include ht

lemma blocks_m : blocks E.s E.e (pOf (E := E) t) = ∏ i ∈ E.s, slot E.r t i ^ expm E.r t i := by
  unfold blocks; apply prod_congr rfl; intro i hi
  simp only [pOf, hi, ite_true, E.he t ht i hi]

lemma blocks_n : blocks E.s E.f (pOf (E := E) t) = ∏ i ∈ E.s, slot E.r t i ^ expn E.r t i := by
  unfold blocks; apply prod_congr rfl; intro i hi
  simp only [pOf, hi, ite_true, E.hf t ht i hi]

lemma m_split : t.1 = uOf (E := E) t * blocks E.s E.e (pOf (E := E) t) := by
  rw [blocks_m ht, uOf, mul_assoc, mul_comm (∏ i ∈ E.sᶜ, _), prod_mul_prod_compl]
  exact m_eq (E.sub ht) (E.card t ht)

lemma n_split : t.2.1 = qOf t ^ lOf t * (vOf (E := E) t * blocks E.s E.f (pOf (E := E) t)) := by
  rw [blocks_n ht, vOf, mul_comm (∏ i ∈ E.sᶜ, _), prod_mul_prod_compl]
  exact n_eq (E.sub ht) (E.card t ht)

lemma q_coprime_slot (i : Fin E.r) (a : ℕ) : (qOf t).Coprime (slot E.r t i ^ a) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes (q_prime ht) (slot_prime (E.card t ht) i)).mpr
    (slot_ne_q (E.card t ht) i).symm)

lemma coprime_slots (g g' : Fin E.r → ℕ) :
    (∏ i ∈ E.sᶜ, slot E.r t i ^ g i).Coprime (∏ i ∈ E.s, slot E.r t i ^ g' i) := by
  have hc := E.card t ht
  apply Nat.Coprime.prod_left; intro i hi
  apply Nat.Coprime.prod_right; intro j hj
  apply Nat.coprime_pow_primes _ _ (slot_prime hc i) (slot_prime hc j)
  intro h
  have := slot_injective hc h
  subst this
  exact (mem_compl.mp hi) hj

lemma q_coprime_prod (S : Finset (Fin E.r)) (g : Fin E.r → ℕ) :
    (qOf t).Coprime (∏ i ∈ S, slot E.r t i ^ g i) :=
  Nat.Coprime.prod_right fun i _ => q_coprime_slot ht i _

lemma sigma_prod (S : Finset (Fin E.r)) (g : Fin E.r → ℕ) :
    σ 1 (∏ i ∈ S, slot E.r t i ^ g i) = ∏ i ∈ S, σ 1 (slot E.r t i ^ g i) := by
  have hc := E.card t ht
  apply isMultiplicative_sigma.map_prod
  intro i _ j _ hij
  exact Nat.coprime_pow_primes _ _ (slot_prime hc i) (slot_prime hc j)
    fun h => hij (slot_injective hc h)

lemma ev_A : ev E t (Apoly E) = (uOf (E := E) t : ℚ) := by
  rw [Apoly, map_mul, map_mul, map_prod, uOf, Nat.cast_mul, Nat.cast_prod]
  rw [ev_X, ev_X]
  simp only [mI, val, Nat.cast_pow]
  congr 1
  · rw [pow_succ, mul_assoc, mul_inv_cancel₀ (q_cast_ne ht), mul_one]
  · apply prod_congr rfl; intro i hi
    have hi' := mem_compl.mp hi
    rw [map_mul, ev_X, ev_X, zmI_val E hi', ppiI_val E hi']
    simp only [val]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ (slot_cast_ne ht i), mul_one]

lemma ev_C : ev E t (Cpoly E) = 2 * ((qOf t - 1 : ℕ) : ℚ) * (vOf (E := E) t : ℚ) := by
  rw [Cpoly, map_mul, map_mul, map_prod, vOf, Nat.cast_prod, ev_X, map_ofNat]
  simp only [mI, val]
  rw [Nat.cast_sub (q_prime ht).one_le, Nat.cast_one]
  congr 1
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  rw [map_mul, ev_X, ev_X, znI_val E hi', ppiI_val E hi']
  simp only [val, Nat.cast_pow]
  rw [pow_succ, mul_assoc, mul_inv_cancel₀ (slot_cast_ne ht i), mul_one]

lemma sigma_uOf : (σ 1 (uOf (E := E) t) : ℚ) =
    (σ 1 (qOf t ^ jOf t) : ℚ) * ∏ i ∈ E.sᶜ, (σ 1 (slot E.r t i ^ expm E.r t i) : ℚ) := by
  rw [uOf, isMultiplicative_sigma.map_mul_of_coprime ((q_coprime_prod ht _ _).pow_left _),
    sigma_prod ht, Nat.cast_mul, Nat.cast_prod]

lemma ev_B : ev E t (Bpoly E) = (σ 1 (uOf (E := E) t) : ℚ) := by
  rw [sigma_uOf ht, Bpoly, map_mul, map_mul, map_prod, map_sub, map_one, ev_X, ev_X]
  simp only [mI, val]
  rw [sigma_cast _ _ (q_prime ht)]
  congr 1
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  rw [map_mul, map_sub, map_one, ev_X, ev_X, zmI_val E hi', qqiI_val E hi']
  simp only [val]
  rw [sigma_cast _ _ (slot_prime (E.card t ht) i)]

lemma ev_D : ev E t (Dpoly E) = (qOf t : ℚ) * (σ 1 (vOf (E := E) t) : ℚ) := by
  rw [Dpoly, map_mul, map_prod, vOf, sigma_prod ht, Nat.cast_prod, ev_X]
  simp only [mI, val]
  congr 1
  apply prod_congr rfl; intro i hi
  have hi' := mem_compl.mp hi
  rw [map_mul, map_sub, map_one, ev_X, ev_X, znI_val E hi', qqiI_val E hi']
  simp only [val]
  rw [sigma_cast _ _ (slot_prime (E.card t ht) i)]

omit ht in
lemma val_freeI (i : Fin E.r) : val E t (freeI E i).1 = (pOf (E := E) t i : ℚ) := by
  by_cases hi : i ∈ E.s
  · simp [freeI, pOf, hi, val]
  · simp [freeI, pOf, hi, val, oneI]

/-- The triple in the form required by `MarkedPrime.MarkedAt`. -/
lemma markedAt : MarkedPrime.MarkedAt E.s E.e E.f (uOf (E := E) t) (σ 1 (uOf (E := E) t) : ℕ)
    (2 * ((qOf t - 1 : ℕ) : ℚ) * (vOf (E := E) t : ℚ))
    ((qOf t : ℚ) * (σ 1 (vOf (E := E) t) : ℕ)) ((qOf t : ℚ) ^ (lOf t + 1))
    (fun i => (pOf (E := E) t i : ℚ)) := by
  have h := E.sub ht
  have hc := E.card t ht
  have hm := m_split ht
  have hn := n_split ht
  have hq := q_prime ht
  refine ⟨pOf (E := E) t, uOf (E := E) t, vOf (E := E) t, qOf t, jOf t, lOf t,
    hq, ?_, ?_, ?_, ?_, ?_, ?_, j_lt_l ht, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i hi; simp only [pOf, hi, ite_true]; exact slot_prime hc i
  · intro i hi j hj hij
    simp only [pOf, mem_coe.mp hi, mem_coe.mp hj, ite_true] at hij
    exact slot_injective hc hij
  · rw [blocks_m ht, uOf]
    exact Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left _ (q_coprime_prod ht _ _),
      coprime_slots ht _ _⟩
  · rw [blocks_n ht]; exact coprime_slots ht _ _
  · exact dvd_mul_right _ _
  · rw [← hm]; exact Nat.pow_succ_factorization_not_dvd h.1 hq
  · rw [blocks_n ht, vOf]
    exact Nat.Coprime.mul_right (q_coprime_prod ht _ _) (q_coprime_prod ht _ _)
  · rw [← hm, ← hn]; exact h.2.2.1
  · rw [← hm, ← hn]; exact h.2.2.2.1

end Point

/-! ### Membership in the head ring -/

lemma coord_mul_partner {c : Idx E} (hc : c.1 ≠ .one ∧ c.1 ≠ .two ∧ ∀ i, c.1 ≠ .free i) :
    MarkedChart.coord (chart E) c *
      MarkedChart.coord (chart E) (⟨c.1.partner, Coord.partner_valid c.2⟩ : Idx E) = 1 := by
  have h : Ideal.Quotient.mk (ideal E)
      ((X c * X (⟨c.1.partner, Coord.partner_valid c.2⟩ : Idx E) - 1 : MvPolynomial (Idx E) ℚ)) = 0 :=
    mk_eq_zero E fun t ht => by
      rw [map_sub, map_mul, ev_X, ev_X, map_one, val_partner ht hc, sub_self]
  rw [map_sub, map_one, sub_eq_zero, map_mul] at h
  exact h

lemma x_mul_partner {c : Idx E} (hc : c.1 ≠ .one ∧ c.1 ≠ .two ∧ ∀ i, c.1 ≠ .free i) :
    MarkedChart.x (chart E) c *
      MarkedChart.x (chart E) (⟨c.1.partner, Coord.partner_valid c.2⟩ : Idx E) = 1 := by
  simp only [MarkedChart.x, ← map_mul, coord_mul_partner E hc, map_one]

lemma torus_mem {c : Idx E} (hc : c.1 ≠ .one ∧ c.1 ≠ .two ∧ ∀ i, c.1 ≠ .free i) :
    MarkedChart.x (chart E) c ∈ headRing ℚ (MarkedChart.x (chart E)) :=
  Algebra.subset_adjoin ⟨c, _, rfl, x_mul_partner E hc⟩

lemma one_mem' : MarkedChart.x (chart E) (oneI E) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  rw [show oneI E = MarkedChart.oneI (chart E) from rfl, MarkedChart.x_one]; exact one_mem _

lemma idx_mem (c : Idx E) (hc : c.1 ≠ .one ∧ c.1 ≠ .two ∧ ∀ i, c.1 ≠ .free i) :
    MarkedChart.x (chart E) c ∈ headRing ℚ (MarkedChart.x (chart E)) := torus_mem E hc

lemma tI_mem {mk : Fin E.r → Coord E.r} {hv : ∀ i, i ∉ E.s → (mk i).Valid E.s}
    (hm : ∀ i, mk i ≠ .one ∧ mk i ≠ .two ∧ ∀ j, mk i ≠ .free j) (i : Fin E.r) :
    MarkedChart.x (chart E) (tI E mk hv i) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  by_cases hi : i ∈ E.s
  · rw [show tI E mk hv i = oneI E by simp [tI, hi]]; exact one_mem' E
  · exact torus_mem E (by rw [tI_val E hi]; exact hm i)

lemma inc_mk' (g : MvPolynomial (Idx E) ℚ) :
    algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E)) (Ideal.Quotient.mk (chart E).I g) =
      MvPolynomial.aeval (MarkedChart.x (chart E)) g := MarkedChart.inc_mk (chart E) g

lemma A_mem : algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E))
    (Ideal.Quotient.mk (chart E).I (Apoly E)) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  rw [inc_mk', Apoly, map_mul, map_mul, map_prod, aeval_X, aeval_X]
  refine mul_mem (mul_mem (torus_mem E (by simp [mI])) (torus_mem E (by simp [mI])))
    (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [map_mul, aeval_X, aeval_X]
  exact mul_mem (tI_mem E (by simp) i) (tI_mem E (by simp) i)

lemma B_mem : algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E))
    (Ideal.Quotient.mk (chart E).I (Bpoly E)) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  rw [inc_mk', Bpoly, map_mul, map_mul, map_prod, map_sub, map_one, aeval_X, aeval_X]
  refine mul_mem (mul_mem (sub_mem (torus_mem E (by simp [mI])) (one_mem _))
    (torus_mem E (by simp [mI]))) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [map_mul, map_sub, map_one, aeval_X, aeval_X]
  exact mul_mem (sub_mem (tI_mem E (by simp) i) (one_mem _)) (tI_mem E (by simp) i)

lemma C_mem : algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E))
    (Ideal.Quotient.mk (chart E).I (Cpoly E)) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  rw [inc_mk', Cpoly, map_mul, map_mul, map_prod, aeval_X, map_ofNat]
  refine mul_mem (mul_mem (ofNat_mem _ 2) (torus_mem E (by simp [mI])))
    (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [map_mul, aeval_X, aeval_X]
  exact mul_mem (tI_mem E (by simp) i) (tI_mem E (by simp) i)

lemma D_mem : algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E))
    (Ideal.Quotient.mk (chart E).I (Dpoly E)) ∈ headRing ℚ (MarkedChart.x (chart E)) := by
  rw [inc_mk', Dpoly, map_mul, map_prod, aeval_X]
  refine mul_mem (torus_mem E (by simp [mI])) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [map_mul, map_sub, map_one, aeval_X, aeval_X]
  exact mul_mem (sub_mem (tI_mem E (by simp) i) (one_mem _)) (tI_mem E (by simp) i)

lemma coords_mem (c : Idx E) : MarkedChart.x (chart E) c ∈ headRing ℚ (MarkedChart.x (chart E)) ∨
    c = twoIdx E ∨ ∃ j ∈ E.s, c = freeI E j := by
  obtain ⟨c0, hv⟩ := c
  by_cases h1 : c0 = .one
  · subst h1; left; exact one_mem' E
  by_cases h2 : c0 = .two
  · subst h2; right; left; rfl
  by_cases h3 : ∃ i, c0 = .free i
  · obtain ⟨i, rfl⟩ := h3
    right; right
    have hi : i ∈ E.s := hv
    exact ⟨i, hi, by simp [freeI, hi]⟩
  push Not at h3
  left
  exact torus_mem E ⟨h1, h2, h3⟩

/-- **The marked family** on the function field of the closure. -/
noncomputable def family : MarkedPrime.MarkedFamily ℚ (MarkedChart.x (chart E)) (Fin E.r) where
  R := MarkedChart.Ring (chart E)
  inc := algebraMap (MarkedChart.Ring (chart E)) (MarkedChart.Fn (chart E))
  inj := IsFractionRing.injective _ _
  coord := MarkedChart.coord (chart E)
  generic _ := rfl
  s := E.s
  e := E.e
  f := E.f
  active i hi := by
    obtain ⟨t, ht⟩ := E.inf.nonempty
    rcases slot_dvd (E.sub ht) (E.card t ht) i with h | h
    · exact Or.inl (E.he t ht i hi ▸ h)
    · exact Or.inr (E.hf t ht i hi ▸ h)
  marked := twoIdx E
  prime := freeI E
  a := Ideal.Quotient.mk (chart E).I (Apoly E)
  b := Ideal.Quotient.mk (chart E).I (Bpoly E)
  c := Ideal.Quotient.mk (chart E).I (Cpoly E)
  d := Ideal.Quotient.mk (chart E).I (Dpoly E)
  ha := A_mem E
  hb := B_mem E
  hc := C_mem E
  hd := D_mem E
  coords := coords_mem E
  points := MarkedChart.points (chart E)
  dense z w h := GenericSubfamily.separates z w fun ρ hρ => h _ ⟨ρ, hρ, rfl⟩
  pairs := by
    rintro t ⟨ρ, hρ, rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := gen_ev E hρ
    simp only [Ideal.Quotient.lift_mk, MarkedChart.coord]
    rw [ev_A hτ, ev_B hτ, ev_C hτ, ev_D hτ, ev_X]
    have hfun : (fun i => ev E τ (X (freeI E i))) = fun i => (pOf (E := E) τ i : ℚ) := by
      funext i; rw [ev_X, val_freeI]
    rw [hfun]
    exact markedAt hτ

/-- **Polynomial rigidity at the generic point of the closure.** -/
theorem affineRigid : AffineRigid ℚ (MarkedChart.x (chart E)) := rigid_of_shape (family E).shape

end AmicableBoundedOmega.MarkedPrimeChart
