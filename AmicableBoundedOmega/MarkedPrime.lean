module

public import AmicableBoundedOmega.HeightContradiction
import all AmicableBoundedOmega.PolynomialCurves
import Mathlib.Tactic

/-!
# Marking the larger power of an arbitrary prime in an amicable pair

The base q can move among the arithmetic points. In the affine chart it is
a unit, with its inverse included, so it stays fixed on polynomial curves.
Absorb 2(q-1) and q into the two head coefficients to use the existing
polynomial theorem unchanged. No parity hypothesis is needed.
-/

@[expose] public section
noncomputable section

open ArithmeticFunction Finset
open AmicableBoundedOmega.AffineLine

namespace AmicableBoundedOmega.MarkedPrime

/-- If the q-block moves, its terminal reciprocal contribution is (q-1)/q.
The opposite member retains at least q^j in the numerator and at most q^j
in its divisor sum, even after deleting the free blocks. -/
theorem moving {q j a b : ℕ} (hq : q.Prime) (ha : q^j ∣ a)
    (hs : ¬ q^(j+1) ∣ sigma 1 a) (hb : q.Coprime b) :
    a * (q * sigma 1 b) + (q-1) * b * sigma 1 a ≠ sigma 1 a * (q * sigma 1 b) := by
  intro h
  have hc : q.Coprime (q-1) := hq.coprime_iff_not_dvd.mpr
    fun h => (Nat.le_of_dvd (by have := hq.two_le; omega) h).not_gt (by have := hq.pos; omega)
  have h₁ : q^(j+1) ∣ a * (q * sigma 1 b) := by
    rw [pow_succ, ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_right ha q) _
  have hle : (q-1)*b ≤ q * sigma 1 b := by
    by_contra! hlt
    have hp : 0 < sigma 1 a := Nat.pos_of_ne_zero fun hz => hs (by rw [hz]; exact dvd_zero _)
    have hlt' := Nat.mul_lt_mul_of_pos_right hlt hp
    rw [mul_comm (q * sigma 1 b), ← h] at hlt'
    omega
  have hcop : q.Coprime (q * sigma 1 b - (q-1)*b) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    apply (hq.coprime_iff_not_dvd.mp (hc.mul_right hb))
    exact (Nat.dvd_add_left hd).mp (by rw [Nat.add_sub_of_le hle]; exact dvd_mul_right _ _)
  apply hs
  apply (hcop.pow_left (j+1)).dvd_of_dvd_mul_left
  rw [Nat.sub_mul, mul_comm (q * sigma 1 b), ← h, Nat.add_sub_cancel]
  exact h₁

private theorem sigma_power {q : ℕ} (hq : q.Prime) (l : ℕ) :
    (sigma 1 (q^l) : ℚ) * (q - 1 : ℕ) = (q : ℚ)^(l+1) - 1 := by
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sum, Nat.cast_sub hq.one_lt.le]
  push_cast
  exact geom_sum_mul _ _

variable {ι : Type}

/-- Normalization of the polynomial balance at a finite value of the
marked power. This version also applies to any subset of the free slots. -/
theorem balance_iff (s : Finset ι) (e f : ι → ℕ) (p : ι → ℕ)
    (a b c d q l : ℕ) (hq : q.Prime) :
    Equation s e f (a : ℚ) b (2 * (q - 1 : ℕ) * c) (q * (d : ℚ)) ((q:ℚ)^(l+1))
      (fun i => (p i : ℚ)) ↔
    (a * blocks s e p) * (sigma 1 (q^l) * (d * sums s f p)) +
      (q^l * (c * blocks s f p)) * (b * sums s e p) =
        (b * sums s e p) * (sigma 1 (q^l) * (d * sums s f p)) := by
  unfold Equation balance
  rw [← sigma_power hq]
  have h0 : (2:ℚ) * (q-1:ℕ) * q ≠ 0 := by
    have : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
    have := hq.pos
    positivity
  conv_rhs => rw [← Nat.cast_inj (R := ℚ), ← mul_right_inj' h0]
  unfold blocks sums
  simp only [Nat.cast_add, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, pow_succ]
  constructor <;> intro h <;> linarith only [h]

/-- The opposite member can even be divisible by q. Its precise q-order
is j, strictly below the order l on the marked side. -/
theorem laws [DecidableEq ι] (s : Finset ι) (e f : ι → ℕ) (p : ι → ℕ)
    (u v q j l : ℕ) (hq : q.Prime) (hp : ∀ i ∈ s, (p i).Prime)
    (hinj : Set.InjOn p s) (active : ∀ i ∈ s, 0 < e i ∨ 0 < f i)
    (hu : u.Coprime (blocks s e p)) (hv : v.Coprime (blocks s f p))
    (huq : q^j ∣ u) (hj : ¬ q^(j+1) ∣ u * blocks s e p)
    (hl : j < l) (hvq : q.Coprime (v * blocks s f p))
    (hs : sigma 1 (u * blocks s e p) = u * blocks s e p + q^l * (v * blocks s f p))
    (ht : sigma 1 (q^l * (v * blocks s f p)) = u * blocks s e p + q^l * (v * blocks s f p)) :
    let a := (u : ℚ)
    let b := (sigma 1 u : ℚ)
    let c := (2:ℚ) * (q-1:ℕ) * v
    let d := (q:ℚ) * (sigma 1 v : ℚ)
    let x := (q:ℚ)^(l+1)
    let r := fun i => (p i : ℚ)
    Equation s e f a b c d x r ∧ Good s e f a b c d x r := by
  dsimp only
  constructor
  · rw [balance_iff _ _ _ _ _ _ _ _ _ _ hq]
    rw [actual_sigma hp hinj hu] at hs
    rw [isMultiplicative_sigma.map_mul_of_coprime (hvq.pow_left l), actual_sigma hp hinj hv] at ht
    rw [hs, ht]
    ring
  have hm0 : 0 < u * blocks s e p := Nat.pos_of_ne_zero (by
    intro he; exact hj (by rw [he]; exact dvd_zero _))
  have hn0 : 0 < v * blocks s f p := Nat.pos_of_ne_zero (by
    intro he; exact hq.coprime_iff_not_dvd.mp hvq (by rw [he]; exact dvd_zero _))
  have hdiv : ¬ q^(j+1) ∣ sigma 1 (u * blocks s e p) := by
    rw [hs, Nat.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow q hl) _)]
    exact hj
  constructor
  · intro I hi hI hbad
    rw [balance_iff _ _ _ _ _ _ _ _ _ _ hq] at hbad
    have ba := cut hp hinj hu hi
    have bc := cut hp hinj hv hi
    have em := blocks_cut u e p hi
    have en := blocks_cut v f p hi
    rw [em] at hm0 hs ht
    rw [en] at hn0 hs ht hvq
    rw [Nat.coprime_mul_iff_right] at hvq
    rw [← mul_assoc (q^l)] at hs ht
    have hmove : 1 < blocks I e p ∨ 1 < blocks I f p := by
      obtain ⟨i, hi'⟩ := hI
      exact (active i (hi hi')).imp (nontrivial hp hi hi') (nontrivial hp hi hi')
    have hlt := fixed_two (Nat.pos_of_mul_pos_right hm0)
      (Nat.mul_pos (pow_pos hq.pos l) (Nat.pos_of_mul_pos_right hn0))
      (Nat.pos_of_mul_pos_left hm0) (Nat.pos_of_mul_pos_left hn0) hmove ba.1
      (Nat.coprime_mul_iff_left.mpr ⟨hvq.2.pow_left l, bc.1⟩) hs ht
    rw [isMultiplicative_sigma.map_mul_of_coprime (hvq.1.pow_left l), ba.2, bc.2] at hlt
    exact hlt.ne' hbad
  · intro I hi hbad
    have ba := cut hp hinj hu hi
    have bc := cut hp hinj hv hi
    have hm : ¬ q^(j+1) ∣ sigma 1 (u * blocks (s \ I) e p) := by
      intro h
      apply hdiv
      rw [blocks_cut u e p hi, isMultiplicative_sigma.map_mul_of_coprime ba.1]
      exact dvd_mul_of_dvd_left h _
    have hn : q.Coprime (v * blocks (s \ I) f p) := by
      rw [blocks_cut v f p hi, Nat.coprime_mul_iff_right] at hvq
      exact hvq.1
    have hh := moving hq (dvd_mul_of_dvd_left huq _) hm hn
    rw [ba.2, bc.2] at hh
    apply hh
    apply (Nat.cast_injective (R := ℚ))
    unfold balance blocks sums at *
    simp only [Nat.cast_add, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
    linarith only [hbad]

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Vojta.Geometry
open AmicableBoundedOmega.ArcSection

variable {k F τ : Type} [Field k] [Field F] [Algebra k F]

/-- The base as well as both exponents may depend on the point. -/
def MarkedAt (s : Finset τ) (e f : τ → ℕ) (a b c d x : ℚ) (r : τ → ℚ) : Prop :=
  ∃ (p : τ → ℕ) (u v q j l : ℕ),
    q.Prime ∧ (∀ i ∈ s, (p i).Prime) ∧ Set.InjOn p s ∧
    u.Coprime (blocks s e p) ∧ v.Coprime (blocks s f p) ∧
    q^j ∣ u ∧ ¬ q^(j+1) ∣ u * blocks s e p ∧
    j < l ∧ q.Coprime (v * blocks s f p) ∧
    sigma 1 (u * blocks s e p) = u * blocks s e p + q^l * (v * blocks s f p) ∧
    sigma 1 (q^l * (v * blocks s f p)) = u * blocks s e p + q^l * (v * blocks s f p) ∧
    a = u ∧ b = (sigma 1 u : ℕ) ∧ c = 2 * (q-1:ℕ) * (v:ℚ) ∧ d = (q:ℚ) * (sigma 1 v : ℕ) ∧
    x = (q:ℚ)^(l+1) ∧ r = fun i => (p i : ℚ)

/-- A dense family on the affine chart, expressed by a separating set
of evaluations of regular functions. No open exclusions are assumed. -/
structure MarkedFamily (k : Type) [Field k] [Algebra k F] (x : ι → F) (τ : Type) where
  R : Type
  [ring : CommRing R]
  inc : R →+* F
  inj : Function.Injective inc
  coord : ι → R
  generic (i : ι) : inc (coord i) = x i
  s : Finset τ
  e : τ → ℕ
  f : τ → ℕ
  active : ∀ i ∈ s, 0 < e i ∨ 0 < f i
  marked : ι
  prime : τ → ι
  a : R
  b : R
  c : R
  d : R
  ha : inc a ∈ headRing k x
  hb : inc b ∈ headRing k x
  hc : inc c ∈ headRing k x
  hd : inc d ∈ headRing k x
  coords (i : ι) : x i ∈ headRing k x ∨ i = marked ∨ ∃ j ∈ s, i = prime j
  points : Set (R →+* ℚ)
  dense : ∀ z w : R, (∀ ρ ∈ points, ρ z = ρ w) → z = w
  pairs : ∀ ρ ∈ points, MarkedAt s e f (ρ a) (ρ b) (ρ c) (ρ d)
    (ρ (coord marked)) (fun i => ρ (coord (prime i)))

attribute [instance] MarkedFamily.ring

variable [DecidableEq τ]

theorem MarkedAt.laws {s : Finset τ} {e f : τ → ℕ} {a b c d x : ℚ} {r : τ → ℚ}
    (h : MarkedAt s e f a b c d x r) (he : ∀ i ∈ s, 0 < e i ∨ 0 < f i) :
    Equation s e f a b c d x r ∧ Good s e f a b c d x r := by
  obtain ⟨p, u, v, q, j, l, hq, hp, hi, hu, hv, huq, hj, hl, hvq, hs, ht,
    rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact AmicableBoundedOmega.MarkedPrime.laws s e f p u v q j l hq hp hi he hu hv huq hj hl hvq hs ht

/-- The two properties of the generic point follow by specialization. -/
def MarkedFamily.shape {x : ι → F} (T : MarkedFamily k x τ) : Shape k x τ := by
  have eqn : Equation T.s T.e T.f T.a T.b T.c T.d (T.coord T.marked) (T.coord ∘ T.prime) := by
    unfold Equation balance
    apply T.dense
    intro ρ hρ
    have h := ((T.pairs ρ hρ).laws T.active).1
    unfold Equation balance blocks sums at *
    simpa only [Function.comp_apply, map_mul, map_add, map_prod, map_pow, map_sum, map_sub,
      map_one, map_ofNat] using h
  have hne : T.points.Nonempty := by
    by_contra h
    have hz := T.dense 0 1 (fun ρ hρ => (h ⟨ρ, hρ⟩).elim)
    exact zero_ne_one (α := F) (by simpa using congrArg T.inc hz)
  have good : Good T.s T.e T.f T.a T.b T.c T.d (T.coord T.marked) (T.coord ∘ T.prime) := by
    obtain ⟨ρ, hρ⟩ := hne
    have h := ((T.pairs ρ hρ).laws T.active).2
    constructor
    · intro I hi hn hbad
      exact h.1 I hi hn (hbad.map ρ)
    · intro I hi hbad
      apply h.2 I hi
      unfold balance blocks sums at *
      simpa only [Function.comp_apply, map_mul, map_add, map_prod, map_pow, map_sum,
        map_one, map_ofNat] using congrArg ρ hbad
  refine ⟨T.s, T.e, T.f, T.marked, T.prime, _, _, _, _, T.ha, T.hb, T.hc, T.hd,
    T.coords, ?_, ?_⟩
  · simpa only [Function.comp_def, T.generic] using eqn.map T.inc
  · simpa only [Function.comp_def, T.generic] using good.map T.inc T.inj

/-- A dense family of arithmetic pairs on the indicated SNC model
forces sections for every log canonical exponent and big allowance H. -/
theorem qEff_of_marked [CharZero k] [Finite ι] {Y : Scheme.{0}} [IsIntegral Y]
    {π : Y ⟶ Sp k} {D : Set Y} [IsProjective π]
    (hD : SNC π D) (H : Y.Line) (hH : Big H)
    (x : ι → Y.Fn) (one : ι) (hx : x one = 1) (hinf : InfinityChart Y D x)
    (a : ℕ) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ →
      MarkedFamily k x τ → QEff (logCanonical π D ^ a * H) := by
  let := π.spFn.toAlgebra
  intro hgen T
  exact qEff_of_shape hD H hH x one hx hinf a hgen T.shape

variable {Y : Scheme.{0}} {π : Y ⟶ Sp k} {D E : Set Y} (h : Heights Y)

/-- The full numerical deduction on a supplied model. The last hypothesis
is the eventual rational-point inequality for D ∪ E, with counting term N.
The section theorem is applied with the smaller boundary D alone. -/
theorem no_marked_of_heights [CharZero k] [Finite ι]
    [IsIntegral Y] [IsProjective π] (hD : SNC π D) (hE : SNC π E)
    (he : boundaryIdeal (D ∪ E) = boundaryIdeal D * boundaryIdeal E)
    (H : Y.Line) (hH : Big H) (x : ι → Y.Fn) (one : ι) (hx : x one = 1)
    (hinf : InfinityChart Y D x)
    (L N : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hN : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, N i ≤ ε * L i)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hsize : ∀ᶠ i in atTop, h.h H i ≤ C * L i)
    (hprox : ∀ᶠ i in atTop, c * L i ≤ h.h (boundaryLine E) i)
    (hvojta : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ᶠ i in atTop,
      h.h (logCanonical π (D ∪ E)) i ≤ N i + ε * h.h H i + b) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ → MarkedFamily k x τ → False := by
  let := π.spFn.toAlgebra
  intro hgen T
  have hs := fun a => qEff_of_marked hD H hH x one hx hinf a hgen T
  obtain ⟨d, hd⟩ := h.tensor _ _ _ (log_union hD hE he)
  let ε := c / (2 * (1 + C))
  have hp : 0 < 2 * (1 + C) := by linarith
  have hε : 0 < ε := div_pos hc hp
  have hε' : ε * (2 * (1 + C)) = c := div_mul_cancel₀ _ hp.ne'
  obtain ⟨b, hb⟩ := hvojta ε hε
  refine h.no_negative hs L hL (b := b+d) (show 0 < c/2 by linarith) ?_ hsize
  filter_upwards [hd, hb, hN ε hε, hsize, hprox] with i hi hj hk hl hm
  linarith only [(abs_le.mp hi).1, hj, hk, mul_le_mul_of_nonneg_left hl hε.le,
    hm, congrArg (fun z => z * L i) hε']

end AmicableBoundedOmega.MarkedPrime
