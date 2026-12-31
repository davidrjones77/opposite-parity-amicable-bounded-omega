module

public import AmicableBoundedOmega.LogCanonicalSections

/-!
# From a dense family of pairs to sections

The coordinate ring R embeds in the function field. Rational evaluations
separate its elements. This suffices to transfer the equation from every
pair and the endpoint exclusions from a single pair to the generic point.
-/

@[expose] public section
noncomputable section

open ArithmeticFunction AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.ArcSection
open AffineLine

variable {k F ι τ : Type} [Field k] [Field F] [Algebra k F]

/-- Values of the odd heads, the free primes and the 2-block at one
rational point. The heads may vary from point to point. -/
def PairAt (s : Finset τ) (e f : τ → ℕ) (a b c d x : ℚ) (r : τ → ℚ) : Prop :=
  ∃ (p : τ → ℕ) (u v l : ℕ),
    (∀ i ∈ s, (p i).Prime) ∧ Set.InjOn p s ∧
    u.Coprime (blocks s e p) ∧ v.Coprime (blocks s f p) ∧ 0 < l ∧
    Odd (u * blocks s e p) ∧ Odd (v * blocks s f p) ∧
    sigma 1 (u * blocks s e p) = u * blocks s e p + 2^l * (v * blocks s f p) ∧
    sigma 1 (2^l * (v * blocks s f p)) = u * blocks s e p + 2^l * (v * blocks s f p) ∧
    a = u ∧ b = (sigma 1 u : ℕ) ∧ c = v ∧ d = (sigma 1 v : ℕ) ∧
    x = (2:ℚ)^(l+1) ∧ r = fun i => (p i : ℚ)

/-- A dense family on the affine chart, expressed by a separating set
of evaluations of regular functions. No open exclusions are assumed. -/
structure DensePairs (k : Type) [Field k] [Algebra k F] (x : ι → F) (τ : Type) where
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
  two : ι
  prime : τ → ι
  a : R
  b : R
  c : R
  d : R
  ha : inc a ∈ headRing k x
  hb : inc b ∈ headRing k x
  hc : inc c ∈ headRing k x
  hd : inc d ∈ headRing k x
  coords (i : ι) : x i ∈ headRing k x ∨ i = two ∨ ∃ j ∈ s, i = prime j
  points : Set (R →+* ℚ)
  dense : ∀ z w : R, (∀ ρ ∈ points, ρ z = ρ w) → z = w
  pairs : ∀ ρ ∈ points, PairAt s e f (ρ a) (ρ b) (ρ c) (ρ d)
    (ρ (coord two)) (fun i => ρ (coord (prime i)))

attribute [instance] DensePairs.ring

variable [DecidableEq τ]

theorem PairAt.laws {s : Finset τ} {e f : τ → ℕ} {a b c d x : ℚ} {r : τ → ℚ}
    (h : PairAt s e f a b c d x r) (he : ∀ i ∈ s, 0 < e i ∨ 0 < f i) :
    Equation s e f a b c d x r ∧ Good s e f a b c d x r := by
  obtain ⟨p, u, v, l, hp, hi, hu, hv, hl, hm, hn, hs, ht,
    rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨equation_of_pair s e f p u v l hp hi hu hv hn hs ht,
    good_of_pair s e f p u v l hp hi he hu hv hl hm hn hs ht⟩

/-- The two properties of the generic point follow by specialization. -/
def DensePairs.shape {x : ι → F} (T : DensePairs k x τ) : Shape k x τ := by
  have eqn : Equation T.s T.e T.f T.a T.b T.c T.d (T.coord T.two) (T.coord ∘ T.prime) := by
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
  have good : Good T.s T.e T.f T.a T.b T.c T.d (T.coord T.two) (T.coord ∘ T.prime) := by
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
  refine ⟨T.s, T.e, T.f, T.two, T.prime, _, _, _, _, T.ha, T.hb, T.hc, T.hd,
    T.coords, ?_, ?_⟩
  · simpa only [Function.comp_def, T.generic] using eqn.map T.inc
  · simpa only [Function.comp_def, T.generic] using good.map T.inc T.inj

/-- A dense family of arithmetic pairs on the indicated SNC model
forces sections for every log canonical exponent and big allowance H. -/
theorem qEff_of_dense_pairs [CharZero k] [Finite ι] {Y : Scheme.{0}} [IsIntegral Y]
    {π : Y ⟶ Sp k} {D : Set Y} [IsProjective π]
    (hD : SNC π D) (H : Y.Line) (hH : Big H)
    (x : ι → Y.Fn) (one : ι) (hx : x one = 1) (hinf : InfinityChart Y D x)
    (a : ℕ) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ →
      DensePairs k x τ → QEff (logCanonical π D ^ a * H) := by
  let := π.spFn.toAlgebra
  intro hgen T
  exact qEff_of_shape hD H hH x one hx hinf a hgen T.shape

end AmicableBoundedOmega.ArcSection
