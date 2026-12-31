import AmicableBoundedOmega.HeightContradiction
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Charts with a marked coordinate

The data the height argument needs from an arithmetic family, with nothing specific
to amicable pairs: a prime ideal of a polynomial ring over `ℚ` (the closure of the family),
an infinite set of rational points of the closure that eventually avoids every proper closed
subset, a unit coordinate, a marked coordinate, nonvanishing coordinates, and a size function
`L` that is large at all but finitely many points.

The model, its boundaries and the height machine are built over an arbitrary chart in
`MarkedChart.Build`, `.Model`, `.Big`, `.Heights`. The opposite-parity theorem uses the chart
of `OppositeParity.Extracted`, with marked coordinate `2^(v₂(n)+1)`; a prime `q` that varies
with the pair gives the marked coordinate `q^(ℓ+1)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter

namespace AmicableBoundedOmega.MarkedChart

/-- A chart with a marked coordinate. -/
structure Chart where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  I : Ideal (MvPolynomial ι ℚ)
  [prime : I.IsPrime]
  pts : Set (MvPolynomial ι ℚ ⧸ I →+* ℚ)
  pts_infinite : pts.Infinite
  pts_zeros : ∀ f : MvPolynomial ι ℚ ⧸ I, f ≠ 0 → {t ∈ pts | t f = 0}.Finite
  one : ι
  one_eq : Ideal.Quotient.mk I (MvPolynomial.X one) = 1
  mark : ι
  coord_ne : ∀ c, Ideal.Quotient.mk I (MvPolynomial.X c) ≠ 0
  L : (MvPolynomial ι ℚ ⧸ I →+* ℚ) → ℝ
  L_large : ∀ B : ℝ, {t ∈ pts | L t ≤ B}.Finite

attribute [instance] Chart.fin Chart.dec Chart.prime

variable (E : Chart)

abbrev Idx := E.ι
abbrev ideal : Ideal (MvPolynomial (Idx E) ℚ) := E.I
abbrev Ring := MvPolynomial (Idx E) ℚ ⧸ ideal E

instance : IsDomain (Ring E) := Ideal.Quotient.isDomain _

abbrev Fn := FractionRing (Ring E)

/-- The coordinate functions. -/
noncomputable def coord (c : Idx E) : Ring E := Ideal.Quotient.mk _ (MvPolynomial.X c)

/-- The coordinates in the function field. -/
noncomputable def x (c : Idx E) : Fn E := algebraMap (Ring E) (Fn E) (coord E c)

abbrev oneI : Idx E := E.one
abbrev twoIdx : Idx E := E.mark
abbrev points : Set (Ring E →+* ℚ) := E.pts

lemma x_one : x E (oneI E) = 1 := by
  rw [x, coord, E.one_eq, map_one]

lemma coord_ne_zero (c : Idx E) : coord E c ≠ 0 := E.coord_ne c

lemma inc_mk (g : MvPolynomial (Idx E) ℚ) :
    algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ g) = MvPolynomial.aeval (x E) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    show algebraMap (Ring E) (Fn E) (Ideal.Quotient.mk _ (algebraMap ℚ _ a)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p c hp => rw [map_mul, map_mul, hp, map_mul, MvPolynomial.aeval_X]; rfl

theorem adjoin_eq_top : IntermediateField.adjoin ℚ (Set.range (x E)) = ⊤ := by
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

end AmicableBoundedOmega.MarkedChart

namespace AmicableBoundedOmega.ArcSection

/-- Polynomial rigidity is invariant under isomorphisms of function fields. -/
theorem AffineRigid.map {k F F' ι : Type} [Field k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] {x : ι → F} (h : AffineRigid k x) (e : F ≃ₐ[k] F') :
    AffineRigid k (e ∘ x) := by
  intro K _ _ _ _ _ _ φ P h0 hx
  let _ : Algebra F K := ((algebraMap F' K).comp e.toRingHom).toAlgebra
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k K r = algebraMap F' K (e (algebraMap k F r))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have := h K (φ.comp e.toAlgHom) P (fun i => h0 i) (fun i => hx i)
  intro i
  exact this i

end AmicableBoundedOmega.ArcSection

namespace AmicableBoundedOmega.ArcSection

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.LineBundle

variable {k ι : Type} [Field k] {Y : Scheme.{0}} {π : Y ⟶ Sp k} {D E : Set Y} (h : Heights Y)

/-- The numerical deduction on a supplied model, for any rigid affine chart. The last
hypothesis is the eventual rational-point inequality for `D ∪ E` with counting term `N`. -/
theorem no_rigid_of_heights [CharZero k] [Finite ι]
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
    IntermediateField.adjoin k (Set.range x) = ⊤ → AffineRigid k x → False := by
  let := π.spFn.toAlgebra
  intro hgen hrig
  have hs := fun a => qEff_of_rigid hD H hH x one hx hinf a hgen hrig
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

end AmicableBoundedOmega.ArcSection
