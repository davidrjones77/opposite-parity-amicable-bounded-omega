module

public import AmicableBoundedOmega.UntwistedChart
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcCriterion
import all OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcCriterion
import all OAI.NumberTheory.Vojta.Geometry.DenseOpen.TangentBasis
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-!
# From the affine chart of the pairs to sections of the logarithmic canonical bundle

Adapted from OpenAI's `DenseOpen/ArcCriterion.lean` at openai/math 25d68c071
(Apache 2.0, see OAI/LICENSE). We use its place and extension lemmas, with the
coordinates of the original affine embedding. Infinity may pull back with
multiplicities. Its reduced support D is the boundary for the log canonical
bundle. A big H is multiplied into the log canonical powers, with no tensor input.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.DenseOpen
open OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge

namespace AmicableBoundedOmega.ArcSection

variable {k ι τ : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
  {π : Y ⟶ Sp k} {D : Set Y}

/-- Stalk conditions for the pullback of the affine embedding's hyperplane
at infinity. On the chart p, its local equation is 1/x_p. We only require
this equation to vanish on D and be a unit locally off D. -/
def InfinityChart (Y : Scheme.{0}) [IsIntegral Y] (D : Set Y)
    (x : ι → Y.Fn) : Prop :=
  ∀ y : Y, ∃ (p : ι) (s : Y.Raw), x p ≠ 0 ∧ (∀ i, x i / x p ∈ Y.fnLocal y) ∧
    Y.RegAt y s ∧ Y.toFn y (s y) = 1 / x p ∧ s y ∈ (boundaryIdeal D).stalk y ∧
    ∀ᶠ t in 𝓝 y, t ∉ D → IsUnit (s t)

/-- An SNC projective model with a rigid affine chart
has a nonzero section of some positive power of (K_Y+D)^a ⊗ H for every a.
Here logCanonical is the actual scheme line bundle in the Vojta formalization. -/
theorem qEff_of_rigid [Finite ι] [IsProjective π]
    (hD : SNC π D) (H : Y.Line) (hH : Big H)
    (x : ι → Y.Fn) (one : ι) (hx : x one = 1) (hinf : InfinityChart Y D x)
    (a : ℕ) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ →
      AffineRigid k x → QEff (logCanonical π D ^ a * H) := by
  let := π.spFn.toAlgebra
  intro hgen hrigid
  have := hD.smooth
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have : CharZero Y.Fn := charZero_of_injective_algebraMap (algebraMap k Y.Fn).injective
  obtain ⟨n, b, c, hn, hc, hframe⟩ := chartGeneratorThm hD
  choose z hz using fun y => hD.exists_logChart y (hn y)
  choose e he using fun y => (hz y).dlog_basis
  choose p s hp hxp hs heq hmem hu using hinf
  have preserves (y : Y) (i : Fin n) (f : Y.Fn) (hf : f ∈ Y.fnLocal y) :
      Tangent.dual (e y) i f ∈ Y.fnLocal y := by
    let := (π.spOs y).toAlgebra
    have : IsScalarTower k (Y.Os y) Y.Fn :=
      .of_algebraMap_eq fun t => (π.toFn_spOs y t).symm
    exact @Tangent.dual_preserves k Y.Fn _ _ _ _ _ _ (e y) _ _ _ _ this (z y)
      (hz y).formallyEtale (he y) i f hf
  -- If x_p is integral then every boundary parameter is a unit.
  have inv (v : Place Y) (i : Fin n) (h : x (p v.y) ∈ v.O) :
      (Y.toFn v.y (z v.y i))⁻¹ ∈ v.O := by
    have hd := hmem v.y
    rw [(hz v.y).eqn, Ideal.mem_span_singleton] at hd
    have hi := dvd_trans (Finset.dvd_prod_of_mem (z v.y) (Finset.mem_univ i)) hd
    obtain ⟨r, hr⟩ := hi
    have hh := heq v.y
    rw [hr, map_mul] at hh
    rw [inv_eq_of_mul_eq_one_right (show Y.toFn v.y (z v.y i) *
        (Y.toFn v.y r * x (p v.y)) = 1 by
      rw [← mul_assoc, hh, div_mul_cancel₀ _ (hp _)])]
    exact mul_mem (v.includesLocal (Y.toFn_mem ..)) h
  -- For the logarithmic derivative use the true multiplicities.
  have logreg (y : Y) (i : Fin n) :
      Tangent.dual (e y) i (1 / x (p y)) / (1 / x (p y)) ∈ Y.fnLocal y := by
    obtain ⟨m, hm⟩ := (hz y).monomial hD.nc (hs y) (hu y)
    obtain ⟨u, eu⟩ := hm.symm
    rw [← heq y, ← eu, map_mul, map_prod]
    change _ * _ ∈ Tangent.logMonoid (Y.fnLocal y) (Tangent.dual (e y) i)
    refine mul_mem (prod_mem ?_) ?_
    · intro j _
      rw [map_pow]
      apply pow_mem
      change Tangent.dual (e y) i _ / _ ∈ Y.fnLocal y
      rw [Tangent.dual_log (he y)]
      split <;> simp
    · change Tangent.dual (e y) i _ / _ ∈ Y.fnLocal y
      rw [div_eq_mul_inv]
      exact mul_mem (preserves _ i _ (Y.toFn_mem ..)) (Y.toFn_inv_mem u.isUnit)
  let A : AffineData k Y.Fn ι (Place Y) :=
    { x := x, one := one, x_one := hx, gen := hgen
      good := ArcBridge.Good, O := Place.O
      base_mem := fun v t => v.includesLocal (π.spFn_mem _ t)
      cover := cover_places π
      p := fun v => p v.y
      xp_ne := fun v => hp v.y
      xp_pivot := fun v i => v.includesLocal (hxp _ i)
      r := n
      e := fun v => Tangent.dual (e v.y)
      y := fun v i => Y.toFn v.y (z v.y i)
      y_ne := fun v i => (hz v.y).toFn_ne_zero i
      y_mem := fun v _ => v.includesLocal (Y.toFn_mem ..)
      y_inv_mem := inv
      dlog_y := fun v => Tangent.dual_log (he v.y)
      good_mem := fun v hv i f hf =>
        v.includesLocal (preserves v.y i f ((mem_of_good hv _).mp hf))
      good_boundary := fun v _ i => v.includesLocal (logreg v.y i)
      h := fun v => H.coeff v.y
      h_ne := fun _ => H.coeff_ne_zero _
      big := big_local hH }
  obtain ⟨m, C, hm, hC, hr⟩ := section_of_rigid A hrigid (Tangent.dual b) a
  rw [← div_inv_eq_mul]
  refine conclude π _ _ _ c hc (fun y => b.det (e y))
    (fun y => (b.isUnit_det _).ne_zero) ?_ ⟨m, C, hm, hC, ?_⟩
  · intro y
    obtain ⟨u, hreg, hf⟩ := hframe y (z y) (hz y)
    have h : ⇑(e y) = _ := funext (he y)
    rw [h, ← hf]
    exact hreg.regular
  · intro v hv
    rw [← Tangent.dual_det, coeff_inv, div_inv_eq_mul, mul_comm _ (H.coeff v.y)]
    exact hr v hv

/-- An SNC projective model with the pair coordinates and endpoint exclusions
has a nonzero section of some positive power of (K_Y+D)^a ⊗ H for every a.
Here logCanonical is the actual scheme line bundle in the Vojta formalization. -/
theorem qEff_of_shape [Finite ι] [DecidableEq τ] [IsProjective π]
    (hD : SNC π D) (H : Y.Line) (hH : Big H)
    (x : ι → Y.Fn) (one : ι) (hx : x one = 1) (hinf : InfinityChart Y D x)
    (a : ℕ) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ →
      Shape k x τ → QEff (logCanonical π D ^ a * H) := by
  let := π.spFn.toAlgebra
  intro hgen T
  exact qEff_of_rigid hD H hH x one hx hinf a hgen (rigid_of_shape T)

end AmicableBoundedOmega.ArcSection
