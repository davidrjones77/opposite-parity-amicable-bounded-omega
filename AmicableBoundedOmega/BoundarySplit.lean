module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial

/-!
# Splitting an SNC boundary into two marked parts

On a model with an SNC
boundary family `V`, any partition of the labels gives SNC sets `D` and `E` whose reduced
ideals multiply to the reduced ideal of `D ∪ E`. These are the hypotheses `hD`, `hE`, `he`
of `ArcSection.no_dense_pairs_of_heights`. The two parts may meet; they share no label.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Prelog LogSch
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.SNCSplit

variable {X S : Scheme.{0}} {f : X ⟶ S} {ι : Type} {V : ι → X.IdealSheafData}

/-- The union of the members with labels in `P`. -/
def part (V : ι → X.IdealSheafData) (P : ι → Prop) : Set X :=
  {x | ∃ i, P i ∧ x ∈ (V i).support}

lemma snc_part (hV : f.SNC V) (P : ι → Prop) : SNC f (part V P) := by
  refine ⟨{i // P i}, V ∘ Subtype.val, hV.restrict Subtype.val_injective, fun x => ?_⟩
  simp only [part, Set.mem_ofPred_eq, Function.comp_apply, Subtype.exists, exists_prop]

lemma boundaryIdeal_part [IsReduced S] (hV : f.SNC V) (P : ι → Prop) [DecidablePred P]
    [Fintype ι] : boundaryIdeal (part V P) = ∏ i ∈ Finset.univ.filter P, V i := by
  have := (hV.restrict (e := (Subtype.val : {i // P i} → ι)) Subtype.val_injective)
  rw [boundaryIdeal_eq_prod this (fun x => by
    simp only [part, Set.mem_ofPred_eq, Function.comp_apply, Subtype.exists, exists_prop])]
  exact (Finset.prod_subtype (Finset.univ.filter P) (fun i => by simp) (fun i => V i)).symm

/-- **SNC splitting with unmarked labels.** `D` and `E` come from disjoint label sets;
labels in neither (e.g. exceptional divisors over the singular interior) stay unmarked. -/
theorem split₂ [IsReduced S] (hV : f.SNC V) (P Q : ι → Prop) (hPQ : ∀ i, P i → ¬ Q i) :
    SNC f (part V P) ∧ SNC f (part V Q) ∧
      boundaryIdeal (part V P ∪ part V Q) = boundaryIdeal (part V P) * boundaryIdeal (part V Q) := by
  classical
  have := hV.finite
  let := Fintype.ofFinite ι
  refine ⟨snc_part hV P, snc_part hV Q, ?_⟩
  have hu : part V P ∪ part V Q = part V (fun i => P i ∨ Q i) := by
    ext x
    simp only [part, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, hp, h⟩ | ⟨i, hq, h⟩)
      · exact ⟨i, Or.inl hp, h⟩
      · exact ⟨i, Or.inr hq, h⟩
    · rintro ⟨i, hp | hq, h⟩
      · exact Or.inl ⟨i, hp, h⟩
      · exact Or.inr ⟨i, hq, h⟩
  rw [hu, boundaryIdeal_part hV, boundaryIdeal_part hV, boundaryIdeal_part hV,
    Finset.filter_or, Finset.prod_union]
  exact Finset.disjoint_filter.mpr fun i _ hp hq => hPQ i hp hq

open Scheme.IdealSheafData in
/-- **Locally principal zero sets are unions of labels.** Let `Z` be closed, cut out near
each of its points by a germ `s` that is invertible off the whole SNC boundary. If the
members are irreducible, `Z` is the union of the members it contains. Used for the pulled
back hyperplane at infinity (`D`) and for the zero locus of the 2-coordinate (`E`). -/
theorem eq_part {k : Type} [Field k] {π : X ⟶ Sp k} (hV : π.SNC V)
    (hirr : ∀ i, IsIrreducible ((V i).support : Set X)) {Z : Set X} (hZ : IsClosed Z)
    (hloc : ∀ y ∈ Z, ∃ s : X.Raw, X.RegAt y s ∧ ¬ IsUnit (s y) ∧
      (∀ᶠ t in 𝓝 y, ¬ IsUnit (s t) → t ∈ Z) ∧
      ∀ᶠ t in 𝓝 y, (∀ i, t ∉ (V i).support) → IsUnit (s t)) :
    Z = part V (fun i => ((V i).support : Set X) ⊆ Z) := by
  classical
  have := hV.finite
  let := Fintype.ofFinite ι
  refine Set.Subset.antisymm ?_ (fun t ht => ?_)
  swap
  · obtain ⟨i, hi, ht⟩ := ht
    exact hi ht
  intro y hy
  obtain ⟨s, hs, hsy, hZs, hu⟩ := hloc y hy
  obtain ⟨z, hz⟩ := (hV.sncAt y).exists_raw
  have hz0 := hz.self_of_nhds
  let g : ι → X.Os y := fun i => if h : y ∈ (V i).support then z ⟨i, h⟩ y else 1
  have hstalk : ∀ i, (V i).stalk y = Ideal.span {g i} := by
    intro i
    by_cases h : y ∈ (V i).support
    · simp only [g, h, dite_true]; exact (hz0.2.1 ⟨i, h⟩).2
    · simp only [g, h, dite_false, Ideal.span_singleton_one]
      exact not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp h)
  let B : Set X := {t | ∃ i, t ∈ (V i).support}
  have hfree := freeGenerators_labels (D := B) hV (fun _ => Iff.rfl) hstalk
  have hu' : ∀ᶠ t in 𝓝 y, t ∈ Bᶜ → IsUnit (s t) := by
    filter_upwards [hu] with t ht hb
    exact ht fun i hi => hb ⟨i, hi⟩
  obtain ⟨n, hn⟩ := hfree.monomial ((divisorial X Bᶜ).isLog y)
    ⟨s y, (mem_divisorialSub X Bᶜ hs).mpr hu'⟩
  have hn' : Associated (s y) (∏ i, g i ^ n i) := hn
  -- some active label divides `s y`
  obtain ⟨i, hni, hgi⟩ : ∃ i, n i ≠ 0 ∧ ¬ IsUnit (g i) := by
    by_contra hc
    push Not at hc
    apply hsy
    refine hn'.symm.isUnit (IsUnit.prod_iff.mpr ?_)
    intro i _
    by_cases h0 : n i = 0
    · rw [h0, pow_zero]; exact isUnit_one
    · exact (hc i h0).pow _
  have hi : y ∈ (V i).support := by
    by_contra h
    exact hgi (by simp only [g, h, dite_false]; exact isUnit_one)
  have hgz : g i = z ⟨i, hi⟩ y := by simp only [g, hi, dite_true]
  have hdvd : z ⟨i, hi⟩ y ∣ s y := by
    rw [← hgz]
    refine dvd_trans ?_ hn'.symm.dvd
    exact dvd_trans (dvd_pow_self _ hni) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨w, hw, hwc⟩ := X.exists_regAt c
  have hzi := (hz0.2.1 ⟨i, hi⟩).1
  have heq := hs.eventuallyEq (hzi.mul hw) (by rw [hc, ← hwc]; rfl)
  -- a neighbourhood of `y` in `V i` lies in `Z`
  have hev : ∀ᶠ t in 𝓝 y, t ∈ (V i).support → t ∈ Z := by
    filter_upwards [heq, hz, hZs] with t ht hzt hzs htV
    apply hzs
    rw [ht]
    intro hunit
    have hzu : IsUnit (z ⟨i, hi⟩ t) := isUnit_of_mul_isUnit_left hunit
    have := (hzt.2.1 ⟨i, hi⟩).2
    rw [Ideal.span_singleton_eq_top.mpr hzu] at this
    exact (mem_support_iff_stalk_ne_top _).mp htV this
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.mp hev
  have hsub : ((V i).support : Set X) ⊆ Z := by
    refine le_trans (subset_closure_inter_of_isPreirreducible_of_isOpen (hirr i).2 hUo
      ⟨y, hi, hyU⟩) (closure_minimal ?_ hZ)
    exact fun t ⟨htV, htU⟩ => hUsub htU htV
  exact ⟨i, hsub, hi⟩

end AmicableBoundedOmega.SNCSplit
