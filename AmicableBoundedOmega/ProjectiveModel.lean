import AmicableBoundedOmega.GenericClosure
import AmicableBoundedOmega.BoundarySplit
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-!
# The projective model of the generic family

The affine closure
`W = Spec (Ring E)` maps into `𝔸^σ_ℚ` by its own coordinates (`σ = {j : Option (Idx E) // j ≠ none}`),
and `𝔸^σ_ℚ` is the chart `none` of `ℙ^{Option (Idx E)}_ℚ` (`PSpace.ofAffine`). On the smooth
locus of `W` with `x ≠ 0` OpenAI's resolution (`Resolution.resolve`) gives a smooth integral
projective model whose complement of the image is an SNC union of irreducible members.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

/-- The affine closure. -/
noncomputable abbrev W : Scheme.{0} := Spec (.of (Ring E))

/-- Its structure morphism. -/
noncomputable def wStruct : W E ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Ring E)))

/-- Affine chart indices. -/
abbrev Sig := {j : Option (Idx E) // j ≠ none}

/-- The label of an affine chart index. -/
def sigIdx (j : Sig E) : Idx E := j.1.get (Option.ne_none_iff_isSome.mp j.2)

/-- A function on the closure as a global section. -/
noncomputable def sec (r : Ring E) : Γ(W E, ⊤) := (Scheme.ΓSpecIso (.of (Ring E))).inv r

/-- The coordinate map into affine space. -/
noncomputable def toAff : W E ⟶ 𝔸(Sig E; Spec (.of ℚ)) :=
  AffineSpace.homOfVector (wStruct E) fun j => sec E (coord E (sigIdx E j))

lemma toAff_over : toAff E ≫ 𝔸(Sig E; Spec (.of ℚ)) ↘ Spec (.of ℚ) = wStruct E :=
  AffineSpace.homOfVector_over _ _

lemma sec_algebraMap (q : ℚ) :
    sec E (algebraMap ℚ (Ring E) q) =
      (wStruct E).appTop ((Scheme.ΓSpecIso (.of ℚ)).inv q) := by
  unfold sec wStruct
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

lemma toAff_surjective : Function.Surjective (toAff E).appTop := by
  intro a
  obtain ⟨r, rfl⟩ : ∃ r, sec E r = a :=
    ⟨(Scheme.ΓSpecIso (.of (Ring E))).hom a, by simp [sec]⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  let R := (toAff E).appTop.hom.range
  suffices h : sec E (Ideal.Quotient.mk _ P) ∈ R from h
  induction P using MvPolynomial.induction_on with
  | C q =>
    have : Ideal.Quotient.mk (ideal E) (MvPolynomial.C q) = algebraMap ℚ (Ring E) q := rfl
    rw [this, sec_algebraMap, ← toAff_over E, Scheme.Hom.comp_appTop]
    exact ⟨_, rfl⟩
  | add p q hp hq =>
    rw [map_add]; unfold sec at *; rw [map_add]; exact R.add_mem hp hq
  | mul_X p c hp =>
    rw [map_mul]; unfold sec at *; rw [map_mul]
    refine R.mul_mem hp ⟨AffineSpace.coord _ (⟨some c, Option.some_ne_none c⟩ : Sig E), ?_⟩
    rw [toAff, AffineSpace.homOfVector_appTop_coord]
    rfl

instance : IsClosedImmersion (toAff E) :=
  IsClosedImmersion.of_surjective_of_isAffine _ (toAff_surjective E)

/-! ### The smooth open and the immersion into projective space -/

instance : IsNoetherianRing (MvPolynomial (Idx E) ℚ) := inferInstance

instance : Algebra.FinitePresentation ℚ (Ring E) :=
  Algebra.FinitePresentation.quotient (IsNoetherian.noetherian (ideal E))

instance : LocallyOfFinitePresentation (wStruct E) := by
  rw [wStruct, LocallyOfFinitePresentation.SpecMap_iff]
  exact (RingHom.finitePresentation_algebraMap).mpr inferInstance

instance : IsIntegral (W E) := inferInstance

/-- The 2-coordinate as a global section. -/
noncomputable def xs : Γ(W E, ⊤) := sec E (coord E (twoIdx E))

/-- The smooth locus away from `x = 0`. -/
noncomputable def U : (W E).Opens := (wStruct E).smoothLocus ⊓ (W E).basicOpen (xs E)

lemma coord_two_ne_zero : coord E (twoIdx E) ≠ 0 := by
  intro h
  obtain ⟨ρ, hρ⟩ := (gen_inf E).nonempty
  obtain ⟨mn, -, rfl⟩ := gen_ev hρ
  have h0 := (Ideal.Quotient.eq_zero_iff_mem.mp h) _ hρ
  rw [ev_X] at h0
  simp [twoIdx, val] at h0

lemma basicOpen_nonempty : ((W E).basicOpen (xs E) : Set (W E)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have : (W E).basicOpen (xs E) = ⊥ := TopologicalSpace.Opens.ext h
  rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at this
  apply coord_two_ne_zero E
  have h2 := congrArg (Scheme.ΓSpecIso (.of (Ring E))).hom this
  simpa [xs, sec] using h2

lemma U_dense : Dense (U E : Set (W E)) := by
  obtain ⟨y, hy⟩ := ((wStruct E).dense_smoothLocus_of_perfectField).inter_open_nonempty _
    ((W E).basicOpen (xs E)).isOpen (basicOpen_nonempty E)
  exact (U E).isOpen.dense ⟨y, hy.2, hy.1⟩

instance : Smooth ((U E).ι ≫ wStruct E) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ => x.2.1

/-- The ambient projective space over `ℚ`. -/
noncomputable abbrev P : Scheme.{0} := Spec (.of ℚ) ⨯ PSpace (Option (Idx E))

/-- Its structure morphism. -/
noncomputable abbrev pStruct : P E ⟶ Spec (.of ℚ) := prod.fst

/-- The immersion of the smooth open into projective space. -/
noncomputable def emb : (U E).toScheme ⟶ P E :=
  (U E).ι ≫ toAff E ≫ PSpace.ofAffine (Spec (.of ℚ)) (none : Option (Idx E))

instance : IsImmersion (emb E) := by unfold emb; infer_instance

lemma emb_struct : emb E ≫ pStruct E = (U E).ι ≫ wStruct E := by
  simp only [emb, pStruct, Category.assoc, PSpace.ofAffine_fst, toAff_over]

instance : IsQuasiProjective (pStruct E) := IsProjective.isQuasiProjective _

/-- **The resolved model.** -/
theorem exists_model : ∃ (M : Resolution.Model (emb E ≫ pStruct E)) (p : M.Y ⟶ P E),
    M.Resolves (emb E) (pStruct E) p ∧ IsProjective M.π ∧ IsIntegral M.Y := by
  have := Resolution.assemblyStep
  have hs : Smooth (emb E ≫ pStruct E) := by rw [emb_struct]; infer_instance
  obtain ⟨M, p, hp⟩ := Resolution.resolve (emb E) (pStruct E) hs
  have hproj : IsProjective M.π := hp.projective_comp inferInstance
  have : Nonempty (U E).toScheme := (U_dense E).nonempty.to_subtype
  have : IsIntegral (U E).toScheme := isIntegral_of_isOpenImmersion (U E).ι
  have : IsDominant M.j := ⟨M.dense⟩
  have := OAI.NumberTheory.Vojta.Geometry.irreducibleSpace_of_isDominant M.j
  have : IsReduced (Spec (.of ℚ)) := inferInstance
  have := Smooth.isReduced M.π
  exact ⟨M, p, hp, hproj, isIntegral_of_irreducibleSpace_of_isReduced _⟩

/-! ### Charts -/

/-- The base. -/
noncomputable abbrev S₀ : Scheme.{0} := Spec (.of ℚ)

/-- The index of the 2-coordinate in the ambient projective space. -/
abbrev twoP : Option (Idx E) := some (twoIdx E)

lemma mem_charts {w : W E} (hw : w ∈ (W E).basicOpen (xs E)) :
    PSpace.ofAffine S₀ (none : Option (Idx E)) (toAff E w) ∈
      PSpace.relChart S₀ (none : Option (Idx E)) ⊓ PSpace.relChart S₀ (twoP E) := by
  let j : Sig E := ⟨twoP E, Option.some_ne_none _⟩
  have h1 : toAff E w ∈ (𝔸(Sig E; S₀)).basicOpen (AffineSpace.coord S₀ j) := by
    have := Scheme.preimage_basicOpen_top (toAff E) (AffineSpace.coord S₀ j)
    rw [toAff, AffineSpace.homOfVector_appTop_coord] at this
    have hw' : w ∈ (W E).basicOpen (sec E (coord E (sigIdx E j))) := hw
    rw [← this] at hw'
    exact hw'
  have h2 := Scheme.basicOpen_appLE (PSpace.ofAffine S₀ (none : Option (Idx E))) ⊤
    (PSpace.relChart S₀ (none : Option (Idx E))) (PSpace.preimage_ofAffine S₀ none).ge
    (PSpace.relRatio S₀ (none : Option (Idx E)) (twoP E))
  rw [PSpace.ofAffine_ratio S₀ none j, PSpace.basicOpen_relRatio] at h2
  have h3 : toAff E w ∈ (⊤ : (𝔸(Sig E; S₀)).Opens) ⊓
      PSpace.ofAffine S₀ (none : Option (Idx E)) ⁻¹ᵁ
        (PSpace.relChart S₀ (none : Option (Idx E)) ⊓ PSpace.relChart S₀ (twoP E)) := by
    rw [← h2]; exact h1
  exact h3.2

lemma emb_mem (u : (U E).toScheme) :
    emb E u ∈ PSpace.relChart S₀ (none : Option (Idx E)) ⊓ PSpace.relChart S₀ (twoP E) :=
  mem_charts E u.2.2

/-- A ratio germ pulled back to `Y` is a unit exactly at points of the target chart. -/
lemma isUnit_ratio {Y : Scheme.{0}} (f : Y ⟶ P E) (i j : Option (Idx E)) {t : Y}
    (ht : f t ∈ PSpace.relChart S₀ i) :
    IsUnit (f.rawMap ((P E).rawOf (PSpace.relChart S₀ i) (PSpace.relRatio S₀ i j)) t) ↔
      f t ∈ PSpace.relChart S₀ j := by
  rw [Scheme.Hom.rawMap_apply, Scheme.rawOf_apply (X := P E) _ ht]
  change IsUnit ((f.stalkMap t).hom ((P E).presheaf.germ _ (f t) ht _)) ↔ _
  rw [isUnit_map_iff (f.stalkMap t).hom, ← Scheme.mem_basicOpen _ _ _ ht,
    PSpace.basicOpen_relRatio]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

lemma regAt_ratio {Y : Scheme.{0}} (f : Y ⟶ P E) (i j : Option (Idx E)) {t : Y}
    (ht : f t ∈ PSpace.relChart S₀ i) :
    Y.RegAt t (f.rawMap ((P E).rawOf (PSpace.relChart S₀ i) (PSpace.relRatio S₀ i j))) :=
  Scheme.RegAt.map f t (Scheme.regOn_rawOf (P E) _ _ _ ht)

/-! ### The model and its two boundaries -/

/-- The resolved model. -/
noncomputable def mdl : Resolution.Model (emb E ≫ pStruct E) := (exists_model E).choose

/-- Its projective morphism to `ℙ`. -/
noncomputable def mp : (mdl E).Y ⟶ P E := (exists_model E).choose_spec.choose

lemma mp_spec : (mdl E).Resolves (emb E) (pStruct E) (mp E) ∧ IsProjective (mdl E).π ∧
    IsIntegral (mdl E).Y := (exists_model E).choose_spec.choose_spec

instance : IsProjective (mdl E).π := (mp_spec E).2.1
instance : IsIntegral (mdl E).Y := (mp_spec E).2.2

/-- The pulled-back coordinate hyperplane `Z_j = 0`. -/
def hyp (j : Option (Idx E)) : Set (mdl E).Y := {y | mp E y ∉ PSpace.relChart S₀ j}

lemma isClosed_hyp (j : Option (Idx E)) : IsClosed (hyp E j) :=
  ((PSpace.relChart S₀ j).isOpen.preimage (mp E).continuous).isClosed_compl

lemma mp_j (u : (U E).toScheme) : mp E ((mdl E).j u) = emb E u := by
  have h := (mp_spec E).1.comm
  have := congrArg (fun g : (U E).toScheme ⟶ P E => g u) h
  simpa using this

lemma off_boundary {t : (mdl E).Y} (ht : ∀ l, t ∉ ((mdl E).V l).support)
    {j : Option (Idx E)} (hj : j = none ∨ j = twoP E) : mp E t ∈ PSpace.relChart S₀ j := by
  obtain ⟨u, rfl⟩ := ((mdl E).range t).mpr ht
  rw [mp_j]
  rcases hj with rfl | rfl
  · exact (emb_mem E u).1
  · exact (emb_mem E u).2

open SNCSplit in
/-- Each of the two hyperplanes is a union of boundary members. -/
theorem hyp_eq_part {j : Option (Idx E)} (hj : j = none ∨ j = twoP E) :
    hyp E j = part (mdl E).V (fun l => (((mdl E).V l).support : Set _) ⊆ hyp E j) := by
  refine eq_part (mdl E).snc (mdl E).irreducible (isClosed_hyp E j) ?_
  intro y hy
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart S₀ (mp E y)
  refine ⟨_, regAt_ratio E (mp E) i j hi, (isUnit_ratio E (mp E) i j hi).not.mpr hy, ?_, ?_⟩
  · have hn : ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i : Set _) ∈ nhds y :=
      ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i).isOpen.mem_nhds hi
    filter_upwards [hn] with t ht hu
    exact fun hc => hu ((isUnit_ratio E (mp E) i j ht).mpr hc)
  · have hn : ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i : Set _) ∈ nhds y :=
      ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i).isOpen.mem_nhds hi
    filter_upwards [hn] with t ht hoff
    exact (isUnit_ratio E (mp E) i j ht).mpr (off_boundary E hoff hj)

/-- Labels of `D`: members at infinity. -/
def labD (l : Fin (mdl E).n) : Prop := (((mdl E).V l).support : Set _) ⊆ hyp E none
/-- Labels of `E`: members over `x = 0` not at infinity. -/
def labE (l : Fin (mdl E).n) : Prop :=
  (((mdl E).V l).support : Set _) ⊆ hyp E (twoP E) ∧ ¬ labD E l

/-- The reduced boundary at infinity. -/
def bdD : Set (mdl E).Y := SNCSplit.part (mdl E).V (labD E)
/-- The extra components of `x = 0`. -/
def bdE : Set (mdl E).Y := SNCSplit.part (mdl E).V (labE E)

theorem bdD_eq : bdD E = hyp E none := (hyp_eq_part E (Or.inl rfl)).symm

theorem hyp_two_sub : hyp E (twoP E) ⊆ bdD E ∪ bdE E := by
  rw [hyp_eq_part E (Or.inr rfl)]
  rintro t ⟨l, hl, ht⟩
  by_cases hd : labD E l
  · exact Or.inl ⟨l, hd, ht⟩
  · exact Or.inr ⟨l, ⟨hl, hd⟩, ht⟩

open OAI.NumberTheory.Vojta.Geometry in
/-- **SNC boundaries of the model** (`hD`, `hE`, `he` of `no_dense_pairs_of_heights`). -/
theorem boundaries : SNC (mdl E).π (bdD E) ∧ SNC (mdl E).π (bdE E) ∧
    boundaryIdeal (bdD E ∪ bdE E) = boundaryIdeal (bdD E) * boundaryIdeal (bdE E) :=
  SNCSplit.split₂ (mdl E).snc (labD E) (labE E) fun _ hd he => he.2 hd

end AmicableBoundedOmega.OppositeParity
