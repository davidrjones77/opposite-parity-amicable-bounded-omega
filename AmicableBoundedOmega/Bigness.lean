import AmicableBoundedOmega.ModelChart
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-!
# Bigness of the pulled-back hyperplane bundle

`H = mp^* O(1)` is big:
`O(1)` restricted to the scheme-theoretic image `X₀` of `mp` is ample, hence big, and it
pulls back to a big bundle along `Y → X₀` because a nonempty open of `X₀` has affine
preimage, a basic open of the closure inside `U`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

instance : IsProjective (mp E) := (mp_spec E).1.projective
instance : IsProper (mp E) := IsProjective.isProper (mp E)

/-- The scheme-theoretic image of the model in projective space. -/
noncomputable abbrev X₀ : Scheme.{0} := (mp E).image

instance : IsIntegral (X₀ E) := OAI.NumberTheory.Vojta.Geometry.isIntegral_image (mp E)

/-- `O(1)` on the image. -/
noncomputable def L₀ : (X₀ E).Line :=
  ((mp E).imageι ≫ prod.snd).lineMap (PSpace.O1 (Option (Idx E)))

instance : IsAffineHom (prod.snd : P E ⟶ PSpace (Option (Idx E))) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)

lemma L₀_ample : (L₀ E).IsAmple := (PSpace.isAmple_O1 _).pull_affine _

lemma L₀_big : Big (L₀ E) := (L₀_ample E).big

/-- The bundle `H`. -/
noncomputable def Hb : (Yv E).Line := (mp E).toImage.lineMap (L₀ E)

lemma Hb_eq : Hb E = ((mp E) ≫ prod.snd).lineMap (PSpace.O1 (Option (Idx E))) := by
  rw [Hb, L₀, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← Category.assoc,
    Scheme.Hom.toImage_imageι]

/-! ### An affine piece -/

lemma exists_basic : ∃ g : Γ(W E, ⊤), (W E).basicOpen g ≤ U E ∧
    ((W E).basicOpen g : Set (W E)).Nonempty := by
  obtain ⟨w, hw⟩ := (U_dense E).nonempty
  obtain ⟨g, hg, hwg⟩ := (isAffineOpen_top (W E)).exists_basicOpen_le ⟨w, hw⟩ trivial
  exact ⟨g, hg, w, hwg⟩

/-- A basic open of the closure inside `U`. -/
noncomputable def gb : Γ(W E, ⊤) := (exists_basic E).choose
lemma gb_le : (W E).basicOpen (gb E) ≤ U E := (exists_basic E).choose_spec.1
lemma gb_ne : ((W E).basicOpen (gb E) : Set (W E)).Nonempty := (exists_basic E).choose_spec.2

/-- A lift of `gb` to the affine chart. -/
noncomputable def Gb : Γ(𝔸(Sig E; S₀), ⊤) := (toAff_surjective E (gb E)).choose
lemma Gb_spec : (toAff E).appTop (Gb E) = gb E := (toAff_surjective E (gb E)).choose_spec

lemma toAff_mem {w : W E} :
    toAff E w ∈ (𝔸(Sig E; S₀)).basicOpen (Gb E) ↔ w ∈ (W E).basicOpen (gb E) := by
  have h := Scheme.preimage_basicOpen_top (toAff E) (Gb E)
  rw [Gb_spec] at h
  rw [← h]; rfl

/-- The image of the closure is closed in the chart: points of the model over the chart
`none` come from the closure. -/
lemma mp_mem_range {y : Yv E} {a : 𝔸(Sig E; S₀)}
    (h : PSpace.ofAffine S₀ (none : Option (Idx E)) a = mp E y) : ∃ w, toAff E w = a := by
  let o := PSpace.ofAffine S₀ (none : Option (Idx E))
  let Z : Set 𝔸(Sig E; S₀) := Set.range (toAff E)
  have hZ : IsClosed Z := (toAff E).isClosedEmbedding.isClosed_range
  let T : Set (P E) := closure (o '' Z)
  have hT : o ⁻¹' T = Z := by
    rw [o.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage o.continuous,
      Set.preimage_image_eq _ o.isOpenEmbedding.injective, hZ.closure_eq]
  have hcl : IsClosed (mp E ⁻¹' T) := isClosed_closure.preimage (mp E).continuous
  have hj : Set.range (mdl E).j ⊆ mp E ⁻¹' T := by
    rintro _ ⟨u, rfl⟩
    rw [Set.mem_preimage, mp_j]
    exact subset_closure ⟨toAff E ((U E).ι u), ⟨_, rfl⟩, rfl⟩
  have hall : mp E y ∈ T := by
    have := hcl.closure_subset_iff.mpr hj
    rw [(mdl E).dense.closure_range] at this
    exact this (Set.mem_univ y)
  rw [← h] at hall
  have ha : a ∈ o ⁻¹' T := hall
  rw [hT] at ha
  exact ha

/-- The open of `ℙ`. -/
noncomputable def Oc : (P E).Opens :=
  PSpace.ofAffine S₀ (none : Option (Idx E)) ''ᵁ (𝔸(Sig E; S₀)).basicOpen (Gb E)

/-- The affine open of the model. -/
noncomputable def Vb : (Yv E).Opens := (mdl E).j ''ᵁ ((U E).ι ⁻¹ᵁ (W E).basicOpen (gb E))

lemma Vb_affine : IsAffineOpen (Vb E) := by
  rw [Vb, (mdl E).j.isAffineOpen_iff_of_isOpenImmersion,
    ← (U E).ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr (gb_le E)]
  exact (isAffineOpen_top _).basicOpen _

lemma image_mp (y : Yv E) : (mp E).imageι ((mp E).toImage y) = mp E y := by
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]

lemma emb_injective : Function.Injective (emb E) := (emb E).isEmbedding.injective

lemma preimage_le : (mp E).toImage ⁻¹ᵁ ((mp E).imageι ⁻¹ᵁ Oc E) ≤ Vb E := by
  intro y hy
  have hy' : mp E y ∈ Oc E := by
    have : (mp E).imageι ((mp E).toImage y) ∈ Oc E := hy
    rwa [image_mp] at this
  obtain ⟨a, ha, hay⟩ := hy'
  obtain ⟨w, rfl⟩ := mp_mem_range E hay
  have hw : w ∈ (W E).basicOpen (gb E) := (toAff_mem E).mp ha
  let u : (U E).toScheme := ⟨w, gb_le E hw⟩
  have hu : emb E u = mp E y := hay
  have hr : y ∈ mp E ⁻¹' Set.range (emb E) := ⟨u, hu⟩
  rw [(mp_spec E).1.preimage] at hr
  obtain ⟨u', rfl⟩ := hr
  have : u' = u := emb_injective E (by rw [← mp_j, hu])
  subst this
  exact ⟨u, hw, rfl⟩

lemma generic_mem : genericPoint (X₀ E) ∈ (mp E).imageι ⁻¹ᵁ Oc E := by
  obtain ⟨w₀, hw₀⟩ := gb_ne E
  let u₀ : (U E).toScheme := ⟨w₀, gb_le E hw₀⟩
  refine ((genericPoint_spec (X₀ E)).mem_open_set_iff ((mp E).imageι ⁻¹ᵁ Oc E).isOpen).mpr
    ⟨(mp E).toImage ((mdl E).j u₀), Set.mem_univ _, ?_⟩
  show (mp E).imageι ((mp E).toImage ((mdl E).j u₀)) ∈ Oc E
  rw [image_mp, mp_j]
  exact ⟨toAff E w₀, (toAff_mem E).mpr hw₀, rfl⟩

instance : IsProper (pStruct E) := IsProjective.isProper _
instance : CompactSpace (P E) := QuasiCompact.compactSpace_of_compactSpace (pStruct E)
instance : CompactSpace (X₀ E) := QuasiCompact.compactSpace_of_compactSpace (mp E).imageι
instance : QuasiSeparatedSpace (X₀ E) :=
  quasiSeparatedSpace_of_quasiSeparated ((mp E).imageι ≫ pStruct E)

/-- **Bigness.** `H = mp^* O(1)` is big on the model. -/
theorem Hb_big : Big (Hb E) :=
  (L₀_big E).pull_small (mp E).toImage (generic_mem E) (Vb_affine E) (preimage_le E)

end AmicableBoundedOmega.OppositeParity
