import AmicableBoundedOmega.ProjectiveModel
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Function field and infinity chart of the model

The model `mdl E` is
birational to the closure `W E`, so the arithmetic family transfers to its function field.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.ArcSection

variable {k F F' ι τ : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

lemma headRing_map (x : ι → F) (ψ : F →ₐ[k] F') {z : F} (hz : z ∈ headRing k x) :
    ψ z ∈ headRing k (ψ ∘ x) := by
  have h : (headRing k x).map ψ ≤ headRing k (ψ ∘ x) := by
    rw [headRing, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, rfl, hij⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨i, j, rfl, by
      simp only [Function.comp_apply, ← map_mul, hij, map_one]⟩
  exact h ⟨z, hz, rfl⟩

/-- `DensePairs` along an embedding of function fields. -/
def DensePairs.map {x : ι → F} (T : DensePairs k x τ) (ψ : F →ₐ[k] F') :
    DensePairs k (ψ ∘ x) τ where
  R := T.R
  inc := ψ.toRingHom.comp T.inc
  inj := ψ.toRingHom.injective.comp T.inj
  coord := T.coord
  generic i := by simp [T.generic]
  s := T.s
  e := T.e
  f := T.f
  active := T.active
  two := T.two
  prime := T.prime
  a := T.a
  b := T.b
  c := T.c
  d := T.d
  ha := headRing_map x ψ T.ha
  hb := headRing_map x ψ T.hb
  hc := headRing_map x ψ T.hc
  hd := headRing_map x ψ T.hd
  coords i := (T.coords i).imp_left (headRing_map x ψ)
  points := T.points
  dense := T.dense
  pairs := T.pairs

end AmicableBoundedOmega.ArcSection

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

noncomputable abbrev Yv : Scheme.{0} := (mdl E).Y

instance : IsDominant (mdl E).j := ⟨(mdl E).dense⟩
instance : Nonempty (U E).toScheme := (U_dense E).nonempty.to_subtype
instance : IsIntegral (U E).toScheme := isIntegral_of_isOpenImmersion (U E).ι
instance : IsDominant (U E).ι := AlgebraicGeometry.Opens.isDominant_ι (U_dense E)

lemma birat_open {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i] [IsDominant i] : Birat i :=
  ⟨X, 𝟙 X, inferInstance, inferInstance, by rw [Category.id_comp]; infer_instance,
    by rw [Category.id_comp]; infer_instance⟩

/-- `Fn(Y) ≃ Fn(U)`. -/
noncomputable def eY : (Yv E).Fn ≃+* (U E).toScheme.Fn :=
  RingEquiv.ofBijective _ (birat_open (mdl E).j).bijective_mapFn

/-- `Fn(W) ≃ Fn(U)`. -/
noncomputable def eW : (W E).Fn ≃+* (U E).toScheme.Fn :=
  RingEquiv.ofBijective _ (birat_open (U E).ι).bijective_mapFn

/-- `Fn(W) ≃ Fn(Y)`. -/
noncomputable def ψWY : (W E).Fn ≃+* (Yv E).Fn := (eW E).trans (eY E).symm

/-- Functions on the closure in the function field of `W`. -/
noncomputable def gW : Ring E →+* (W E).Fn :=
  ((W E).presheaf.germ ⊤ (genericPoint (W E)) trivial).hom.comp
    (Scheme.ΓSpecIso (.of (Ring E))).inv.hom

lemma gW_injective : Function.Injective (gW E) := by
  refine (germ_injective_of_isIntegral (W E) (U := ⊤) (genericPoint (W E)) trivial).comp ?_
  intro a b h
  have := congrArg (Scheme.ΓSpecIso (.of (Ring E))).hom h
  simpa using this

instance : Nonempty (⊤ : (W E).Opens) := ⟨⟨genericPoint _, trivial⟩⟩

lemma gW_surj (z : (W E).Fn) : ∃ a b : Ring E, z = gW E a / gW E b := by
  have := functionField_isFractionRing_of_isAffineOpen (W E) ⊤ (isAffineOpen_top _)
  obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := Γ(W E, ⊤))
    (K := (W E).functionField) z
  refine ⟨(Scheme.ΓSpecIso _).hom a, (Scheme.ΓSpecIso _).hom b, ?_⟩
  have e : ∀ c : Γ(W E, ⊤), gW E ((Scheme.ΓSpecIso (.of (Ring E))).hom c) =
      algebraMap Γ(W E, ⊤) (W E).functionField c := fun c => by
    change ((W E).presheaf.germ ⊤ (genericPoint (W E)) trivial).hom
      ((Scheme.ΓSpecIso (.of (Ring E))).inv.hom ((Scheme.ΓSpecIso (.of (Ring E))).hom c)) = _
    simp only [Iso.hom_inv_id_apply]
    rfl
  rw [e, e]
  exact h.symm

/-- Functions on the closure in the function field of the model. -/
noncomputable def incY : Ring E →+* (Yv E).Fn := (ψWY E).toRingHom.comp (gW E)

lemma incY_injective : Function.Injective (incY E) :=
  (ψWY E).injective.comp (gW_injective E)

/-- The fraction field of the closure in the function field of the model. -/
noncomputable def φ : Fn E →+* (Yv E).Fn := IsFractionRing.lift (incY_injective E)

lemma φ_algebraMap (r : Ring E) : φ E (algebraMap (Ring E) (Fn E) r) = incY E r :=
  IsFractionRing.lift_algebraMap _ _

lemma φ_surjective : Function.Surjective (φ E) := by
  intro z
  obtain ⟨a, b, h⟩ := gW_surj E ((ψWY E).symm z)
  refine ⟨algebraMap _ _ a / algebraMap _ _ b, ?_⟩
  rw [map_div₀, φ_algebraMap, φ_algebraMap, incY, RingHom.comp_apply, RingHom.comp_apply,
    ← map_div₀, ← h]
  simp

/-- The coordinates on the model. -/
noncomputable def xY (c : Idx E) : (Yv E).Fn := φ E (x E c)

lemma xY_eq (c : Idx E) : xY E c = incY E (coord E c) := φ_algebraMap E _

/-! ### The coordinates as pulled-back ratios -/

lemma rawMap_rawOf_eq {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens) (t : Γ(Y, V)) {Uo : X.Opens}
    (e : Uo ≤ f ⁻¹ᵁ V) {w : X} (hw : w ∈ Uo) :
    f.rawMap (Y.rawOf V t) w = X.germOs Uo w hw (f.appLE V Uo e t) := by
  have hfw : f w ∈ V := e hw
  rw [Scheme.Hom.rawMap_apply, Scheme.rawOf_apply (X := Y) _ hfw,
    f.mapOs_germOs V w hfw t]
  simp only [Scheme.germOs, Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact (TopCat.Presheaf.germ_res_apply _ (homOfLE e) w hw _).symm

/-- The affine-to-projective map of the closure. -/
noncomputable abbrev aff : W E ⟶ P E := toAff E ≫ PSpace.ofAffine S₀ (none : Option (Idx E))

/-- The ratio raw function `Z_j/Z_i` on `ℙ`. -/
noncomputable def rr (i j : Option (Idx E)) : (P E).Raw :=
  (P E).rawOf (PSpace.relChart S₀ i) (PSpace.relRatio S₀ i j)

lemma atGen_W (c : Idx E) :
    (W E).atGen ((aff E).rawMap (rr E none (some c))) = gW E (coord E c) := by
  let j : Sig E := ⟨some c, Option.some_ne_none c⟩
  rw [Scheme.atGen_apply, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
    Scheme.Hom.rawMap_apply (toAff E), rr,
    rawMap_rawOf_eq (PSpace.ofAffine S₀ (none : Option (Idx E))) _ _
      (PSpace.preimage_ofAffine S₀ none).ge (show toAff E (genericPoint (W E)) ∈ ⊤ from trivial),
    PSpace.ofAffine_ratio S₀ none j,
    (toAff E).mapOs_germOs ⊤ (genericPoint (W E)) trivial]
  have h := AffineSpace.homOfVector_appTop_coord (wStruct E)
    (fun j : Sig E => sec E (coord E (sigIdx E j))) j
  change (W E).germOs _ _ _ ((toAff E).appTop _) = _
  erw [h]
  rfl

/-! ### Lifting to the model -/

/-- Pulled-back ratios on the model. -/
noncomputable def rY (i j : Option (Idx E)) : (Yv E).Raw := (mp E).rawMap (rr E i j)

lemma emb_eq : emb E = (U E).ι ≫ aff E := rfl

lemma eY_apply (z : (Yv E).Fn) : eY E z = (mdl E).j.mapFn z := rfl
lemma eW_apply (z : (W E).Fn) : eW E z = (U E).ι.mapFn z := rfl

lemma atGen_rY (c : Idx E) : (Yv E).atGen (rY E none (some c)) = xY E c := by
  apply (eY E).injective
  rw [eY_apply, ← Scheme.Hom.atGen_rawMap, rY,
    ← RingHom.comp_apply ((mdl E).j.rawMap) ((mp E).rawMap), ← Scheme.Hom.comp_rawMap,
    (mp_spec E).1.comm, emb_eq, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
    Scheme.Hom.atGen_rawMap, atGen_W, ← eW_apply, xY_eq, incY, RingHom.comp_apply]
  change _ = eY E ((eY E).symm (eW E (gW E (coord E c))))
  rw [RingEquiv.apply_symm_apply]

lemma val_ne_zero {mn : ℕ × ℕ} (hmn : mn ∈ E.S) (c : Coord E.r) : val E mn c ≠ 0 := by
  have hp := slot_cast_ne hmn
  have hq := slot_cast_sub_ne hmn
  cases c <;> simp [val, hp, hq]

lemma coord_ne_zero (c : Idx E) : coord E c ≠ 0 := by
  intro h
  obtain ⟨ρ, hρ⟩ := (gen_inf E).nonempty
  obtain ⟨mn, hmn, rfl⟩ := gen_ev hρ
  have h0 := (Ideal.Quotient.eq_zero_iff_mem.mp h) _ hρ
  rw [ev_X] at h0
  exact val_ne_zero E hmn c.1 h0

lemma xY_ne_zero (c : Idx E) : xY E c ≠ 0 := by
  rw [xY_eq]
  exact fun h => coord_ne_zero E c ((map_eq_zero_iff _ (incY_injective E)).mp h)

lemma xY_one : xY E (oneI E) = 1 := by rw [xY, x_one, map_one]

/-- The cocycle of the ratios on overlaps. -/
lemma rY_mul (i j k : Option (Idx E)) {t : Yv E} (hi : mp E t ∈ PSpace.relChart S₀ i)
    (hj : mp E t ∈ PSpace.relChart S₀ j) :
    rY E i j t * rY E j k t = rY E i k t := by
  simp only [rY, rr, Scheme.Hom.rawMap_apply]
  rw [Scheme.rawOf_apply (X := P E) _ hi, Scheme.rawOf_apply (X := P E) _ hj,
    Scheme.rawOf_apply (X := P E) _ hi, ← map_mul]
  congr 1
  simp only [Scheme.germOs, PSpace.relRatio]
  have g := fun (a : Option (Idx E)) (b : Option (Idx E)) (ha : mp E t ∈ PSpace.relChart S₀ a) =>
    (prod.snd : P E ⟶ PSpace (Option (Idx E))).germ_stalkMap_apply (PSpace.chart a) (mp E t) ha
      (PSpace.ratio a b)
  erw [← g i j hi, ← g j k hj, ← g i k hi, ← map_mul, PSpace.germ_ratio_mul]
  rfl

lemma mp_generic : mp E (genericPoint (Yv E)) ∈ PSpace.relChart S₀ (none : Option (Idx E)) := by
  have h := Scheme.Hom.genericPoint_map (mdl E).j
  rw [← h, mp_j]
  exact (emb_mem E _).1

lemma atGen_isUnit (c : Idx E) : IsUnit ((Yv E).atGen (rY E none (some c))) := by
  rw [atGen_rY]; exact (xY_ne_zero E c).isUnit

lemma mp_generic_all (i : Option (Idx E)) :
    mp E (genericPoint (Yv E)) ∈ PSpace.relChart S₀ i := by
  cases i with
  | none => exact mp_generic E
  | some c =>
    exact (isUnit_ratio E (mp E) none (some c) (mp_generic E)).mp (atGen_isUnit E c)

/-- Pivot coordinate of a chart. -/
def pv (i : Option (Idx E)) : Idx E := i.getD (oneI E)

lemma atGen_rY_none (i : Option (Idx E)) : (Yv E).atGen (rY E none i) = xY E (pv E i) := by
  cases i with
  | some c => exact atGen_rY E c
  | none =>
    rw [pv, Option.getD_none, xY_one, Scheme.atGen_apply, rY, rr, Scheme.Hom.rawMap_apply,
      Scheme.rawOf_apply (X := P E) _ (mp_generic E), PSpace.relRatio_self, map_one, map_one]
    rfl

lemma atGen_rY_all (i j : Option (Idx E)) :
    (Yv E).atGen (rY E i j) = xY E (pv E j) / xY E (pv E i) := by
  have h := rY_mul E none i j (mp_generic_all E none) (mp_generic_all E i)
  rw [← Scheme.atGen_apply (X := Yv E) (rY E none i), ← Scheme.atGen_apply (X := Yv E) (rY E i j),
    ← Scheme.atGen_apply (X := Yv E) (rY E none j)] at h
  rw [atGen_rY_none, atGen_rY_none] at h
  have hne : xY E (pv E i) ≠ 0 := xY_ne_zero E _
  rw [eq_div_iff hne, mul_comm, ← h]
  rfl

/-! ### Germs in the reduced ideal of a closed set -/

lemma germ_mem_vanishing {X : Scheme.{0}} {Z : Set X} (hZ : IsClosed Z) (V : X.affineOpens)
    (t : Γ(X, V)) (h : ∀ w ∈ Z, ∀ hw : w ∈ V.1, ¬ IsUnit (X.germOs V w hw t)) {y : X}
    (hy : y ∈ V.1) :
    X.germOs V y hy t ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).stalk y := by
  apply Scheme.IdealSheafData.germOs_mem_stalk
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  by_contra hn
  have hb : q ∈ V.2.fromSpec ⁻¹ᵁ X.basicOpen t := by
    rw [V.2.fromSpec_preimage_basicOpen]; exact hn
  have hw : V.2.fromSpec q ∈ V.1 := V.2.range_fromSpec.subset ⟨q, rfl⟩
  exact h _ hq hw ((X.mem_basicOpen _ _ hw).mp hb)

lemma isClosed_bdD : IsClosed (bdD E) := bdD_eq E ▸ isClosed_hyp E none

/-- **The infinity chart.** -/
theorem infinityChart : ArcSection.InfinityChart (Yv E) (bdD E) (xY E) := by
  intro y
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart S₀ (mp E y)
  have hn : ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i : Set (Yv E)) ∈ nhds y :=
    ((mp E) ⁻¹ᵁ PSpace.relChart S₀ i).isOpen.mem_nhds hi
  refine ⟨pv E i, rY E i none, xY_ne_zero E _, fun c => ?_, regAt_ratio E (mp E) i none hi, ?_,
    ?_, ?_⟩
  · have h := atGen_rY_all E i (some c)
    have hr : (Yv E).RegAt y (rY E i (some c)) := regAt_ratio E (mp E) i (some c) hi
    rw [← hr.toFn] at h
    change _ / _ ∈ _
    rw [show pv E (some c) = c from rfl] at h
    rw [← h]
    exact Scheme.toFn_mem _ _ _
  · have hr : (Yv E).RegAt y (rY E i none) := regAt_ratio E (mp E) i none hi
    rw [hr.toFn, atGen_rY_all, show pv E none = oneI E from rfl,
      xY_one]
  · obtain ⟨V, hyV, hV⟩ := Scheme.IdealSheafData.exists_affine_nhds hn
    have e : V.1 ≤ (mp E) ⁻¹ᵁ PSpace.relChart S₀ i := fun w hw => hV w hw
    rw [rY, rr, rawMap_rawOf_eq (mp E) _ _ e hyV, OAI.NumberTheory.Vojta.Geometry.boundaryIdeal,
      ]
    have hcl : closure (bdD E) = bdD E := (isClosed_bdD E).closure_eq
    have := germ_mem_vanishing (Z := closure (bdD E)) isClosed_closure V
      ((mp E).appLE _ V.1 e (PSpace.relRatio S₀ i none)) ?_ hyV
    · exact this
    intro w hw hwV
    rw [hcl, bdD_eq] at hw
    rw [← rawMap_rawOf_eq (mp E) _ _ e hwV]
    exact fun hu => hw ((isUnit_ratio E (mp E) i none (hV w hwV)).mp hu)
  · filter_upwards [hn] with t ht hD
    rw [bdD_eq] at hD
    exact (isUnit_ratio E (mp E) i none ht).mpr (not_not.mp hD)

/-! ### The family on the model -/

section Transport

/-- The arithmetic family on the function field of the model, with the `ℚ`-algebra
structure from the structure morphism (as in `ArcSection.no_dense_pairs_of_heights`). -/
noncomputable def densePairsY :
    letI := (mdl E).π.spFn.toAlgebra
    ArcSection.DensePairs ℚ (xY E) (Fin E.r) :=
  letI := (mdl E).π.spFn.toAlgebra
  (densePairs E).map (φ E).toRatAlgHom

theorem adjoin_eq_top_Y :
    letI := (mdl E).π.spFn.toAlgebra
    IntermediateField.adjoin ℚ (Set.range (xY E)) = ⊤ := by
  let := (mdl E).π.spFn.toAlgebra
  have h := congrArg (IntermediateField.map (φ E).toRatAlgHom) (adjoin_eq_top E)
  rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
  rw [show xY E = (φ E).toRatAlgHom ∘ x E from rfl, h, eq_top_iff]
  intro z _
  obtain ⟨w, rfl⟩ := φ_surjective E z
  exact ⟨w, trivial, rfl⟩

end Transport

end AmicableBoundedOmega.OppositeParity
