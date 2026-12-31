import AmicableBoundedOmega.MarkedChart.Heights
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# The size input over a chart

Along the sequence of rational points the height of `Hb = mp^*O(1)` is at most `C · L`,
provided every coordinate has height `O(L)` at the points (`SizeHyp`). The Weil height of
`Hb` agrees with the projective height of the values of the generating sections `X_j`
pulled back from `ℙ` (OpenAI's `IsWeil.projective`); at the points these values are a
nonzero multiple of the coordinate vector `(1, x_c)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.MarkedChart

variable (E : Chart)

/-! ### Coordinates at rational points -/

/-- The pulled-back affine coordinate `Z_c / Z_∞` on `W` is the coordinate function. -/
lemma aff_rr (c : Idx E) : (aff E).rawMap (rr E none (some c)) = Sp.raw (coord E c) := by
  funext w
  let j : Sig E := ⟨some c, Option.some_ne_none c⟩
  rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply,
    Scheme.Hom.rawMap_apply (toAff E), rr,
    rawMap_rawOf_eq (PSpace.ofAffine S₀ (none : Option (Idx E))) _ _
      (PSpace.preimage_ofAffine S₀ none).ge (show toAff E w ∈ ⊤ from trivial),
    PSpace.ofAffine_ratio S₀ none j,
    (toAff E).mapOs_germOs ⊤ w trivial]
  have h := AffineSpace.homOfVector_appTop_coord (wStruct E)
    (fun j : Sig E => sec E (coord E (sigIdx E j))) j
  change (W E).germOs _ _ _ ((toAff E).appTop _) = _
  erw [h, Sp.raw_eq_germ]
  rfl

/-- The rational point of `W` behind `Pseq E n`. -/
noncomputable def wP (n : ℕ) : (W E).pt ℚ := Sp.pt (tseq E n).1

lemma mp_pt (n : ℕ) : (mp E).pt (Pseq E n) = (aff E).pt (wP E n) := by
  apply Scheme.pt.ext
  change (upt E (tseq E n).2 ≫ (mdl E).j) ≫ mp E = wpt E (tseq E n).1 ≫ aff E
  rw [Category.assoc, (mp_spec E).1.comm, emb_eq, ← Category.assoc, upt_fac]

/-- Coordinate values along the sequence. -/
noncomputable def vY (n : ℕ) (j : Option (Idx E)) : ℚ :=
  Option.elim j 1 fun c => (tseq E n).1 (coord E c)

lemma eval_rY (n : ℕ) (c : Idx E) :
    (Pseq E n).eval (rY E none (some c)) = (tseq E n).1 (coord E c) := by
  rw [rY, ← Scheme.pt.eval_pt, mp_pt, Scheme.pt.eval_pt, aff_rr, Sp.eval_raw, wP,
    Sp.toRingHom_pt]


/-! ### The pulled-back sections at the points -/

/-- The map to `ℙ`. -/
noncomputable abbrev gP : Yv E ⟶ PSpace (Option (Idx E)) := mp E ≫ prod.snd

/-- The generating sections of `Hb`. -/
noncomputable def sP (j : Option (Idx E)) : (Yv E).Raw := (gP E).rawMap (PSpace.X j)

lemma mp_mem (n : ℕ) : mp E (Pseq E n).support ∈ PSpace.relChart S₀ (none : Option (Idx E)) := by
  have h : mp E (Pseq E n).support = aff E (wP E n).support := by
    rw [← Scheme.pt.support_pt, mp_pt, Scheme.pt.support_pt]
  rw [h, aff, Scheme.Hom.comp_apply]
  exact (Scheme.Hom.mem_preimage _).mp
    ((PSpace.preimage_ofAffine S₀ none).ge (show toAff E (wP E n).support ∈ ⊤ from trivial))

lemma gP_mem (n : ℕ) : gP E (Pseq E n).support ∈ PSpace.chart (none : Option (Idx E)) := by
  have h := mp_mem E n
  rw [gP, Scheme.Hom.comp_apply]
  exact (Scheme.Hom.mem_preimage _).mp h

lemma sP_eq (n : ℕ) (c : Idx E) :
    sP E (some c) (Pseq E n).support =
      sP E none (Pseq E n).support * rY E none (some c) (Pseq E n).support := by
  rw [sP, sP, ← (PSpace.hasCoords_pull_X (gP E)).mul_app_ratio none (some c) _ (gP_mem E n)]
  congr 1
  rw [rY, rr, rawMap_rawOf_eq (mp E) _ _ le_rfl (mp_mem E n)]
  simp only [Scheme.Hom.comp_app,
    ← Scheme.Hom.app_eq_appLE]
  rfl

lemma eval_sP (n : ℕ) (j : Option (Idx E)) :
    (Pseq E n).eval (sP E j) = (Pseq E n).eval (sP E none) * vY E n j := by
  cases j with
  | none => simp [vY]
  | some c =>
    change _ = _ * (tseq E n).1 (coord E c)
    rw [← eval_rY, ← map_mul]
    apply Scheme.pt.eval_congr
    rw [Pi.mul_apply]
    exact sP_eq E n c

lemma eval_sP_none_ne (n : ℕ) : (Pseq E n).eval (sP E none) ≠ 0 := by
  have hu : IsUnit (sP E none (Pseq E n).support) :=
    ((PSpace.hasCoords_pull_X (gP E)).mem_chart none _).mp (gP_mem E n)
  rw [Scheme.pt.eval_def]
  exact (hu.map (Pseq E n).evalOs).ne_zero


/-! ### Sizes of the coordinates -/

/-- **The size hypothesis**: at every point, `L ≥ 0` and every coordinate has height at most `A · L`. -/
def SizeHyp (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ t ∈ points E, 0 ≤ E.L t ∧ ∀ c, height (t (coord E c)) ≤ A * E.L t

variable {E} in
lemma height_vY_le {A : ℝ} (hA : SizeHyp E A) (n : ℕ) (j : Option (Idx E)) :
    height (vY E n j) ≤ A * Lseq E n := by
  have ht := hA.2 (tseq E n).1 (tseq E n).2.1
  cases j with
  | none =>
    simp only [vY, Option.elim_none, height_one]
    exact mul_nonneg hA.1 ht.1
  | some c => exact ht.2 c

variable {E} in
lemma projH_vY_le {A : ℝ} (hA : SizeHyp E A) (n : ℕ) :
    projectiveHeight (vY E n) ≤ Nat.card (Option (Idx E)) * (A * Lseq E n) := by
  let := Fintype.ofFinite (Idx E)
  refine (projectiveHeight_le_affineHeight _).trans ?_
  refine (affineHeight_le_sum_of_cover (x := vY E n) (s := Finset.univ)
    (y := fun j (_ : Unit) => vY E n j) (fun _ _ => Set.finite_range _)
    (fun j => ⟨j, Finset.mem_univ _, (), rfl⟩)).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => height_vY_le hA n j

/-! ### The size bound -/

/-- **Size.** The height of `Hb = mp^*O(1)` along the sequence is `O(L)`. -/
theorem size_bound (hs : HeightSpec) {A : ℝ} (hA : SizeHyp E A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (heights E hs).h (Hb E) n ≤ C * Lseq E n := by
  have hw : IsWeil ((gP E).lineMap (PSpace.O1 (Option (Idx E)))) (wh E hs (Hb E)) := by
    convert wh_spec E hs (Hb E) using 1
    exact (Hb_eq E).symm
  obtain ⟨B, hB⟩ := IsWeil.projective hs.toCenterSpec hw (mdl E).π
    (PSpace.generates_pull_X (gP E))
  set k : ℝ := (Nat.card (Option (Idx E)) : ℝ)
  have hA0 := hA.1
  refine ⟨A * k + 1, by positivity, ?_⟩
  filter_upwards [(Lseq_tendsto E).eventually_ge_atTop B] with n hn
  have h1 := (abs_le.mp (hB (Pseq E n))).2
  have he : (fun j => (Pseq E n).eval ((gP E).rawMap (PSpace.X j))) =
      fun j => (Pseq E n).eval (sP E none) * vY E n j := funext fun j => eval_sP E n j
  rw [he, projectiveHeight_mul (Set.finite_range _) (eval_sP_none_ne E n)] at h1
  have h2 := projH_vY_le hA n
  have hL0 := (hA.2 (tseq E n).1 (tseq E n).2.1).1
  rw [heights_h]
  nlinarith

/-! ### With the size input discharged -/

/-- **The remaining height inputs**, counting and proximity. -/
def HeightInputs34 (hs : HeightSpec) : Prop :=
  ∃ (M : ReductionModel (mdl E).π) (c : ℝ), 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M.count (bdD E ∪ bdE E) (Pseq E n) ≤ ε * Lseq E n) ∧
    (∀ᶠ n in atTop, c * Lseq E n ≤ (heights E hs).h (boundaryLine (bdE E)) n)

lemma heightInputs_of_34 (hs : HeightSpec) {A : ℝ} (hA : SizeHyp E A)
    (h : HeightInputs34 E hs) : HeightInputs E hs := by
  obtain ⟨M, c, hc, h3, h4⟩ := h
  obtain ⟨C, hC, h2⟩ := size_bound E hs hA
  exact ⟨M, c, C, hc, hC, h3, h2, h4⟩

end AmicableBoundedOmega.MarkedChart
