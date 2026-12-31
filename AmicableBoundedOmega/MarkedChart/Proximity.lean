import AmicableBoundedOmega.MarkedChart.Size
import AmicableBoundedOmega.LocalHeight

/-!
# The proximity input over a chart, at a place that may vary

With `σ_D, σ_E` the boundary sections and `s_∞`, `s_x` the pulled-back coordinate sections of
`Hb` (`x` the marked coordinate):

1. *Sections.* `s_x · u = (σ_D σ_E)^b` with `u` regular, and `σ_D · u' = s_∞` with `u'` regular.
2. *Local heights at a place `z_t` chosen for each point* (`ProxHyp.place`). Every bound used is a
   `PlaceBound`, finitely supported in the place and hence uniform, so `z_t` may vary with `t`.
3. *The marked coordinate.* `λ_{s_x,z} − λ_{s_∞,z} = −log |x|_z ≥ L/T` (`ProxHyp.marked`), and
   `λ_{s_∞,z} ≤ log max_c |x_c|_z + O(1) = o(L) + O(1)` (`ProxHyp.small`).
4. *Assembly.* `b λ_{E,z} ≥ L/T − o(L) − O(1)`, and the global height dominates one place.

For the opposite-parity chart `z` is the place 2 and `x = 2^(v₂(n)+1)`; a marked prime `q` that
varies with the pair takes `z` the place `q`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped nonZeroDivisors NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace AmicableBoundedOmega.MarkedChart

/-- **The proximity hypothesis.** A finite place `z_t` for each point at which the marked
coordinate is small (`−log |x|_z ≥ L/T`) while every coordinate has `log |x_c|_z = o(L)`. -/
structure ProxHyp (E : Chart) where
  place : (Ring E →+* ℚ) → FinPlace ℚ
  T : ℝ
  one_le_T : 1 ≤ T
  L_nonneg : ∀ t ∈ points E, 0 ≤ E.L t
  marked : ∀ t ∈ points E,
    E.L t / T ≤ -Real.log ((place t).abv (t (coord E (twoIdx E))))
  cR : ℝ
  cR_nonneg : 0 ≤ cR
  small : ∀ ε : ℝ, 0 < ε → {t ∈ points E | ∃ c, ε * E.L t + cR <
    Real.log ((place t).abv (t (coord E c)))}.Finite

lemma PlaceBound.abs_le (C : PlaceBound) : ∃ M : ℝ, ∀ b, |C b| ≤ M := by
  classical
  refine ⟨∑ b ∈ C.support, |C b|, fun b => ?_⟩
  by_cases hb : b ∈ C.support
  · exact Finset.single_le_sum (f := fun b => |C b|) (fun _ _ => abs_nonneg _) hb
  · rw [Finsupp.notMem_support_iff.mp hb, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

variable (E : Chart)

/-! ### Boundaries as Cartier divisors -/

lemma isClosed_bdE : IsClosed (bdE E) := by
  have h : bdE E = ⋃ l : {l // labE E l}, (((mdl E).V l.1).support : Set (Yv E)) := by
    ext y
    simp only [bdE, SNCSplit.part, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop,
      SetLike.mem_coe]
  rw [h]
  exact isClosed_iUnion_of_finite fun l => ((mdl E).V l.1).support.isClosed

lemma cartier_D : (boundaryIdeal (bdD E)).IsCartier := (boundaries E).1.isCartier
lemma cartier_E : (boundaryIdeal (bdE E)).IsCartier := (boundaries E).2.1.isCartier

/-- The boundary section of `D`. -/
noncomputable abbrev σD : (Yv E).Raw := boundarySection (bdD E)
/-- The boundary section of `E`. -/
noncomputable abbrev σE : (Yv E).Raw := boundarySection (bdE E)

lemma cuts_D : Cuts (boundaryIdeal (bdD E)) (boundaryLine (bdD E)) (σD E) :=
  cuts_boundary (cartier_D E)
lemma cuts_E : Cuts (boundaryIdeal (bdE E)) (boundaryLine (bdE E)) (σE E) :=
  cuts_boundary (cartier_E E)

/-! ### The coordinate sections of `Hb` -/

lemma reg_sP (j : Option (Idx E)) : (Hb E).Reg (sP E j) := by
  rw [Hb_eq]
  exact (PSpace.generates_pull_X (gP E)).reg j

lemma isUnit_sP_iff (j : Option (Idx E)) (y : Yv E) :
    IsUnit (sP E j y) ↔ mp E y ∈ PSpace.relChart S₀ j := by
  rw [sP, ← (PSpace.hasCoords_pull_X (gP E)).mem_chart j y, gP, Scheme.Hom.comp_apply]
  rfl

lemma sP_mul {y : Yv E} (hy : mp E y ∈ PSpace.relChart S₀ (none : Option (Idx E)))
    (j : Option (Idx E)) : sP E j y = sP E none y * rY E none j y := by
  have hg : gP E y ∈ PSpace.chart (none : Option (Idx E)) := by
    rw [gP, Scheme.Hom.comp_apply]; exact (Scheme.Hom.mem_preimage _).mp hy
  rw [sP, sP, ← (PSpace.hasCoords_pull_X (gP E)).mul_app_ratio none j _ hg]
  congr 1
  rw [rY, rr, rawMap_rawOf_eq (mp E) _ _ le_rfl hy]
  simp only [Scheme.Hom.comp_app, ← Scheme.Hom.app_eq_appLE]
  rfl

lemma sP_generic_ne (j : Option (Idx E)) : sP E j (genericPoint (Yv E)) ≠ 0 := by
  rw [sP_mul E (mp_generic E) j]
  have hu : IsUnit (sP E none (genericPoint (Yv E))) := (isUnit_sP_iff E none _).mpr (mp_generic E)
  have hr : rY E none j (genericPoint (Yv E)) ≠ 0 := by
    rw [show rY E none j (genericPoint (Yv E)) = (Yv E).atGen (rY E none j) from rfl,
      atGen_rY_none]
    exact xY_ne_zero E _
  intro h
  exact hr ((hu.mul_right_eq_zero).mp h)

lemma sP_ne (j : Option (Idx E)) (y : Yv E) : sP E j y ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := (Hb E).exists_frame y
  have hf := (hu.frame_iff (s := sP E j)).mp (reg_sP E j y)
  have h2 := Scheme.RegAt.toFn ((Yv E).regAt_𝒪.mp hf)
  rw [Pi.mul_apply, h0, mul_zero, map_zero, map_mul] at h2
  have hu' : IsUnit ((Yv E).atGen ((u⁻¹ : (Yv E).𝒪.Rawˣ) : (Yv E).𝒪.Raw)) :=
    (Units.isUnit _).map _
  have h3 : (Yv E).atGen (sP E j) = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hu'.ne_zero
    · exact h
  exact sP_generic_ne E j h3

lemma sP_nzd (j : Option (Idx E)) (y : Yv E) : sP E j y ∈ ((Yv E).Os y)⁰ := by
  have : IsDomain ((Yv E).Os y) :=
    Function.Injective.isDomain ((Yv E).toFn y) (Scheme.toFn_injective (Yv E) y)
  exact mem_nonZeroDivisors_of_ne_zero (sP_ne E j y)

instance : CompactSpace (Yv E) := QuasiCompact.compactSpace_of_compactSpace (mdl E).π

/-! ### Step 1: the two divisibilities -/

/-- `s_2 · u = (σ_D σ_E)^b` with `u` regular, unit exactly off `D ∪ E`. -/
theorem exists_two_quotient : ∃ b : ℕ, 1 ≤ b ∧ ∃ u : (Yv E).Raw,
    ((Hb E)⁻¹ * (boundaryLine (bdD E) * boundaryLine (bdE E)) ^ b).Reg u ∧
    sP E (twoP E) * u = (σD E * σE E) ^ b ∧
    ∀ y, IsUnit (u y) ↔ IsUnit ((σD E * σE E) y) := by
  have hs := (cuts_D E).reg.mul (cuts_E E).reg
  have hv : ∀ y, IsUnit ((σD E * σE E) y) → IsUnit (sP E (twoP E) y) := by
    intro y hy
    rw [Pi.mul_apply, IsUnit.mul_iff] at hy
    have hd : y ∉ bdD E := (isUnit_boundarySection (isClosed_bdD E) (cartier_D E)).mp hy.1
    have he : y ∉ bdE E := (isUnit_boundarySection (isClosed_bdE E) (cartier_E E)).mp hy.2
    rw [isUnit_sP_iff]
    by_contra hc
    rcases hyp_two_sub E hc with h | h
    · exact hd h
    · exact he h
  have := (eventually_exists_subtract hs (reg_sP E (twoP E)) (sP_nzd E (twoP E)) hv).and
    (eventually_ge_atTop 1)
  obtain ⟨b, ⟨u, hu, he, hiff⟩, hb⟩ := this.exists
  exact ⟨b, hb, u, hu, he, hiff⟩

/-- `σ_D · u' = s_∞` with `u'` regular. -/
theorem exists_inf_quotient : ∃ u : (Yv E).Raw,
    (Hb E / boundaryLine (bdD E)).Reg u ∧ σD E * u = sP E none := by
  obtain ⟨J, hJ⟩ := exists_ideal_line (reg_sP E none)
  have ht : Cuts J (Hb E) (sP E none) := ⟨reg_sP E none, hJ⟩
  have hle : J ≤ boundaryIdeal (bdD E) := by
    rw [le_boundaryIdeal_iff]
    intro y hy
    rw [SetLike.mem_coe, mem_support_iff_stalk_ne_top, hJ, Ne, Ideal.span_singleton_eq_top,
      isUnit_sP_iff]
    rw [bdD_eq] at hy
    exact hy
  obtain ⟨u, hu, he, -⟩ := (cuts_D E).exists_quotient ht (cartier_D E) hle
  exact ⟨u, hu, he⟩


/-! ### Assembly -/

lemma bdE_sub : bdE E ⊆ hyp E (twoP E) := by
  rintro y ⟨l, hl, hy⟩
  exact hl.1 hy

lemma mp_mem_two (n : ℕ) : mp E (Pseq E n).support ∈ PSpace.relChart S₀ (twoP E) := by
  have h : (Pseq E n).support = (mdl E).j (upt E (tseq E n).2 (IsLocalRing.closedPoint ℚ)) := rfl
  rw [h, mp_j]
  exact (emb_mem E _).2

lemma isUnit_σD (n : ℕ) : IsUnit (σD E (Pseq E n).support) := by
  rw [isUnit_boundarySection (isClosed_bdD E) (cartier_D E), bdD_eq]
  intro h; exact h (mp_mem E n)

lemma isUnit_σE (n : ℕ) : IsUnit (σE E (Pseq E n).support) := by
  rw [isUnit_boundarySection (isClosed_bdE E) (cartier_E E)]
  intro h; exact bdE_sub E h (mp_mem_two E n)

lemma vY_two (n : ℕ) : vY E n (twoP E) = (tseq E n).1 (coord E (twoIdx E)) := rfl

lemma eventually_points {P : (Ring E →+* ℚ) → Prop} (h : {t ∈ points E | ¬ P t}.Finite) :
    ∀ᶠ n in atTop, P (tseq E n).1 := by
  have hfin : {n | ¬ P (tseq E n).1}.Finite := by
    apply Set.Finite.of_finite_image _
      (fun a _ b _ h => (good_infinite E).natEmbedding _ |>.injective (Subtype.ext h))
    refine h.subset ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(tseq E n).2.1, hn⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  by_contra hc
  exact absurd (hN hc) (not_le.mpr hn)

/-! ### The estimates at one point -/

section Point

open LocalHeight

variable (z : FinPlace ℚ)

/-- (a) The marked coordinate at the place `z`. -/
lemma lam_two_eq (mH : HeightMetric (Hb E)) (n : ℕ) (h0 : vY E n (twoP E) ≠ 0) :
    lam mH (sP E (twoP E)) (Pseq E n) (.fin z) =
      lam mH (sP E none) (Pseq E n) (.fin z) - Real.log (z.abv (vY E n (twoP E))) := by
  have ha := eval_sP_none_ne E n
  have hpos : 0 < z.abv ((Pseq E n).eval (sP E none)) := z.abv.pos ha
  have h2pos : 0 < z.abv (vY E n (twoP E)) := z.abv.pos h0
  unfold lam
  rw [eval_sP E n (twoP E)]
  change _ - Real.log (z.abv _) = _ - Real.log (z.abv _) - _
  rw [map_mul, Real.log_mul hpos.ne' h2pos.ne']
  ring

/-- (e) The local height of `s_∞` at `z` is at most the log of a bound for the coordinates. -/
lemma lam_inf_le (mH : HeightMetric (Hb E)) {n : ℕ} {DH R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ c, z.abv ((tseq E n).1 (coord E c)) ≤ R)
    (hDH : mH.price (Pseq E n) (.fin z) -
      Real.log ((Place.fin z).abvMax (fun j => (Pseq E n).eval (sP E j))) ≤ DH) :
    lam mH (sP E none) (Pseq E n) (.fin z) ≤ DH + Real.log R := by
  have ha := eval_sP_none_ne E n
  have hpos : 0 < (Place.fin z).abv ((Pseq E n).eval (sP E none)) := (Place.fin z).abv.pos ha
  have hR0 : 0 < R := by linarith
  have hmax_le : (Place.fin z).abvMax (fun j => (Pseq E n).eval (sP E j)) ≤
      (Place.fin z).abv ((Pseq E n).eval (sP E none)) * R := by
    refine Place.abvMax_le (Place.fin z) (mul_nonneg hpos.le hR0.le) fun j => ?_
    rw [eval_sP, map_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    rw [Place.abv_fin]
    cases j with
    | none => simpa [vY] using hR
    | some c => exact hc c
  have hmax_pos : 0 < (Place.fin z).abvMax (fun j => (Pseq E n).eval (sP E j)) :=
    lt_of_lt_of_le hpos ((Place.fin z).le_abvMax
      (x := fun j => (Pseq E n).eval (sP E j)) (Set.finite_range _) none)
  have hlog := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul hpos.ne' hR0.ne'] at hlog
  unfold lam
  linarith

end Point

/-- The real-number bookkeeping of the proximity estimate at one point. -/
lemma combine {ℓH2 ℓH ℓU ℓU' ℓD ℓE a L lR C12 C3 CU CU' DH cR ε T b' : ℝ}
    (ea : ℓH2 = ℓH + a) (eb : ℓH2 + ℓU ≤ (b' + 1) * (ℓD + ℓE) + C12)
    (ec : ℓD + ℓU' ≤ ℓH + C3) (dU : -CU ≤ ℓU) (dU' : -CU' ≤ ℓU') (ee : ℓH ≤ DH + lR)
    (hR : lR ≤ ε * L + cR) (g3 : L / T ≤ a) (hb' : 0 ≤ b') (hbe : b' * ε ≤ 1 / (2 * T))
    (hT : 1 ≤ T) (hL0 : 0 ≤ L) :
    L / (2 * T) - (C12 + CU + (b' + 1) * (C3 + CU') + b' * (DH + cR)) ≤ (b' + 1) * ℓE := by
  have h1 := mul_le_mul_of_nonneg_left (show ℓD ≤ ℓH + C3 + CU' by linarith)
    (show (0 : ℝ) ≤ b' + 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left (show ℓH ≤ DH + ε * L + cR by linarith) hb'
  have h3 : b' * ε * L ≤ 1 / (2 * T) * L := mul_le_mul_of_nonneg_right hbe hL0
  have h4 : L / T = 2 * (L / (2 * T)) := by field_simp
  have h5 : 1 / (2 * T) * L = L / (2 * T) := by ring
  nlinarith

/-- The final bookkeeping: a linear lower bound for the global height. -/
lemma combine_height {ℓE L K1 T b' w CE2 SCE CA Hm H : ℝ}
    (h2 : L / (2 * T) - K1 ≤ (b' + 1) * ℓE) (hw : 0 < w) (hT : 1 ≤ T) (hb' : 0 ≤ b')
    (hh : w * (ℓE + CE2) ≤ Hm + SCE) (hA : -CA ≤ H - Hm)
    (hL : 4 * T * (b' + 1) * (w * K1 / (b' + 1) - w * CE2 + SCE + CA) / w ≤ L) :
    w / (4 * T * (b' + 1)) * L ≤ H := by
  have hb1 : 0 < b' + 1 := by linarith
  have hTb : 0 < 4 * T * (b' + 1) := by positivity
  have hE : (L / (2 * T) - K1) / (b' + 1) ≤ ℓE := by rw [div_le_iff₀ hb1]; linarith
  have hL' : 4 * T * (b' + 1) * (w * K1 / (b' + 1) - w * CE2 + SCE + CA) ≤ w * L := by
    rw [div_le_iff₀ hw] at hL; linarith
  have hwE := mul_le_mul_of_nonneg_left hE hw.le
  have e1 : w * ((L / (2 * T) - K1) / (b' + 1)) =
      2 * (w / (4 * T * (b' + 1)) * L) - w * K1 / (b' + 1) := by
    field_simp; ring
  have e2 : w / (4 * T * (b' + 1)) * L = w * L / (4 * T * (b' + 1)) := by ring
  have hc : w * K1 / (b' + 1) - w * CE2 + SCE + CA ≤ w / (4 * T * (b' + 1)) * L := by
    rw [e2, le_div_iff₀ hTb]; linarith
  linarith

open LocalHeight in
/-- **Proximity.** Linear proximity `h_E(P_n) ≥ c L` eventually, at places that may vary. -/
theorem proximity (hs : HeightSpec) (H : ProxHyp E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * Lseq E n ≤ (heights E hs).h (boundaryLine (bdE E)) n := by
  classical
  let S := hs.toCenterSpec
  let π := (mdl E).π
  set BD := boundaryLine (bdD E)
  set BE := boundaryLine (bdE E)
  obtain ⟨b, hb1, u, hu, hue, -⟩ := exists_two_quotient E
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨u', hu', hue'⟩ := exists_inf_quotient E
  obtain ⟨mA, CA, hA⟩ := wh_spec E hs BE
  obtain ⟨mD, -, -⟩ := wh_spec E hs BD
  obtain ⟨mH, -, -⟩ := wh_spec E hs (Hb E)
  obtain ⟨mU, -, -⟩ := wh_spec E hs ((Hb E)⁻¹ * (BD * BE) ^ (b' + 1))
  obtain ⟨mU', -, -⟩ := wh_spec E hs (Hb E / BD)
  let M1 : HeightMetric ((BD * BE) ^ (b' + 1)) :=
    cast (mul_inv_cancel_left (Hb E) _) (mH.mul mU)
  let M2 : HeightMetric ((BD * BE) ^ (b' + 1)) := mpow (mD.mul mA) b'
  let M3 : HeightMetric (Hb E) := cast (mul_div_cancel BD (Hb E)) (mD.mul mU')
  obtain ⟨C12, hC12⟩ := price_near S π M1 M2
  obtain ⟨C3, hC3⟩ := price_near S π M3 mH
  obtain ⟨CU, hCU⟩ := lam_lower S π mU hu
  obtain ⟨CU', hCU'⟩ := lam_lower S π mU' hu'
  obtain ⟨CE, hCE⟩ := lam_lower S π mA (cuts_E E).reg
  have hgen : (Hb E).Generates (sP E) := by
    rw [Hb_eq]; exact PSpace.generates_pull_X (gP E)
  obtain ⟨DH, hDH⟩ := lam_upper S π mH hgen
  obtain ⟨N12, hN12⟩ := PlaceBound.abs_le C12
  obtain ⟨N3, hN3⟩ := PlaceBound.abs_le C3
  obtain ⟨NU, hNU⟩ := PlaceBound.abs_le CU
  obtain ⟨NU', hNU'⟩ := PlaceBound.abs_le CU'
  obtain ⟨NE, hNE⟩ := PlaceBound.abs_le CE
  obtain ⟨NDH, hNDH⟩ := PlaceBound.abs_le DH
  set T := H.T
  have hT : 1 ≤ T := H.one_le_T
  have hb' : (0 : ℝ) ≤ b' := by positivity
  set ε : ℝ := 1 / (2 * T * (b' + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hbe : (b' : ℝ) * ε ≤ 1 / (2 * T) := by
    rw [hεdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set cR := H.cR
  set K1m : ℝ := N12 + NU + (b' + 1) * (N3 + NU') + b' * (NDH + cR)
  set SCE : ℝ := ∑ᶠ x, CE x
  refine ⟨1 / (4 * T * (b' + 1)), by positivity, ?_⟩
  have hsmall : ∀ᶠ n in atTop, ∀ c, Real.log ((H.place (tseq E n).1).abv
      ((tseq E n).1 (coord E c))) ≤ ε * Lseq E n + cR :=
    (eventually_points E (P := fun t => ∀ c, Real.log ((H.place t).abv (t (coord E c))) ≤
      ε * E.L t + cR) ((H.small ε hε).subset fun t ⟨ht, hn⟩ => ⟨ht, by
        push Not at hn; exact hn⟩))
  filter_upwards [hsmall, (Lseq_tendsto E).eventually_ge_atTop
    (4 * T * K1m + 4 * T * (b' + 1) * (NE + SCE + CA)), (Lseq_tendsto E).eventually_gt_atTop 0]
    with n hRn hLn hLpos
  set t := (tseq E n).1
  have htp : t ∈ points E := (tseq E n).2.1
  set z := H.place t
  set v₂ : Place ℚ := .fin z
  set β := v₂.base
  have hw1 : v₂.weight = 1 := Place.rat_weight v₂
  set P := Pseq E n
  have hL0 : 0 ≤ Lseq E n := H.L_nonneg t htp
  have hmk := H.marked t htp
  have hx0 : vY E n (twoP E) ≠ 0 := by
    intro h0
    rw [show t (coord E (twoIdx E)) = vY E n (twoP E) from rfl, h0, map_zero,
      Real.log_zero, neg_zero] at hmk
    have : Lseq E n / T ≤ 0 := hmk
    rw [div_le_iff₀ (by linarith), zero_mul] at this
    linarith
  have ha : P.eval (sP E none) ≠ 0 := eval_sP_none_ne E n
  have hD0 : P.eval (σD E) ≠ 0 := eval_ne_zero_of_isUnit P (isUnit_σD E n)
  have hE0 : P.eval (σE E) ≠ 0 := eval_ne_zero_of_isUnit P (isUnit_σE E n)
  have hDE0 : P.eval (σD E * σE E) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hD0 hE0
  have h20 : P.eval (sP E (twoP E)) ≠ 0 := by
    rw [eval_sP]; exact mul_ne_zero ha hx0
  have hu0 : P.eval u ≠ 0 := by
    intro h
    have := congrArg P.eval hue
    rw [map_mul, h, mul_zero, map_pow] at this
    exact pow_ne_zero _ hDE0 this.symm
  have hu'0 : P.eval u' ≠ 0 := by
    intro h
    have := congrArg P.eval hue'
    rw [map_mul, h, mul_zero] at this
    exact ha this.symm
  have e_b : lam mH (sP E (twoP E)) P v₂ + lam mU u P v₂ ≤
      (b' + 1) * (lam mD (σD E) P v₂ + lam mA (σE E) P v₂) + C12 β := by
    have h1 : lam M1 (sP E (twoP E) * u) P v₂ =
        lam mH (sP E (twoP E)) P v₂ + lam mU u P v₂ := by
      rw [lam_cast, lam_mul _ _ _ _ P v₂ h20 hu0]
    have h2 : lam M2 ((σD E * σE E) ^ (b' + 1)) P v₂ =
        (b' + 1) * (lam mD (σD E) P v₂ + lam mA (σE E) P v₂) := by
      rw [lam_mpow _ _ P v₂ hDE0, lam_mul _ _ _ _ P v₂ hD0 hE0]
    have h3 := (abs_le.mp (hC12 P v₂)).2
    rw [← h1, ← h2, hue]
    unfold lam
    linarith
  have e_c : lam mD (σD E) P v₂ + lam mU' u' P v₂ ≤ lam mH (sP E none) P v₂ + C3 β := by
    have h1 : lam M3 (σD E * u') P v₂ = lam mD (σD E) P v₂ + lam mU' u' P v₂ := by
      rw [lam_cast, lam_mul _ _ _ _ P v₂ hD0 hu'0]
    have h4 := (abs_le.mp (hC3 P v₂)).2
    rw [← h1, hue']
    unfold lam
    linarith
  -- the coordinates at `z`
  have hexp0 : 0 ≤ ε * Lseq E n + cR := by
    have := H.cR_nonneg; positivity
  set R := Real.exp (ε * Lseq E n + cR)
  have hR1 : 1 ≤ R := Real.one_le_exp hexp0
  have hRle : Real.log R ≤ ε * Lseq E n + cR := (Real.log_exp _).le
  have hc : ∀ c, z.abv (t (coord E c)) ≤ R := by
    intro c
    rcases eq_or_lt_of_le (z.abv.nonneg (t (coord E c))) with h | h
    · rw [← h]; linarith
    · rw [← Real.exp_log h]
      exact Real.exp_le_exp.mpr (hRn c)
  have ea : lam mH (sP E (twoP E)) P v₂ = lam mH (sP E none) P v₂ +
      -Real.log (z.abv (vY E n (twoP E))) := by
    rw [lam_two_eq E z mH n hx0]; ring
  have h2 := combine ea e_b e_c (hCU P v₂ hu0) (hCU' P v₂ hu'0)
    (lam_inf_le E z mH hR1 hc (hDH P v₂)) hRle hmk hb' hbe hT hL0
  have hh := lam_le_height mA (σE E) CE P hE0 (fun v => hCE P v hE0) v₂
  have hwh := (abs_le.mp (hA P)).1
  rw [heights_h]
  have hK1 : C12 β + CU β + (b' + 1) * (C3 β + CU' β) + b' * (DH β + cR) ≤ K1m := by
    have h12 := le_trans (le_abs_self _) (hN12 β)
    have hu1 := le_trans (le_abs_self _) (hNU β)
    have h31 := le_trans (le_abs_self _) (hN3 β)
    have hu'1 := le_trans (le_abs_self _) (hNU' β)
    have hd1 := le_trans (le_abs_self _) (hNDH β)
    have m1 := mul_le_mul_of_nonneg_left (add_le_add h31 hu'1) (show (0 : ℝ) ≤ b' + 1 by linarith)
    have m2 := mul_le_mul_of_nonneg_left (add_le_add_right hd1 cR) hb'
    linarith
  have hCEb : -CE β ≤ NE := le_trans (neg_le_abs _) (hNE β)
  have hT0 : (0 : ℝ) ≤ 4 * T := by linarith
  have hTb : (0 : ℝ) ≤ 4 * T * (b' + 1) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hK1 hT0
  have k2 := mul_le_mul_of_nonneg_left hCEb hTb
  have hthr : 4 * T * (b' + 1) * (v₂.weight * (C12 β + CU β + (b' + 1) * (C3 β + CU' β) +
      b' * (DH β + cR)) / (b' + 1) - v₂.weight * CE β + SCE + CA) / v₂.weight ≤ Lseq E n := by
    rw [hw1, one_mul, one_mul, div_one]
    have : 4 * T * (b' + 1) * ((C12 β + CU β + (b' + 1) * (C3 β + CU' β) + b' * (DH β + cR)) /
        (b' + 1) - CE β + SCE + CA) = 4 * T * (C12 β + CU β + (b' + 1) * (C3 β + CU' β) +
        b' * (DH β + cR)) + 4 * T * (b' + 1) * (-CE β) + 4 * T * (b' + 1) * (SCE + CA) := by
      field_simp; ring
    rw [this]
    nlinarith
  have hfin := combine_height h2 v₂.weight_pos hT hb' hh hwh hthr
  rw [hw1] at hfin
  exact hfin

/-! ### With the proximity input discharged -/

/-- **The one remaining height input, the counting term.** -/
def CountingInput (_hs : HeightSpec) : Prop :=
  ∃ M : ReductionModel (mdl E).π,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M.count (bdD E ∪ bdE E) (Pseq E n) ≤ ε * Lseq E n

lemma heightInputs34_of_counting (hs : HeightSpec) (H : ProxHyp E) (h : CountingInput E hs) :
    HeightInputs34 E hs := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨c, hc, hp⟩ := proximity E hs H
  exact ⟨M, c, hc, hM, hp⟩

end AmicableBoundedOmega.MarkedChart
