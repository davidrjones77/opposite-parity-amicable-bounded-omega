import AmicableBoundedOmega.Bigness
import AmicableBoundedOmega.HeightContradiction
import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound

/-!
# Rational points of the model and the height machine

The generic
subfamily gives rational points of the model; they eventually avoid every proper closed
subset. Heights are stated against OpenAI's `HeightSpec`, and Theorem A against
`ClosedPointTruncatedBound`; both are OpenAI's own `Prop`s, proved in openai/math and taken
here as hypotheses (discharged in the showcase repository).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

/-! ### Rational points of the closure -/

/-- The rational point of `W` for an evaluation. -/
noncomputable def wpt (t : Ring E →+* ℚ) : Sp ℚ ⟶ W E := Spec.map (CommRingCat.ofHom t)

lemma wpt_mem_basicOpen (t : Ring E →+* ℚ) (p : Sp ℚ) (s : Γ(W E, ⊤)) :
    wpt E t p ∈ (W E).basicOpen s ↔ t ((Scheme.ΓSpecIso (.of (Ring E))).hom s) ≠ 0 := by
  have hs : s = (Scheme.ΓSpecIso (.of (Ring E))).inv ((Scheme.ΓSpecIso (.of (Ring E))).hom s) := by
    simp
  conv_lhs => rw [hs]
  rw [basicOpen_eq_of_affine]
  let q : PrimeSpectrum ℚ := p
  change (PrimeSpectrum.comap t q) ∈ PrimeSpectrum.basicOpen _ ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change _ ∉ Ideal.comap t q.asIdeal ↔ _
  rw [Ideal.mem_comap]
  have : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
  rw [this, Ideal.mem_bot]

/-- The good evaluations: points of the generic subfamily in `D(gb) ⊆ U`. -/
def good : Set (Ring E →+* ℚ) :=
  {t | t ∈ points E ∧ t ((Scheme.ΓSpecIso (.of (Ring E))).hom (gb E)) ≠ 0}

lemma wpt_mem_U {t : Ring E →+* ℚ} (ht : t ∈ good E) (p : Sp ℚ) : wpt E t p ∈ U E :=
  gb_le E ((wpt_mem_basicOpen E t p _).mpr ht.2)

/-- The rational point of `U`. -/
noncomputable def upt {t : Ring E →+* ℚ} (ht : t ∈ good E) : Sp ℚ ⟶ (U E).toScheme :=
  IsOpenImmersion.lift (U E).ι (wpt E t) (by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨_, wpt_mem_U E ht p⟩, rfl⟩)

lemma upt_fac {t : Ring E →+* ℚ} (ht : t ∈ good E) : upt E ht ≫ (U E).ι = wpt E t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The rational point of the model. -/
noncomputable def ypt {t : Ring E →+* ℚ} (ht : t ∈ good E) : (Yv E).pt ℚ :=
  ⟨upt E ht ≫ (mdl E).j⟩

/-! ### Genericity -/

lemma comp_mk_injective : Function.Injective
    (fun t : Ring E →+* ℚ => t.comp (Ideal.Quotient.mk (ideal E))) := by
  intro a b h
  exact RingHom.ext fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun g : MvPolynomial (Idx E) ℚ →+* ℚ => g P) h

lemma points_comp {t : Ring E →+* ℚ} (ht : t ∈ points E) :
    t.comp (Ideal.Quotient.mk (ideal E)) ∈ gen E := by
  obtain ⟨ρ, hρ, rfl⟩ := ht
  have : (Ideal.Quotient.lift (ideal E) ρ
      (fun _ ha => (GenericSubfamily.mem_vanishing.mp ha) ρ hρ)).comp (Ideal.Quotient.mk (ideal E)) = ρ :=
    RingHom.ext fun _ => rfl
  rw [this]; exact hρ

/-- A function nonzero on the closure vanishes at finitely many points. -/
lemma points_zeros_finite {f : Ring E} (hf : f ≠ 0) : {t ∈ points E | t f = 0}.Finite := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective f
  apply Set.Finite.of_finite_image _ (comp_mk_injective E).injOn
  refine (finite_zeros E P hf).subset ?_
  rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
  exact ⟨points_comp E ht, h0⟩

lemma points_infinite : (points E).Infinite := by
  intro hfin
  apply gen_inf E
  refine (hfin.image fun t => t.comp (Ideal.Quotient.mk (ideal E))).subset ?_
  intro ρ hρ
  exact ⟨_, ⟨ρ, hρ, rfl⟩, RingHom.ext fun _ => rfl⟩

lemma gR_ne : (Scheme.ΓSpecIso (.of (Ring E))).hom (gb E) ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := gb_ne E
  have : gb E = 0 := by
    have := congrArg (Scheme.ΓSpecIso (.of (Ring E))).inv h
    simpa using this
  rw [this, Scheme.basicOpen_zero] at hw
  exact hw

lemma good_infinite : (good E).Infinite := by
  have h := (points_infinite E).sdiff (points_zeros_finite E (gR_ne E))
  refine h.mono ?_
  rintro t ⟨ht, hz⟩
  exact ⟨ht, fun h0 => hz ⟨ht, h0⟩⟩

/-- The closed point of `Sp ℚ`. -/
noncomputable abbrev pt0 : Sp ℚ := IsLocalRing.closedPoint ℚ

lemma U_wpt {t : Ring E →+* ℚ} (ht : t ∈ good E) :
    (U E).ι (upt E ht pt0) = wpt E t pt0 := by
  rw [← Scheme.Hom.comp_apply, upt_fac]

/-- **Eventual avoidance.** The points of the model eventually avoid every proper
closed subset. -/
theorem avoid {Z : Set (Yv E)} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    {t | ∃ ht : t ∈ good E, (ypt E ht).support ∈ Z}.Finite := by
  let A : Set (U E).toScheme := (mdl E).j ⁻¹' Z
  let T : Set (W E) := closure ((U E).ι '' A)
  have hA : IsClosed A := hZ.preimage (mdl E).j.continuous
  have hT : T ≠ Set.univ := by
    intro hT
    have h1 : (U E).ι ⁻¹' T = A := by
      rw [(U E).ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        (U E).ι.continuous, Set.preimage_image_eq _ (U E).ι.isOpenEmbedding.injective,
        hA.closure_eq]
    rw [hT, Set.preimage_univ] at h1
    apply hne
    have h2 : Set.range (mdl E).j ⊆ Z := by
      rintro _ ⟨u, rfl⟩
      have : u ∈ A := h1 ▸ Set.mem_univ u
      exact this
    have := hZ.closure_subset_iff.mpr h2
    rw [(mdl E).dense.closure_range] at this
    exact Set.eq_univ_of_univ_subset this
  -- a nonzero function vanishing on `T`
  let T' : Set (PrimeSpectrum (Ring E)) := T
  obtain ⟨f, hfT, hf0⟩ : ∃ f ∈ PrimeSpectrum.vanishingIdeal T', f ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hT
    have hI : PrimeSpectrum.vanishingIdeal T' = ⊥ := (Submodule.eq_bot_iff _).mpr hc
    have := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure T'
    rw [hI, PrimeSpectrum.zeroLocus_bot] at this
    have hc' : closure T' = T' := isClosed_closure.closure_eq
    change Set.univ = closure T' at this
    rw [hc'] at this
    exact this.symm
  refine (points_zeros_finite E hf0).subset ?_
  rintro t ⟨ht, hZt⟩
  refine ⟨ht.1, ?_⟩
  have hmem : wpt E t pt0 ∈ T := by
    rw [← U_wpt E ht]
    exact subset_closure ⟨_, hZt, rfl⟩
  have := (PrimeSpectrum.mem_vanishingIdeal _ _).mp hfT _ hmem
  change f ∈ Ideal.comap t (pt0 : PrimeSpectrum ℚ).asIdeal at this
  rw [Ideal.mem_comap, Ideal.eq_bot_of_prime (pt0 : PrimeSpectrum ℚ).asIdeal, Ideal.mem_bot]
    at this
  exact this

/-! ### The sequence -/

/-- An enumeration of the good evaluations. -/
noncomputable def tseq (n : ℕ) : good E := (good_infinite E).natEmbedding _ n

/-- The rational points of the model along the sequence. -/
noncomputable def Pseq (n : ℕ) : (Yv E).pt ℚ := ypt E (tseq E n).2

lemma eventually_avoid {Z : Set (Yv E)} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∀ᶠ n in atTop, (Pseq E n).support ∉ Z := by
  have hfin : {n | (Pseq E n).support ∈ Z}.Finite := by
    apply Set.Finite.of_finite_image _
      (fun a _ b _ h => (good_infinite E).natEmbedding _ |>.injective (Subtype.ext h))
    refine (avoid E hZ hne).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(tseq E n).2, hn⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn hmem
  exact absurd (hN hmem) (not_le.mpr hn)

/-! ### Heights from OpenAI's `HeightSpec` -/

section Heights

variable (hs : HeightSpec)

instance : IsProper (mdl E).π := IsProjective.isProper _

/-- A chosen Weil height for each line bundle on the model. -/
noncomputable def wh (A : (Yv E).Line) : Yv E → ℝ :=
  (hs.exists_height (mdl E).π A).choose

lemma wh_spec (A : (Yv E).Line) : IsWeil A (wh E hs A) :=
  (hs.exists_height (mdl E).π A).choose_spec

include hs in
/-- Two Weil heights of one bundle differ boundedly on rational points. -/
lemma weil_bounded {A : (Yv E).Line} {g₁ g₂ : Yv E → ℝ} (h₁ : IsWeil A g₁) (h₂ : IsWeil A g₂) :
    ∃ b : ℝ, ∀ y : (Yv E).pt ℚ, |g₁ y.support - g₂ y.support| ≤ b := by
  have d₁ := hs.div h₁ h₂
  have d₂ := hs.div h₂ h₁
  rw [div_self'] at d₁ d₂
  obtain ⟨c₁, hc₁⟩ := hs.lower (mdl E).π d₁ (LineBundle.reg_one _)
  obtain ⟨c₂, hc₂⟩ := hs.lower (mdl E).π d₂ (LineBundle.reg_one _)
  refine ⟨max (-c₁) (-c₂), fun y => ?_⟩
  have e₁ := hc₁ y (by simp)
  have e₂ := hc₂ y (by simp)
  have e₁' : c₁ ≤ g₁ y.support - g₂ y.support := e₁
  have e₂' : c₂ ≤ g₂ y.support - g₁ y.support := e₂
  rw [abs_le]
  constructor <;> linarith [le_max_left (-c₁) (-c₂), le_max_right (-c₁) (-c₂)]

/-- **Heights.** The height machine along the sequence. -/
noncomputable def heights : ArcSection.Heights (Yv E) where
  h A n := wh E hs A (Pseq E n).support
  tensor A B C e := by
    obtain ⟨b, hb⟩ := weil_bounded E hs (wh_spec E hs C)
      (hs.iso (hs.mul (wh_spec E hs A) (wh_spec E hs B)) e)
    exact ⟨b, Filter.Eventually.of_forall fun n => hb (Pseq E n)⟩
  lower A hA := by
    obtain ⟨s, hsr, x, hx⟩ := hA
    obtain ⟨c, hc⟩ := hs.lower (mdl E).π (wh_spec E hs A) hsr
    have hZ : IsClosed ((Yv E).unitOpen s : Set (Yv E))ᶜ := ((Yv E).unitOpen s).isOpen.isClosed_compl
    have hne : ((Yv E).unitOpen s : Set (Yv E))ᶜ ≠ Set.univ := by
      intro h
      have : x ∈ ((Yv E).unitOpen s : Set (Yv E))ᶜ := h ▸ Set.mem_univ x
      exact this ((hsr.mem_unitOpen).mpr hx)
    refine ⟨c, ?_⟩
    filter_upwards [eventually_avoid E hZ hne] with n hn
    exact hc (Pseq E n) ((hsr.mem_unitOpen).mp (not_not.mp hn))

lemma heights_h (A : (Yv E).Line) (n : ℕ) :
    (heights E hs).h A n = wh E hs A (Pseq E n).support := rfl

end Heights

/-! ### Theorem A along the sequence -/

lemma logDiscr_rat : logDiscr ℚ = 0 := by
  rw [logDiscr, NumberField.discr_rat]; simp

lemma bdDE_eq : bdD E ∪ bdE E = SNCSplit.part (mdl E).V (fun l => labD E l ∨ labE E l) := by
  ext y
  simp only [bdD, bdE, SNCSplit.part, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, h, hy⟩ | ⟨l, h, hy⟩)
    · exact ⟨l, Or.inl h, hy⟩
    · exact ⟨l, Or.inr h, hy⟩
  · rintro ⟨l, h | h, hy⟩
    · exact Or.inl ⟨l, h, hy⟩
    · exact Or.inr ⟨l, h, hy⟩

lemma snc_DE : SNC (mdl E).π (bdD E ∪ bdE E) := by
  rw [bdDE_eq]; exact SNCSplit.snc_part (mdl E).snc _

lemma pseq_section (n : ℕ) : (Pseq E n).hom ≫ (mdl E).π = 𝟙 _ := by
  rw [← Sp.map_pre ((Pseq E n).hom ≫ (mdl E).π), show Sp.pre ((Pseq E n).hom ≫ (mdl E).π) =
    RingHom.id ℚ from Subsingleton.elim _ _, Sp.map_id]

instance (n : ℕ) : Mono (Pseq E n).hom :=
  have : IsSplitMono (Pseq E n).hom := IsSplitMono.mk' ⟨(mdl E).π, pseq_section E n⟩
  inferInstance

/-- **Truncated Vojta along the sequence.** OpenAI's Theorem A (closed-point form, `ClosedPointTruncatedBound`) along the
sequence, for the larger boundary `D ∪ E`, with no discriminant term over `ℚ`. -/
theorem vojta_seq (hs : HeightSpec) (hv : ClosedPointTruncatedBound)
    (M : ReductionModel (mdl E).π) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, ∀ᶠ n in atTop,
      (heights E hs).h (logCanonical (mdl E).π (bdD E ∪ bdE E)) n ≤
        M.count (bdD E ∪ bdE E) (Pseq E n) + ε * (heights E hs).h (Hb E) n + b := by
  obtain ⟨Z, hZ, hZne, -, C, hC⟩ := hv (mdl E).π (bdD E ∪ bdE E) (snc_DE E).nc M (Hb E)
    (Hb_big E) _ _ (wh_spec E hs _) (wh_spec E hs _) 1 le_rfl ε hε
  refine ⟨C, ?_⟩
  filter_upwards [eventually_avoid E hZ hZne] with n hn
  have := hC (Pseq E n) hn (by simp)
  rw [logDiscr_rat, zero_add] at this
  exact this

/-! ### The pairs along the sequence -/

lemma exists_pair (n : ℕ) :
    ∃ mn ∈ E.S, ((tseq E n).1).comp (Ideal.Quotient.mk (ideal E)) = ev E mn := by
  obtain ⟨mn, hmn, h⟩ := gen_sub E (points_comp E (tseq E n).2.1)
  exact ⟨mn, hmn, h.symm⟩

/-- The amicable pair at step `n`. -/
noncomputable def pairOf (n : ℕ) : ℕ × ℕ := (exists_pair E n).choose

lemma pairOf_mem (n : ℕ) : pairOf E n ∈ E.S := (exists_pair E n).choose_spec.1

lemma pairOf_injective : Function.Injective (pairOf E) := by
  intro a b h
  have ha := (exists_pair E a).choose_spec.2
  have hb := (exists_pair E b).choose_spec.2
  rw [show (exists_pair E a).choose = pairOf E a from rfl, h] at ha
  have ht := comp_mk_injective E (ha.trans hb.symm)
  exact (good_infinite E).natEmbedding _ |>.injective (Subtype.ext ht)

/-- The size `L = log(m + n)` along the sequence. -/
noncomputable def Lseq (n : ℕ) : ℝ := Real.log ((pairOf E n).1 + (pairOf E n).2 : ℕ)

lemma sum_tendsto : Tendsto (fun n => (pairOf E n).1 + (pairOf E n).2) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hfin : {n | (pairOf E n).1 + (pairOf E n).2 < B}.Finite := by
    apply Set.Finite.of_finite_image _ (pairOf_injective E).injOn
    refine ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    simp only [Set.mem_prod, Set.mem_Iio]
    simp only [Set.mem_ofPred_eq] at hn
    omega
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  by_contra hc
  exact absurd (hN (show n ∈ _ from not_le.mp hc)) (not_le.mpr hn)

lemma Lseq_tendsto : Tendsto (Lseq E) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (sum_tendsto E))

/-! ### The conditional theorem -/

/-- **The remaining height inputs** (size, proximity and counting) for the family `E`: a counting model with
counting term `o(L)` on `D ∪ E`, the size bound `h_H ≤ C L`, and the linear proximity
`h_E ≥ c L`. These are the only inputs not yet proved. -/
def HeightInputs (hs : HeightSpec) : Prop :=
  ∃ (M : ReductionModel (mdl E).π) (c C : ℝ), 0 < c ∧ 0 < C ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M.count (bdD E ∪ bdE E) (Pseq E n) ≤ ε * Lseq E n) ∧
    (∀ᶠ n in atTop, (heights E hs).h (Hb E) n ≤ C * Lseq E n) ∧
    (∀ᶠ n in atTop, c * Lseq E n ≤ (heights E hs).h (boundaryLine (bdE E)) n)

/-- **Finiteness, conditional on the height inputs.** Given OpenAI's height laws and Theorem A (both
proved in openai/math, taken here as their own `Prop`s), and the size, proximity and counting inputs for every
extracted family, there are finitely many opposite-parity amicable pairs with `ω(mn) ≤ K`. -/
theorem finite_of_heightInputs (hs : HeightSpec) (hv : ClosedPointTruncatedBound)
    (hin : ∀ E : Extracted K, HeightInputs E hs) : (Pairs K).Finite := by
  by_contra hinf
  obtain ⟨E⟩ := exists_extracted hinf
  obtain ⟨M, c, C, hc, hC, hN, hsize, hprox⟩ := hin E
  have hb := boundaries E
  exact ArcSection.no_dense_pairs_of_heights (heights E hs) hb.1 hb.2.1 hb.2.2 (Hb E) (Hb_big E)
    (xY E) (oneI E) (xY_one E) (infinityChart E) (Lseq E)
    (fun n => M.count (bdD E ∪ bdE E) (Pseq E n)) (Lseq_tendsto E) hN hc hC hsize hprox
    (fun ε hε => vojta_seq E hs hv M ε hε) (adjoin_eq_top_Y E) (densePairsY E)

end AmicableBoundedOmega.OppositeParity
