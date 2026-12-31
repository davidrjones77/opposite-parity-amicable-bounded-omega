import AmicableBoundedOmega.HeightMachine
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# The size bound

Along the sequence of
rational points, the height of `Hb = mp^*O(1)` is at most `C · log(m + n)`.

The Weil height of `Hb` agrees with the projective height of the values of the generating
sections `X_j` pulled back from `ℙ` (OpenAI's `IsWeil.projective`). At the points of the
sequence these values are a nonzero multiple of the coordinate vector `(1, x_c)`, and each
`x_c` is `N` or `1/N` for a natural number `N ≤ (m + n)^3`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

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
  Option.elim j 1 fun c => val E (pairOf E n) c.1

lemma tseq_coord (n : ℕ) (c : Idx E) : (tseq E n).1 (coord E c) = val E (pairOf E n) c.1 := by
  have h := (exists_pair E n).choose_spec.2
  have := congrArg (fun ρ => ρ (MvPolynomial.X c)) h
  simpa [coord, ev_X, pairOf] using this

lemma eval_rY (n : ℕ) (c : Idx E) :
    (Pseq E n).eval (rY E none (some c)) = val E (pairOf E n) c.1 := by
  rw [rY, ← Scheme.pt.eval_pt, mp_pt, Scheme.pt.eval_pt, aff_rr, Sp.eval_raw, wP,
    Sp.toRingHom_pt, tseq_coord]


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
    change _ = _ * val E (pairOf E n) c.1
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

lemma height_nat_le {N S : ℕ} (h1 : 1 ≤ N) (h : N ≤ S ^ 3) :
    height (N : ℚ) ≤ 3 * Real.log S := by
  have e := height_intCast ℚ (N : ℤ)
  rw [Int.cast_natCast, Int.norm_natCast] at e
  have h1' : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have e3 : (3 : ℝ) * Real.log S = Real.log ((S : ℝ) ^ 3) := by
    rw [Real.log_pow]; norm_num
  rw [e, max_eq_right h1', e3]
  have hS : (0 : ℝ) < (S : ℝ) ^ 3 := by
    have : 1 ≤ S ^ 3 := h1.trans h
    exact_mod_cast (show 0 < S ^ 3 by omega)
  exact Real.log_le_log (by linarith) (by exact_mod_cast h)

variable {E} in
lemma exists_nat_val {mn : ℕ × ℕ} (hmn : mn ∈ E.S) (c : Coord E.r) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ (mn.1 + mn.2) ^ 3 ∧
      (val E mn c = N ∨ val E mn c = (N : ℚ)⁻¹) := by
  have hP := E.sub hmn
  have hm0 : mn.1 ≠ 0 := m0_of hP
  have hn0 : mn.2 ≠ 0 := hP.2.2.1
  have hc := E.card mn hmn
  set S := mn.1 + mn.2
  have hmS : mn.1 ≤ S := Nat.le_add_right _ _
  have hnS : mn.2 ≤ S := Nat.le_add_left _ _
  have hS1 : 1 ≤ S := by omega
  have hmn2 : mn.1 * mn.2 ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hmS hnS
  have hS23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hp (i : Fin E.r) : slot E.r mn i ≤ mn.1 * mn.2 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hm0 hn0))
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (slot_mem hc i)))
  have hp1 (i : Fin E.r) : 2 ≤ slot E.r mn i := (slot_prime hc i).two_le
  have hpm (i : Fin E.r) : slot E.r mn i ^ (expm E.r mn i + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : slot E.r mn i ^ expm E.r mn i ≤ mn.1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd _ _)
    calc _ ≤ mn.1 * (mn.1 * mn.2) := Nat.mul_le_mul h1 (hp i)
      _ ≤ S * S ^ 2 := Nat.mul_le_mul hmS hmn2
      _ = S ^ 3 := by ring
  have hpn (i : Fin E.r) : slot E.r mn i ^ (expn E.r mn i + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : slot E.r mn i ^ expn E.r mn i ≤ mn.2 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd _ _)
    calc _ ≤ mn.2 * (mn.1 * mn.2) := Nat.mul_le_mul h1 (hp i)
      _ ≤ S * S ^ 2 := Nat.mul_le_mul hnS hmn2
      _ = S ^ 3 := by ring
  have hpow (i : Fin E.r) (e : ℕ) : 1 ≤ slot E.r mn i ^ e := Nat.one_le_pow _ _ (by have := hp1 i; omega)
  cases c with
  | one => exact ⟨1, le_rfl, Nat.one_le_pow _ _ hS1, Or.inl (by simp [val])⟩
  | two =>
    refine ⟨2 ^ (mn.2.factorization 2 + 1), Nat.one_le_two_pow, ?_, Or.inl (by simp [val])⟩
    rw [pow_succ]
    have h1 : 2 ^ mn.2.factorization 2 ≤ mn.2 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd _ _)
    have hS2 : 2 ≤ S := by
      have : 1 ≤ mn.2 := Nat.pos_of_ne_zero hn0
      have : 1 ≤ mn.1 := Nat.pos_of_ne_zero hm0
      omega
    calc _ ≤ S * S := Nat.mul_le_mul (h1.trans hnS) hS2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 3 := hS23
  | free i => exact ⟨_, (hpow i 1).trans_eq (pow_one _), (hp i).trans (hmn2.trans hS23),
      Or.inl (by simp [val])⟩
  | pp i => exact ⟨_, (hpow i 1).trans_eq (pow_one _), (hp i).trans (hmn2.trans hS23),
      Or.inl (by simp [val])⟩
  | ppi i => exact ⟨_, (hpow i 1).trans_eq (pow_one _), (hp i).trans (hmn2.trans hS23),
      Or.inr (by simp [val])⟩
  | zm i => exact ⟨_, hpow i _, hpm i, Or.inl (by simp [val])⟩
  | zmi i => exact ⟨_, hpow i _, hpm i, Or.inr (by simp [val])⟩
  | zn i => exact ⟨_, hpow i _, hpn i, Or.inl (by simp [val])⟩
  | zni i => exact ⟨_, hpow i _, hpn i, Or.inr (by simp [val])⟩
  | qq i =>
    refine ⟨slot E.r mn i - 1, by have := hp1 i; omega,
      (Nat.sub_le _ _).trans ((hp i).trans (hmn2.trans hS23)), Or.inl ?_⟩
    rw [Nat.cast_sub (by have := hp1 i; omega)]
    simp [val]
  | qqi i =>
    refine ⟨slot E.r mn i - 1, by have := hp1 i; omega,
      (Nat.sub_le _ _).trans ((hp i).trans (hmn2.trans hS23)), Or.inr ?_⟩
    rw [Nat.cast_sub (by have := hp1 i; omega)]
    simp [val]

lemma height_vY_le (n : ℕ) (j : Option (Idx E)) : height (vY E n j) ≤ 3 * Lseq E n := by
  cases j with
  | none =>
    simp only [vY, Option.elim_none, height_one]
    have := Real.log_natCast_nonneg ((pairOf E n).1 + (pairOf E n).2)
    unfold Lseq; linarith
  | some c =>
    obtain ⟨N, h1, hN, h | h⟩ := exists_nat_val (pairOf_mem E n) c.1 <;>
    · simp only [vY, Option.elim_some, h, height_inv]
      exact height_nat_le h1 hN

lemma projH_vY_le (n : ℕ) :
    projectiveHeight (vY E n) ≤ Nat.card (Option (Idx E)) * (3 * Lseq E n) := by
  let := Fintype.ofFinite (Idx E)
  refine (projectiveHeight_le_affineHeight _).trans ?_
  refine (affineHeight_le_sum_of_cover (x := vY E n) (s := Finset.univ)
    (y := fun j (_ : Unit) => vY E n j) (fun _ _ => Set.finite_range _)
    (fun j => ⟨j, Finset.mem_univ _, (), rfl⟩)).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => height_vY_le E n j

/-! ### The size bound -/

/-- **Size.** The height of `Hb = mp^*O(1)` along the sequence is `O(log(m + n))`. -/
theorem size_bound (hs : HeightSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (heights E hs).h (Hb E) n ≤ C * Lseq E n := by
  have hw : IsWeil ((gP E).lineMap (PSpace.O1 (Option (Idx E)))) (wh E hs (Hb E)) := by
    convert wh_spec E hs (Hb E) using 1
    exact (Hb_eq E).symm
  obtain ⟨B, hB⟩ := IsWeil.projective hs.toCenterSpec hw (mdl E).π
    (PSpace.generates_pull_X (gP E))
  set k : ℝ := (Nat.card (Option (Idx E)) : ℝ)
  refine ⟨3 * k + 1, by positivity, ?_⟩
  filter_upwards [(Lseq_tendsto E).eventually_ge_atTop B] with n hn
  have h1 := (abs_le.mp (hB (Pseq E n))).2
  have he : (fun j => (Pseq E n).eval ((gP E).rawMap (PSpace.X j))) =
      fun j => (Pseq E n).eval (sP E none) * vY E n j := funext fun j => eval_sP E n j
  rw [he, projectiveHeight_mul (Set.finite_range _) (eval_sP_none_ne E n)] at h1
  have h2 := projH_vY_le E n
  rw [heights_h]
  nlinarith

/-! ### The conditional theorem, with the size input discharged -/

/-- **The remaining height inputs** (proximity and counting) for the family `E`. -/
def HeightInputs34 (hs : HeightSpec) : Prop :=
  ∃ (M : ReductionModel (mdl E).π) (c : ℝ), 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M.count (bdD E ∪ bdE E) (Pseq E n) ≤ ε * Lseq E n) ∧
    (∀ᶠ n in atTop, c * Lseq E n ≤ (heights E hs).h (boundaryLine (bdE E)) n)

lemma heightInputs_of_34 (hs : HeightSpec) (h : HeightInputs34 E hs) : HeightInputs E hs := by
  obtain ⟨M, c, hc, h3, h4⟩ := h
  obtain ⟨C, hC, h2⟩ := size_bound E hs
  exact ⟨M, c, C, hc, hC, h3, h2, h4⟩

/-- **Finiteness, conditional on the proximity and counting inputs.** -/
theorem finite_of_heightInputs34 (hs : HeightSpec) (hv : ClosedPointTruncatedBound)
    (hin : ∀ E : Extracted K, HeightInputs34 E hs) : (Pairs K).Finite :=
  finite_of_heightInputs hs hv fun E => heightInputs_of_34 E hs (hin E)

end AmicableBoundedOmega.OppositeParity
