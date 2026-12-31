import AmicableBoundedOmega.MarkedChart.Proximity
import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# The counting input over a chart

Along the sequence, the truncated counting term of `D ∪ E` is `o(L)`, provided
(`CountHyp`) there is a positive integer `N` at each point with `log N = o(L)` such that a
coordinate with a small reciprocal at a finite place `w` forces `w ∣ N`, and the marked
coordinate is a `w`-adic unit for `w ∤ N`.

At a large prime `w` where `P_n` reduces into `D ∪ E`, the center argument of
`CountSpec.center` forces a ratio of coordinates `x_k / x_j` (with `k = ∞` for `D`, `k` the
marked coordinate for `E`) to be `w`-adically small, hence `w ∣ N`. So the counting term is at
most `log b! + log N = o(L)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped NumberField

namespace AmicableBoundedOmega.MarkedChart

/-- **The counting hypothesis.** -/
structure CountHyp (E : Chart) where
  N : (Ring E →+* ℚ) → ℕ
  N_pos : ∀ t ∈ points E, 0 < N t
  ne : ∀ t ∈ points E, ∀ c, t (coord E c) ≠ 0
  dvd : ∀ t ∈ points E, ∀ (w : FinPlace ℚ) (c : Idx E),
    w.abv ((t (coord E c))⁻¹) < 1 → w.resPrime.val ∣ N t
  marked_unit : ∀ t ∈ points E, ∀ w : FinPlace ℚ, ¬ w.resPrime.val ∣ N t →
    w.abv (t (coord E (twoIdx E))) = 1
  c0 : ℝ
  small : ∀ ε : ℝ, 0 < ε → {t ∈ points E | ε * E.L t + c0 < Real.log (N t)}.Finite

variable (E : Chart)

/-! ### All coordinates at the points -/

lemma vY_ne_zero (H : CountHyp E) (n : ℕ) (j : Option (Idx E)) : vY E n j ≠ 0 := by
  cases j with
  | none => simp [vY]
  | some c => exact H.ne _ (tseq E n).2.1 c

lemma mp_mem_all (H : CountHyp E) (n : ℕ) (j : Option (Idx E)) :
    mp E (Pseq E n).support ∈ PSpace.relChart S₀ j := by
  rw [← isUnit_sP_iff]
  have h : (Pseq E n).eval (sP E j) ≠ 0 := by
    rw [eval_sP]; exact mul_ne_zero (eval_sP_none_ne E n) (vY_ne_zero E H n j)
  rw [Scheme.pt.eval_def] at h
  exact isUnit_of_map_unit (Pseq E n).evalOs _ h.isUnit

lemma rY_none_none {t : Yv E} (ht : mp E t ∈ PSpace.relChart S₀ (none : Option (Idx E))) :
    rY E none none t = 1 := by
  rw [rY, rr, Scheme.Hom.rawMap_apply, Scheme.rawOf_apply (X := P E) _ ht,
    PSpace.relRatio_self, map_one, map_one]

lemma eval_rY_none (n : ℕ) (j : Option (Idx E)) :
    (Pseq E n).eval (rY E none j) = vY E n j := by
  cases j with
  | some c => exact eval_rY E n c
  | none =>
    rw [Scheme.pt.eval_congr (t := 1) _ (by rw [rY_none_none E (mp_mem E n)]; rfl), map_one]
    rfl

lemma eval_rY_gen (H : CountHyp E) (n : ℕ) (j k : Option (Idx E)) :
    (Pseq E n).eval (rY E j k) = vY E n k / vY E n j := by
  have h := rY_mul E none j k (mp_mem_all E H n none) (mp_mem_all E H n j)
  have e : (Pseq E n).eval (rY E none j * rY E j k) = (Pseq E n).eval (rY E none k) :=
    Scheme.pt.eval_congr _ (by rw [Pi.mul_apply]; exact h)
  rw [map_mul, eval_rY_none, eval_rY_none] at e
  rw [eq_div_iff (vY_ne_zero E H n j), ← e, mul_comm]

lemma abv_lt_one_dvd (w : FinPlace ℚ) {N : ℕ} (h : w.abv (N : ℚ) < 1) :
    w.resPrime.val ∣ N := by
  by_contra hn
  have := (w.abv_eq_one_iff (N : 𝓞 ℚ)).mpr (by rw [FinPlace.natCast_mem]; exact hn)
  simp only [map_natCast] at this
  linarith

lemma one_le_abv_inv (w : FinPlace ℚ) {N : ℕ} (hN : N ≠ 0) : 1 ≤ w.abv ((N : ℚ)⁻¹) := by
  rw [map_inv₀]
  have h1 : w.abv (N : ℚ) ≤ 1 := by simpa using w.abv_le_one (N : 𝓞 ℚ)
  have h0 : 0 < w.abv (N : ℚ) := w.abv.pos (by exact_mod_cast hN)
  exact one_le_inv₀ h0 |>.mpr h1

/-! ### The center argument -/

lemma isClosed_DE : IsClosed (bdD E ∪ bdE E) := (isClosed_bdD E).union (isClosed_bdE E)

lemma support_not_mem_DE (n : ℕ) : (Pseq E n).support ∉ bdD E ∪ bdE E := by
  rintro (h | h)
  · rw [bdD_eq] at h; exact h (mp_mem E n)
  · exact bdE_sub E h (mp_mem_two E n)

/-- **Contact forces divisibility.** Beyond a fixed bound, every prime at which `P_n` reduces
into `D ∪ E` divides `N` at that point. -/
theorem contact_dvd (hs : HeightSpec) (hc : CountSpec) (H : CountHyp E)
    (M : ReductionModel (mdl E).π) :
    ∃ b : ℕ, ∀ (n : ℕ) (w : FinPlace ℚ), M.contact (bdD E ∪ bdE E) (Pseq E n) w →
      b < w.resPrime.val → w.resPrime.val ∣ H.N (tseq E n).1 := by
  by_contra hneg
  push Not at hneg
  choose nn ww hcon hlt hnd using hneg
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let x : ∀ _ : ℕ, (Yv E).pt ℚ := fun i => Pseq E (nn i)
  let v : ∀ _ : ℕ, Place ℚ := fun i => .fin (ww i)
  obtain ⟨c, hcen⟩ := hs.toCenterSpec.exists_center (mdl E).π u (F := fun _ => ℚ) x v
  have mv : Tendsto (fun i => (v i).base) u cofinite := by
    refine Filter.tendsto_def.mpr fun s hs => ?_
    rw [Filter.mem_cofinite] at hs
    obtain ⟨B, hB⟩ := (hs.image fun o : Option Nat.Primes => o.elim 0 Subtype.val).bddAbove
    filter_upwards [hu (eventually_ge_atTop B)] with i hi
    by_contra hns
    have h1 : (ww i).resPrime.val ≤ B := hB ⟨some (ww i).resPrime, hns, rfl⟩
    have := hlt i
    omega
  have hcent := hc.center M (isClosed_DE E) hcen mv
  have hcD : c ∈ bdD E ∪ bdE E := by
    obtain ⟨i, hi⟩ := hcent.exists
    exact (hi (ww i) rfl).mp (hcon i)
  obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart S₀ (mp E c)
  obtain ⟨k, hk, hk2⟩ : ∃ k : Option (Idx E), mp E c ∉ PSpace.relChart S₀ k ∧
      (k = none ∨ k = twoP E) := by
    rcases hcD with h | h
    · rw [bdD_eq] at h; exact ⟨none, h, Or.inl rfl⟩
    · exact ⟨twoP E, bdE_sub E h, Or.inr rfl⟩
  have hreg : (Yv E).RegAt c (rY E j k) := regAt_ratio E (mp E) j k hj
  have hnu : ¬ IsUnit (rY E j k c) := fun h => hk ((isUnit_ratio E (mp E) j k hj).mp h)
  have hnot := (hcen.unit_iff hreg).not.mp hnu
  have h0 : ¬ ∀ᶠ i in u, Real.exp (-((0 : PlaceBound) (v i).base)) ≤
      (v i).abv ((x i).eval (rY E j k)) := fun hh => hnot ⟨0, hh⟩
  have hsmall := Ultrafilter.eventually_not.mpr h0
  obtain ⟨i, hi, hi3⟩ := (hsmall.and (hu (eventually_ge_atTop 3))).exists
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, Real.exp_zero, not_le] at hi
  change (ww i).abv ((Pseq E (nn i)).eval (rY E j k)) < 1 at hi
  rw [eval_rY_gen E H] at hi
  have hinv : (ww i).abv ((vY E (nn i) j)⁻¹) < 1 := by
    rcases hk2 with rfl | rfl
    · simpa [vY, div_eq_mul_inv] using hi
    · rw [vY_two, div_eq_mul_inv, map_mul,
        H.marked_unit _ (tseq E (nn i)).2.1 (ww i) (hnd i), one_mul] at hi
      exact hi
  apply hnd i
  cases j with
  | none => simp [vY] at hinv
  | some c' => exact H.dvd _ (tseq E (nn i)).2.1 (ww i) c' hinv

/-! ### The counting bound -/

/-- The counting term is at most `log(b! · N)`. -/
lemma count_le (hc : CountSpec) (H : CountHyp E) (M : ReductionModel (mdl E).π) {b : ℕ}
    (hb : ∀ (n : ℕ) (w : FinPlace ℚ), M.contact (bdD E ∪ bdE E) (Pseq E n) w →
      b < w.resPrime.val → w.resPrime.val ∣ H.N (tseq E n).1) (n : ℕ) :
    M.count (bdD E ∪ bdE E) (Pseq E n) ≤
      Real.log ((b.factorial * H.N (tseq E n).1 : ℕ) : ℝ) := by
  classical
  have hfin := hc.finite_contact M (isClosed_DE E) (Pseq E n) (support_not_mem_DE E n)
  set T := hfin.toFinset
  unfold ReductionModel.count
  rw [Module.finrank_self, Nat.cast_one, div_one]
  rw [finsum_eq_sum_of_support_subset (s := T) _ (by
    intro w hw
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    simpa [T] using hw.1)]
  have hT : ∀ w ∈ T, M.contact (bdD E ∪ bdE E) (Pseq E n) w := fun w hw => by simpa [T] using hw
  rw [Finset.sum_congr rfl fun w hw => ite_eq_left (hT w hw)]
  have hnorm (w : FinPlace ℚ) : (w.asIdeal.absNorm : ℝ) = w.resPrime.val := by
    rw [FinPlace.absNorm_of_rank_one w (Module.finrank_self ℚ)]
  simp_rw [hnorm]
  have hpos (w : FinPlace ℚ) : (0 : ℝ) < w.resPrime.val := by
    exact_mod_cast w.resPrime.property.pos
  rw [← Real.log_prod (fun w _ => (hpos w).ne')]
  have hinj : Set.InjOn (fun w : FinPlace ℚ => w.resPrime.val) T :=
    fun a _ c _ h => FinPlace.rat_resPrime_injective (Subtype.ext h)
  have hprod : ∏ w ∈ T, (w.resPrime.val : ℝ) = ((∏ p ∈ T.image (fun w => w.resPrime.val), p : ℕ) : ℝ) := by
    rw [Finset.prod_image hinj]; push_cast; rfl
  rw [hprod]
  have hdvd : ∏ p ∈ T.image (fun w => w.resPrime.val), p ∣ b.factorial * H.N (tseq E n).1 := by
    refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.prime_iff.mp w.resPrime.property
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      by_cases h : w.resPrime.val ≤ b
      · exact dvd_mul_of_dvd_left (Nat.dvd_factorial w.resPrime.property.pos h) _
      · exact dvd_mul_of_dvd_right (hb n w (hT w hw) (not_le.mp h)) _
  have hN := Nat.mul_pos (Nat.factorial_pos b) (H.N_pos _ (tseq E n).2.1)
  have hle := Nat.le_of_dvd hN hdvd
  have hp0 : 0 < ∏ p ∈ T.image (fun w => w.resPrime.val), p :=
    Finset.prod_pos fun p hp => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp; exact w.resPrime.property.pos
  exact Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hle)

/-- **The counting term.** It is `o(L)` along the sequence. -/
theorem counting (hs : HeightSpec) (hc : CountSpec) (H : CountHyp E) : CountingInput E hs := by
  obtain ⟨M, -⟩ := hc.model (mdl E).π ∅
  obtain ⟨b, hb⟩ := contact_dvd E hs hc H M
  refine ⟨M, fun ε hε => ?_⟩
  set C0 : ℝ := Real.log (b.factorial : ℝ) + H.c0
  have hsm : ∀ᶠ n in atTop, Real.log (H.N (tseq E n).1) ≤ ε / 2 * Lseq E n + H.c0 :=
    eventually_points E (P := fun t => Real.log (H.N t) ≤ ε / 2 * E.L t + H.c0)
      ((H.small (ε / 2) (by positivity)).subset fun t ⟨ht, hn⟩ => ⟨ht, not_le.mp hn⟩)
  filter_upwards [hsm, (Lseq_tendsto E).eventually_ge_atTop (2 * C0 / ε)] with n h1 h2
  have hcount := count_le E hc H M hb n
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hNp : (0 : ℝ) < H.N (tseq E n).1 := by exact_mod_cast H.N_pos _ (tseq E n).2.1
  rw [Nat.cast_mul, Real.log_mul hf.ne' hNp.ne'] at hcount
  have h3 : 2 * C0 ≤ ε * Lseq E n := by
    rw [div_le_iff₀ hε] at h2; linarith
  linarith

/-! ### The assembled theorem over a chart -/

/-- **No rigid chart with the size, proximity and counting hypotheses.** Given OpenAI's
`HeightSpec`, `ClosedPointTruncatedBound` and `CountSpec`, a chart whose coordinates admit no
nonconstant polynomial trajectory through the generic point cannot satisfy `SizeHyp`,
`ProxHyp` and `CountHyp`. -/
theorem false_of_hyps (hs : HeightSpec) (hv : ClosedPointTruncatedBound) (hc : CountSpec)
    {A : ℝ} (hA : SizeHyp E A) (hP : ProxHyp E) (hC : CountHyp E)
    (hrig : ArcSection.AffineRigid ℚ (x E)) : False :=
  false_of_heightInputs E hs hv (heightInputs_of_34 E hs hA
    (heightInputs34_of_counting E hs hP (counting E hs hc hC))) hrig

end AmicableBoundedOmega.MarkedChart
