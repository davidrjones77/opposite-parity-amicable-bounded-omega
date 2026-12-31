import AmicableBoundedOmega.Proximity
import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# The counting term

Along the sequence, the truncated counting term of `D ∪ E` is `o(log(m+n))`. Stated against
OpenAI's `CountSpec` (their own `Prop`, proved in openai/math).

At a large prime `p` where `P_n` reduces into `D ∪ E`, the center argument of `CountSpec.center`
forces a ratio of coordinates `x_k / x_j` (with `k = ∞` for `D`, `k = 2` for `E`) to be `p`-adically
small; since every coordinate is `N` or `1/N`, this forces `p ∣ N_n = 2 ∏_{i ∉ s} p_i (p_i − 1)`.
So the counting term is at most `O(1) + log N_n ≤ O(1) + log 2 + 2 log Rnf = o(L)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped NumberField

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

/-! ### All coordinates at the points -/

lemma vY_ne_zero (n : ℕ) (j : Option (Idx E)) : vY E n j ≠ 0 := by
  cases j with
  | none => simp [vY]
  | some c =>
    obtain ⟨N, h1, -, h | h⟩ := exists_nat_val (pairOf_mem E n) c.1 <;>
    · change val E (pairOf E n) c.1 ≠ 0
      rw [h]; have : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simpa using this

lemma mp_mem_all (n : ℕ) (j : Option (Idx E)) :
    mp E (Pseq E n).support ∈ PSpace.relChart S₀ j := by
  rw [← isUnit_sP_iff]
  have h : (Pseq E n).eval (sP E j) ≠ 0 := by
    rw [eval_sP]; exact mul_ne_zero (eval_sP_none_ne E n) (vY_ne_zero E n j)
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

lemma eval_rY_gen (n : ℕ) (j k : Option (Idx E)) :
    (Pseq E n).eval (rY E j k) = vY E n k / vY E n j := by
  have h := rY_mul E none j k (mp_mem_all E n none) (mp_mem_all E n j)
  have e : (Pseq E n).eval (rY E none j * rY E j k) = (Pseq E n).eval (rY E none k) :=
    Scheme.pt.eval_congr _ (by rw [Pi.mul_apply]; exact h)
  rw [map_mul, eval_rY_none, eval_rY_none] at e
  rw [eq_div_iff (vY_ne_zero E n j), ← e, mul_comm]

/-! ### Primes at which a reciprocal coordinate is small -/

/-- `N_n = 2 ∏_{i ∉ s} p_i (p_i − 1)`. -/
noncomputable def Nn (mn : ℕ × ℕ) : ℕ :=
  2 * ∏ i ∈ Finset.univ.filter (· ∉ E.s), (slot E.r mn i * (slot E.r mn i - 1))

lemma dvd_Nn_slot {mn : ℕ × ℕ} {i : Fin E.r} (hi : i ∉ E.s) :
    slot E.r mn i * (slot E.r mn i - 1) ∣ Nn E mn :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (by simpa using hi)) _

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

variable {E} in
lemma dvd_Nn_of_lt (w : FinPlace ℚ) {mn : ℕ × ℕ} (hmn : mn ∈ E.S) (c : Idx E)
    (h : w.abv ((val E mn c.1)⁻¹) < 1) : w.resPrime.val ∣ Nn E mn := by
  have hc := E.card mn hmn
  have hp := w.resPrime.property
  obtain ⟨c, hv⟩ := c
  have hne (i : Fin E.r) : slot E.r mn i ≠ 0 := (slot_prime hc i).ne_zero
  have hge (i : Fin E.r) : 2 ≤ slot E.r mn i := (slot_prime hc i).two_le
  have hcontra {N : ℕ} (hN : N ≠ 0) (e : val E mn c = N) : False := by
    rw [e] at h; exact absurd (one_le_abv_inv w hN) (not_le.mpr h)
  cases c with
  | one => simp [val] at h
  | two => exact (hcontra (N := 2 ^ (mn.2.factorization 2 + 1)) (by positivity)
      (by simp [val])).elim
  | free i => exact (hcontra (hne i) rfl).elim
  | pp i => exact (hcontra (hne i) rfl).elim
  | zm i => exact (hcontra (N := slot E.r mn i ^ (expm E.r mn i + 1)) (pow_ne_zero _ (hne i))
      (by simp [val])).elim
  | zn i => exact (hcontra (N := slot E.r mn i ^ (expn E.r mn i + 1)) (pow_ne_zero _ (hne i))
      (by simp [val])).elim
  | qq i =>
    exact (hcontra (show slot E.r mn i - 1 ≠ 0 by have := hge i; omega)
      (by simp only [val]; rw [Nat.cast_sub (by have := hge i; omega)]; simp)).elim
  | ppi i =>
    simp only [val, inv_inv] at h
    exact (abv_lt_one_dvd w h).trans
      ((Dvd.intro _ rfl).trans (dvd_Nn_slot E (mn := mn) hv))
  | zmi i =>
    simp only [val, inv_inv] at h
    have h' : w.abv ((slot E.r mn i ^ (expm E.r mn i + 1) : ℕ) : ℚ) < 1 := by
      push_cast; exact h
    exact (hp.dvd_of_dvd_pow (abv_lt_one_dvd w h')).trans
      ((Dvd.intro _ rfl).trans (dvd_Nn_slot E (mn := mn) hv))
  | zni i =>
    simp only [val, inv_inv] at h
    have h' : w.abv ((slot E.r mn i ^ (expn E.r mn i + 1) : ℕ) : ℚ) < 1 := by
      push_cast; exact h
    exact (hp.dvd_of_dvd_pow (abv_lt_one_dvd w h')).trans
      ((Dvd.intro _ rfl).trans (dvd_Nn_slot E (mn := mn) hv))
  | qqi i =>
    simp only [val, inv_inv] at h
    have h' : w.abv ((slot E.r mn i - 1 : ℕ) : ℚ) < 1 := by
      rw [Nat.cast_sub (by have := hge i; omega)]; simpa using h
    exact (abv_lt_one_dvd w h').trans
      ((Dvd.intro_left _ rfl).trans (dvd_Nn_slot E (mn := mn) hv))

/-! ### The center argument -/

lemma isClosed_DE : IsClosed (bdD E ∪ bdE E) := (isClosed_bdD E).union (isClosed_bdE E)

lemma support_not_mem_DE (n : ℕ) : (Pseq E n).support ∉ bdD E ∪ bdE E := by
  rintro (h | h)
  · rw [bdD_eq] at h; exact h (mp_mem E n)
  · exact bdE_sub E h (mp_mem_two E n)

lemma abv_two_pow_eq_one (w : FinPlace ℚ) (hw : w.resPrime.val ≠ 2) (e : ℕ) :
    w.abv ((2 : ℚ) ^ e) = 1 := by
  rw [map_pow]
  have h' := (w.abv_eq_one_iff ((2 : ℕ) : 𝓞 ℚ)).mpr (by
    rw [FinPlace.natCast_mem]
    intro hd
    exact hw ((Nat.prime_dvd_prime_iff_eq w.resPrime.property Nat.prime_two).mp hd))
  have h : w.abv (2 : ℚ) = 1 := by exact_mod_cast h'
  rw [h, one_pow]

/-- **Contact forces divisibility.** Beyond a fixed bound, every prime at which `P_n` reduces
into `D ∪ E` divides `N_n`. -/
theorem contact_dvd (hs : HeightSpec) (hc : CountSpec) (M : ReductionModel (mdl E).π) :
    ∃ b : ℕ, ∀ (n : ℕ) (w : FinPlace ℚ), M.contact (bdD E ∪ bdE E) (Pseq E n) w →
      b < w.resPrime.val → w.resPrime.val ∣ Nn E (pairOf E n) := by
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
  rw [eval_rY_gen] at hi
  have hp2 : (ww i).resPrime.val ≠ 2 := by have := hlt i; omega
  have hinv : (ww i).abv ((vY E (nn i) j)⁻¹) < 1 := by
    rcases hk2 with rfl | rfl
    · simpa [vY, div_eq_mul_inv] using hi
    · rw [vY_two, div_eq_mul_inv, map_mul, abv_two_pow_eq_one _ hp2, one_mul] at hi
      exact hi
  apply hnd i
  cases j with
  | none => simp [vY] at hinv
  | some c' => exact dvd_Nn_of_lt (ww i) (pairOf_mem E (nn i)) c' hinv

/-! ### The counting bound -/

lemma Nn_pos (mn : ℕ × ℕ) (hmn : mn ∈ E.S) : 0 < Nn E mn := by
  have hc := E.card mn hmn
  unfold Nn
  refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
  have := (slot_prime hc i).two_le
  exact Nat.mul_pos (by omega) (by omega)

lemma log_Nn_le (mn : ℕ × ℕ) (hmn : mn ∈ E.S) :
    Real.log (Nn E mn) ≤ Real.log 2 + 2 * Real.log (Rnf E mn) := by
  have hc := E.card mn hmn
  have hR := one_le_Rnf hmn
  have hle : (Nn E mn : ℝ) ≤ 2 * Rnf E mn ^ 2 := by
    unfold Nn Rnf
    push_cast
    rw [← Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_))
      (by norm_num)
    · have := (slot_prime hc i).two_le
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (2 : ℝ) ≤ slot E.r mn i := by exact_mod_cast this
      nlinarith
    · have := (slot_prime hc i).two_le
      rw [Nat.cast_sub (by omega), sq]
      have : (2 : ℝ) ≤ slot E.r mn i := by exact_mod_cast this
      nlinarith
  have hpos : (0 : ℝ) < Nn E mn := by exact_mod_cast Nn_pos E mn hmn
  calc Real.log (Nn E mn) ≤ Real.log (2 * Rnf E mn ^ 2) := Real.log_le_log hpos hle
    _ = Real.log 2 + 2 * Real.log (Rnf E mn) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

/-- The counting term is at most `log(b! · N_n)`. -/
lemma count_le (hc : CountSpec) (M : ReductionModel (mdl E).π) {b : ℕ}
    (hb : ∀ (n : ℕ) (w : FinPlace ℚ), M.contact (bdD E ∪ bdE E) (Pseq E n) w →
      b < w.resPrime.val → w.resPrime.val ∣ Nn E (pairOf E n)) (n : ℕ) :
    M.count (bdD E ∪ bdE E) (Pseq E n) ≤
      Real.log ((b.factorial * Nn E (pairOf E n) : ℕ) : ℝ) := by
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
  have hdvd : ∏ p ∈ T.image (fun w => w.resPrime.val), p ∣ b.factorial * Nn E (pairOf E n) := by
    refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.prime_iff.mp w.resPrime.property
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      by_cases h : w.resPrime.val ≤ b
      · exact dvd_mul_of_dvd_left (Nat.dvd_factorial w.resPrime.property.pos h) _
      · exact dvd_mul_of_dvd_right (hb n w (hT w hw) (not_le.mp h)) _
  have hN := Nat.mul_pos (Nat.factorial_pos b) (Nn_pos E _ (pairOf_mem E n))
  have hle := Nat.le_of_dvd hN hdvd
  have hp0 : 0 < ∏ p ∈ T.image (fun w => w.resPrime.val), p :=
    Finset.prod_pos fun p hp => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hp; exact w.resPrime.property.pos
  exact Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hle)

/-- **The counting term.** The counting term on `D ∪ E` is `o(log(m + n))` along the sequence. -/
theorem counting (hs : HeightSpec) (hc : CountSpec) : CountingInput E hs := by
  obtain ⟨M, -⟩ := hc.model (mdl E).π ∅
  obtain ⟨b, hb⟩ := contact_dvd E hs hc M
  refine ⟨M, fun ε hε => ?_⟩
  obtain ⟨cR, hcR⟩ := log_Rnf_small E
  set C0 : ℝ := Real.log (b.factorial : ℝ) + Real.log 2 + 2 * cR
  filter_upwards [hcR (ε / 4) (by positivity),
    (Lseq_tendsto E).eventually_ge_atTop (2 * C0 / ε)] with n h1 h2
  have hcount := count_le E hc M hb n
  have hN := log_Nn_le E _ (pairOf_mem E n)
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hNp : (0 : ℝ) < Nn E (pairOf E n) := by exact_mod_cast Nn_pos E _ (pairOf_mem E n)
  rw [Nat.cast_mul, Real.log_mul hf.ne' hNp.ne'] at hcount
  have h3 : 2 * C0 ≤ ε * Lseq E n := by
    rw [div_le_iff₀ hε] at h2; linarith
  nlinarith

/-- **Finiteness from OpenAI's three `Prop`s.** For every `K` there are finitely many
opposite-parity amicable pairs `(m, n)` (`m` odd, `n` even) with `ω(mn) ≤ K`, given
`HeightSpec`, `ClosedPointTruncatedBound` and `CountSpec` (OpenAI's own statements, proved in
openai/math and taken here as hypotheses). -/
theorem finite_of_specs (hs : HeightSpec) (hv : ClosedPointTruncatedBound) (hc : CountSpec) (K : ℕ) :
    (Pairs K).Finite :=
  finite_of_counting hs hv fun E => counting E hs hc

end AmicableBoundedOmega.OppositeParity
