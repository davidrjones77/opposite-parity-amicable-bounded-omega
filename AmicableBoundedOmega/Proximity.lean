import AmicableBoundedOmega.SizeBound
import AmicableBoundedOmega.LocalHeight
import AmicableBoundedOmega.TwoAdicSize

/-!
# Proximity to `E` at the prime 2

Plan. With `σ_D, σ_E` the boundary
sections, `s_∞ = X_∞`, `s_2 = X_2` the pulled-back coordinate sections of `Hb`:

1. *Sections* (this part). `s_2 · u = (σ_D σ_E)^b` with `u` regular (Nullstellensatz,
   `eventually_exists_subtract`, since `{s_2 = 0} ⊆ D ∪ E`), and `σ_D · u' = s_∞` with `u'`
   regular (since `{s_∞ = 0} = D`).
2. *Local heights at 2.* `λ_{s,v} = price_v − log|s|_v` for a metric of the line of `s`: bounded
   below where `s ≠ 0`, additive in products, metric-independent up to a `PlaceBound`, and
   `h ≥ λ_{s,2} − O(1)` by the product formula.
3. *The computation at 2.* `λ_{s_2,2} − λ_{s_∞,2} = (k+1) log 2`, `λ_{s_∞,2} ≤ log max_c |x_c|_2 + O(1)`,
   and `log max_c |x_c|_2 = o(L)` (only the reciprocals of `p − 1` of moving bases are 2-adically
   large, and `log p ≤ L/a` with `a → ∞`).
4. *Assembly.* `b λ_{E,2} ≥ (k+1) log 2 − (b−1) o(L) − O(1)`, then `TwoAdic.log_sum_lt`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped nonZeroDivisors NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace AmicableBoundedOmega.OppositeParity

variable {K : ℕ} (E : Extracted K)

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


/-! ### Step 3a: the 2-adic absolute value on ℚ -/

section TwoAdic

variable {z : FinPlace ℚ} (hz : z.resPrime.val = 2)
include hz

omit hz in
lemma abv_nat_le (n : ℕ) : z.abv (n : ℚ) ≤ 1 := by
  simpa using z.abv_le_one (n : 𝓞 ℚ)

lemma abv_odd {n : ℕ} (ho : Odd n) : z.abv (n : ℚ) = 1 := by
  have h := (z.abv_eq_one_iff (n : 𝓞 ℚ)).mpr (by
    rw [FinPlace.natCast_mem, hz]
    exact ho.not_two_dvd_nat)
  simpa using h

lemma abv_two : z.abv (2 : ℚ) = 1 / 2 := by
  have h := PPlace.abv_p (K := ℚ) (p := 2) ⟨z, hz⟩
  simpa using h

lemma abv_nat_ge {n : ℕ} (hn : n ≠ 0) : (n : ℝ)⁻¹ ≤ z.abv (n : ℚ) := by
  obtain ⟨a, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  push_cast
  rw [map_mul, map_pow, abv_two hz, abv_odd hz ho, mul_one]
  have h2 : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho.pos
  rw [mul_inv, one_div, inv_pow]
  calc ((2 : ℝ) ^ a)⁻¹ * (o : ℝ)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h2) (by positivity)
    _ = _ := mul_one _

end TwoAdic

/-! ### Step 3b: the 2-adic size of the coordinates -/

/-- The product of the non-free primes. -/
noncomputable def Rnf (mn : ℕ × ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (· ∉ E.s), (slot E.r mn i : ℝ)

variable {E} in
lemma one_le_Rnf {mn : ℕ × ℕ} (hmn : mn ∈ E.S) : 1 ≤ Rnf E mn :=
  Finset.one_le_prod₀ fun i _ => by
    exact_mod_cast (slot_prime (E.card mn hmn) i).one_lt.le

variable {E} in
lemma abv_val_le {z : FinPlace ℚ} (hz : z.resPrime.val = 2) {mn : ℕ × ℕ} (hmn : mn ∈ E.S)
    (c : Idx E) : z.abv (val E mn c.1) ≤ Rnf E mn := by
  have hR := one_le_Rnf hmn
  have hc := E.card mn hmn
  have hodd (i : Fin E.r) : Odd (slot E.r mn i) :=
    (slot_prime hc i).odd_of_ne_two (slot_ne_two hc i)
  have hle (n : ℕ) : z.abv (n : ℚ) ≤ Rnf E mn := (abv_nat_le n).trans hR
  obtain ⟨c, hv⟩ := c
  cases c with
  | one => simpa [val] using hle 1
  | two => simpa [val] using hle (2 ^ (mn.2.factorization 2 + 1))
  | free i => exact hle _
  | pp i => exact hle _
  | zm i => simpa [val] using hle (slot E.r mn i ^ (expm E.r mn i + 1))
  | zn i => simpa [val] using hle (slot E.r mn i ^ (expn E.r mn i + 1))
  | ppi i => simp [val, map_inv₀, abv_odd hz (hodd i), hR]
  | zmi i =>
    have := abv_odd hz ((hodd i).pow (n := expm E.r mn i + 1))
    simp only [val, map_inv₀]
    push_cast at this
    rw [this, inv_one]; exact hR
  | zni i =>
    have := abv_odd hz ((hodd i).pow (n := expn E.r mn i + 1))
    simp only [val, map_inv₀]
    push_cast at this
    rw [this, inv_one]; exact hR
  | qq i =>
    have h2 := (slot_prime hc i).two_le
    simp only [val]
    rw [show (slot E.r mn i : ℚ) - 1 = ((slot E.r mn i - 1 : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]; simp]
    exact hle _
  | qqi i =>
    have h2 := (slot_prime hc i).two_le
    have hi : i ∉ E.s := hv
    simp only [val]
    rw [show (slot E.r mn i : ℚ) - 1 = ((slot E.r mn i - 1 : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]; simp, map_inv₀]
    have hne : slot E.r mn i - 1 ≠ 0 := by omega
    have hge := abv_nat_ge hz hne
    have hpos : (0 : ℝ) < ((slot E.r mn i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    calc (z.abv ((slot E.r mn i - 1 : ℕ) : ℚ))⁻¹ ≤ ((slot E.r mn i - 1 : ℕ) : ℝ) := by
          rw [inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hpos) hge) hpos]; exact hge
      _ ≤ (slot E.r mn i : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ Rnf E mn := by
          unfold Rnf
          have hm : i ∈ Finset.univ.filter (· ∉ E.s) := by simpa using hi
          rw [← Finset.mul_prod_erase _ _ hm]
          exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun j _ => by
            exact_mod_cast (slot_prime hc j).one_lt.le)

/-! ### Step 3c: the non-free primes are `exp(o(L))` -/

lemma log_slot_small (i : Fin E.r) (hi : i ∉ E.s) : ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, Real.log (slot E.r (pairOf E n) i) ≤ ε * Lseq E n + c := by
  have hL0 (n : ℕ) : 0 ≤ Lseq E n := Real.log_natCast_nonneg _
  rcases E.rest i hi with ⟨c₀, hc₀⟩ | hm | hn
  · refine ⟨Real.log c₀, fun ε hε => Eventually.of_forall fun n => ?_⟩
    rw [hc₀ _ (pairOf_mem E n)]
    nlinarith [hL0 n]
  all_goals refine ⟨0, fun ε hε => ?_⟩
  · have hinj : Function.Injective fun n => expm E.r (pairOf E n) i :=
      fun a b h => pairOf_injective E (hm (pairOf_mem E a) (pairOf_mem E b) h)
    have ht : Tendsto (fun n => expm E.r (pairOf E n) i) atTop atTop :=
      Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
    filter_upwards [ht.eventually_ge_atTop (⌈ε⁻¹⌉₊ + 1)] with n hn
    set mn := pairOf E n
    have hP := E.sub (pairOf_mem E n)
    have hm0 : mn.1 ≠ 0 := m0_of hP
    have hp := slot_prime (E.card mn (pairOf_mem E n)) i
    have hdvd : slot E.r mn i ^ expm E.r mn i ≤ mn.1 + mn.2 :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd _ _)).trans (Nat.le_add_right _ _)
    have hlog : (expm E.r mn i : ℝ) * Real.log (slot E.r mn i) ≤ Lseq E n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by have := hp.pos; positivity) (by exact_mod_cast hdvd)
    have hlp : 0 ≤ Real.log (slot E.r mn i) := Real.log_natCast_nonneg _
    have he : ε⁻¹ ≤ (expm E.r mn i : ℝ) := by
      have := Nat.le_ceil ε⁻¹
      have : ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ expm E.r mn i := by exact_mod_cast hn
      push_cast at this; linarith
    have : Real.log (slot E.r mn i) ≤ ε * (expm E.r mn i * Real.log (slot E.r mn i)) := by
      have h1 : 1 ≤ ε * expm E.r mn i := by
        rw [← mul_inv_cancel₀ hε.ne']; exact mul_le_mul_of_nonneg_left he hε.le
      nlinarith
    nlinarith
  · have hinj : Function.Injective fun n => expn E.r (pairOf E n) i :=
      fun a b h => pairOf_injective E (hn (pairOf_mem E a) (pairOf_mem E b) h)
    have ht : Tendsto (fun n => expn E.r (pairOf E n) i) atTop atTop :=
      Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
    filter_upwards [ht.eventually_ge_atTop (⌈ε⁻¹⌉₊ + 1)] with n hn
    set mn := pairOf E n
    have hP := E.sub (pairOf_mem E n)
    have hn0 : mn.2 ≠ 0 := hP.2.2.1
    have hp := slot_prime (E.card mn (pairOf_mem E n)) i
    have hdvd : slot E.r mn i ^ expn E.r mn i ≤ mn.1 + mn.2 :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd _ _)).trans (Nat.le_add_left _ _)
    have hlog : (expn E.r mn i : ℝ) * Real.log (slot E.r mn i) ≤ Lseq E n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by have := hp.pos; positivity) (by exact_mod_cast hdvd)
    have hlp : 0 ≤ Real.log (slot E.r mn i) := Real.log_natCast_nonneg _
    have he : ε⁻¹ ≤ (expn E.r mn i : ℝ) := by
      have := Nat.le_ceil ε⁻¹
      have : ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ expn E.r mn i := by exact_mod_cast hn
      push_cast at this; linarith
    have : Real.log (slot E.r mn i) ≤ ε * (expn E.r mn i * Real.log (slot E.r mn i)) := by
      have h1 : 1 ≤ ε * expn E.r mn i := by
        rw [← mul_inv_cancel₀ hε.ne']; exact mul_le_mul_of_nonneg_left he hε.le
      nlinarith
    nlinarith

lemma log_Rnf_small : ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, Real.log (Rnf E (pairOf E n)) ≤ ε * Lseq E n + c := by
  classical
  let T := Finset.univ.filter (· ∉ E.s)
  have h := fun i : T => log_slot_small E i.1 (Finset.mem_filter.mp i.2).2
  choose c hc using h
  refine ⟨∑ i, c i, fun ε hε => ?_⟩
  have hεT : 0 < ε / (T.card + 1) := by positivity
  have hev : ∀ᶠ n in atTop, ∀ i : T,
      Real.log (slot E.r (pairOf E n) i.1) ≤ ε / (T.card + 1) * Lseq E n + c i :=
    Filter.eventually_all.mpr fun i => hc i _ hεT
  filter_upwards [hev] with n hn
  have hpos (i : Fin E.r) : (0 : ℝ) < slot E.r (pairOf E n) i := by
    exact_mod_cast (slot_prime (E.card _ (pairOf_mem E n)) i).pos
  rw [Rnf, Real.log_prod (fun i _ => (hpos i).ne')]
  rw [← Finset.sum_coe_sort T]
  have hL0 : 0 ≤ Lseq E n := Real.log_natCast_nonneg _
  calc ∑ i : T, Real.log (slot E.r (pairOf E n) i.1)
      ≤ ∑ i : T, (ε / (T.card + 1) * Lseq E n + c i) := Finset.sum_le_sum fun i _ => hn i
    _ = T.card * (ε / (T.card + 1) * Lseq E n) + ∑ i, c i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul]
    _ ≤ ε * Lseq E n + ∑ i, c i := by
        have : (T.card : ℝ) * (ε / (T.card + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        nlinarith

/-! ### Step 4: assembly -/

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

lemma vY_two (n : ℕ) :
    vY E n (twoP E) = (2 : ℚ) ^ (padicValNat 2 (pairOf E n).2 + 1) := by
  simp [vY, twoP, twoIdx, val, Nat.factorization_def _ Nat.prime_two]

/-! ### Step 4: the estimates at one point -/

section Point

open LocalHeight

variable {z : FinPlace ℚ} (hz : z.resPrime.val = 2)
include hz

/-- (a) The coordinate `x = 2^(k+1)` at the place 2. -/
lemma lam_two_eq (mH : HeightMetric (Hb E)) (n : ℕ) :
    lam mH (sP E (twoP E)) (Pseq E n) (.fin z) =
      lam mH (sP E none) (Pseq E n) (.fin z) +
        (padicValNat 2 (pairOf E n).2 + 1) * Real.log 2 := by
  have ha := eval_sP_none_ne E n
  have hpos : 0 < z.abv ((Pseq E n).eval (sP E none)) := z.abv.pos ha
  have h2 : z.abv ((2 : ℚ) ^ (padicValNat 2 (pairOf E n).2 + 1)) =
      (1 / 2) ^ (padicValNat 2 (pairOf E n).2 + 1) := by rw [map_pow, abv_two hz]
  have h2pos : (0 : ℝ) < (1 / 2) ^ (padicValNat 2 (pairOf E n).2 + 1) := by positivity
  unfold lam
  rw [eval_sP E n (twoP E), vY_two]
  change _ - Real.log (z.abv _) = _ - Real.log (z.abv _) + _
  rw [map_mul, h2, Real.log_mul hpos.ne' h2pos.ne', Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

/-- (e) The local height of `s_∞` at 2 is at most the log of the non-free primes. -/
lemma lam_inf_le (mH : HeightMetric (Hb E)) {n : ℕ} {DH : ℝ}
    (hDH : mH.price (Pseq E n) (.fin z) -
      Real.log ((Place.fin z).abvMax (fun j => (Pseq E n).eval (sP E j))) ≤ DH) :
    lam mH (sP E none) (Pseq E n) (.fin z) ≤ DH + Real.log (Rnf E (pairOf E n)) := by
  have ha := eval_sP_none_ne E n
  have hpos : 0 < (Place.fin z).abv ((Pseq E n).eval (sP E none)) := (Place.fin z).abv.pos ha
  have hR := one_le_Rnf (pairOf_mem E n)
  have hR0 : 0 < Rnf E (pairOf E n) := by linarith
  have hmax_le : (Place.fin z).abvMax (fun j => (Pseq E n).eval (sP E j)) ≤
      (Place.fin z).abv ((Pseq E n).eval (sP E none)) * Rnf E (pairOf E n) := by
    refine Place.abvMax_le (Place.fin z) (mul_nonneg hpos.le hR0.le) fun j => ?_
    rw [eval_sP, map_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    rw [Place.abv_fin]
    cases j with
    | none => simpa [vY] using hR
    | some c => exact abv_val_le hz (pairOf_mem E n) c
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
/-- **Proximity.** Linear proximity: `h_E(P_n) ≥ c log(m + n)` eventually. -/
theorem proximity (hs : HeightSpec) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * Lseq E n ≤ (heights E hs).h (boundaryLine (bdE E)) n := by
  classical
  let S := hs.toCenterSpec
  let π := (mdl E).π
  obtain ⟨⟨z, hz⟩⟩ := (inferInstance : Nonempty (PPlace ℚ 2))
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
  obtain ⟨cR, hcR⟩ := log_Rnf_small E
  have hK : K ≠ 0 := by
    obtain ⟨mn, hmn⟩ := E.inf.nonempty
    have hP := E.sub hmn
    have h2 : 2 ∈ (mn.1 * mn.2).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_of_dvd_right (even_iff_two_dvd.mp hP.2.1) _,
        mul_ne_zero (m0_of hP) hP.2.2.1⟩
    have := Finset.card_pos.mpr ⟨2, h2⟩
    have := hP.2.2.2.2.2
    omega
  set T : ℝ := (((6 * K) ^ (3 * K + 1) : ℕ) : ℝ) with hTdef
  have hT : 1 ≤ T := by
    have : 1 ≤ (6 * K) ^ (3 * K + 1) := Nat.one_le_pow _ _ (by omega)
    rw [hTdef]; exact_mod_cast this
  set v₂ : Place ℚ := .fin z
  set β := v₂.base
  set w := v₂.weight
  have hw : 0 < w := v₂.weight_pos
  have hb' : (0 : ℝ) ≤ b' := by positivity
  set ε : ℝ := 1 / (2 * T * (b' + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hbe : (b' : ℝ) * ε ≤ 1 / (2 * T) := by
    rw [hεdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K1 : ℝ := C12 β + CU β + (b' + 1) * (C3 β + CU' β) + b' * (DH β + cR)
  refine ⟨w / (4 * T * (b' + 1)), by positivity, ?_⟩
  filter_upwards [hcR ε hε, (Lseq_tendsto E).eventually_ge_atTop
    (4 * T * (b' + 1) * (w * K1 / (b' + 1) - w * CE β + (∑ᶠ x, CE x) + CA) / w)]
    with n hRn hLn
  set P := Pseq E n
  have ha : P.eval (sP E none) ≠ 0 := eval_sP_none_ne E n
  have hD0 : P.eval (σD E) ≠ 0 := eval_ne_zero_of_isUnit P (isUnit_σD E n)
  have hE0 : P.eval (σE E) ≠ 0 := eval_ne_zero_of_isUnit P (isUnit_σE E n)
  have hDE0 : P.eval (σD E * σE E) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hD0 hE0
  have h20 : P.eval (sP E (twoP E)) ≠ 0 := by
    rw [eval_sP, vY_two]; exact mul_ne_zero ha (by positivity)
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
  -- (b) `s_2 · u = (σ_D σ_E)^(b'+1)`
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
  -- (c) `σ_D · u' = s_∞`
  have e_c : lam mD (σD E) P v₂ + lam mU' u' P v₂ ≤ lam mH (sP E none) P v₂ + C3 β := by
    have h1 : lam M3 (σD E * u') P v₂ = lam mD (σD E) P v₂ + lam mU' u' P v₂ := by
      rw [lam_cast, lam_mul _ _ _ _ P v₂ hD0 hu'0]
    have h4 := (abs_le.mp (hC3 P v₂)).2
    rw [← h1, hue']
    unfold lam
    linarith
  -- the arithmetic input
  have hP := E.sub (pairOf_mem E n)
  have g1 := TwoAdic.log_sum_lt hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2
  have hL0 : 0 ≤ Lseq E n := Real.log_natCast_nonneg _
  have g3 : Lseq E n / T ≤ (padicValNat 2 (pairOf E n).2 + 1) * Real.log 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : Lseq E n = Real.log ((pairOf E n).1 + (pairOf E n).2 : ℝ) := by
      simp [Lseq]
    rw [this, hTdef]
    push_cast at g1 ⊢
    nlinarith
  have h2 := combine (lam_two_eq E hz mH n) e_b e_c (hCU P v₂ hu0) (hCU' P v₂ hu'0)
    (lam_inf_le E hz mH (hDH P v₂)) hRn g3 hb' hbe hT hL0
  have hh := lam_le_height mA (σE E) CE P hE0 (fun v => hCE P v hE0) v₂
  have hwh := (abs_le.mp (hA P)).1
  rw [heights_h]
  exact combine_height h2 hw hT hb' hh (by linarith) hLn

/-! ### The conditional theorem, with the size and proximity inputs discharged -/

/-- **The one remaining height input, the counting term**: a reduction model whose counting term on
`D ∪ E` is `o(L)` along the sequence. -/
def CountingInput (_hs : HeightSpec) : Prop :=
  ∃ M : ReductionModel (mdl E).π,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M.count (bdD E ∪ bdE E) (Pseq E n) ≤ ε * Lseq E n

lemma heightInputs34_of_counting (hs : HeightSpec) (h : CountingInput E hs) :
    HeightInputs34 E hs := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨c, hc, hp⟩ := proximity E hs
  exact ⟨M, c, hc, hM, hp⟩

/-- **Finiteness, conditional on the counting term only** (with OpenAI's `HeightSpec` and `ClosedPointTruncatedBound`). -/
theorem finite_of_counting (hs : HeightSpec) (hv : ClosedPointTruncatedBound)
    (hin : ∀ E : Extracted K, CountingInput E hs) : (Pairs K).Finite :=
  finite_of_heightInputs34 hs hv fun E => heightInputs34_of_counting E hs (hin E)

end AmicableBoundedOmega.OppositeParity
