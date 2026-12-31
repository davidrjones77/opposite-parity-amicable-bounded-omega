import AmicableBoundedOmega.MarkedChart.Prime.Rigid
import AmicableBoundedOmega.MarkedChart.Counting
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# The size, proximity and counting hypotheses for a marked chart

Along an extracted family of marked triples assume (`Decay`):
* `ℓ = v_q(n) → ∞` (finitely many triples with `ℓ ≤ B`, for each `B`);
* `j log q = o(L)` with `j = v_q(m)`, `L = log(m + n)`;
* `ε L ≤ ℓ log q` for a fixed `ε > 0`.
Then the chart satisfies `SizeHyp` (coordinates are `N` or `1/N` with `N ≤ (m+n)^3`),
`ProxHyp` at the place `q` (which varies with the triple) and `CountHyp` with
`N = q (q - 1) ∏ p (p - 1)` over the non-free slots.
-/

open ArithmeticFunction Finset MvPolynomial Filter
open scoped ArithmeticFunction.sigma NumberField

set_option autoImplicit false

namespace AmicableBoundedOmega.MarkedPrimeChart

open ArcSection MarkedChart OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
  OAI.NumberTheory.Vojta.Geometry

variable {K : ℕ} (E : Extracted K)

/-- The size `log(m + n)` of a triple. -/
noncomputable def Lt (τ : ℕ × ℕ × ℕ) : ℝ := Real.log ((τ.1 + τ.2.1 : ℕ) : ℝ)

/-- **Decay along the family.** -/
structure Decay : Prop where
  hl : ∀ B : ℕ, {τ ∈ E.S | lOf τ ≤ B}.Finite
  hj : ∀ η : ℝ, 0 < η → {τ ∈ E.S | η * Lt τ ≤ jOf τ * Real.log (qOf τ)}.Finite
  hε : ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ E.S, ε * Lt τ ≤ lOf τ * Real.log (qOf τ)

/-! ### Points and triples -/

lemma point_val {t : Ring (chart E) →+* ℚ} (ht : t ∈ points (chart E)) (c : Idx E) :
    t (MarkedChart.coord (chart E) c) = val E (triOf E t) c.1 := by
  have h := congrArg (fun g : MvPolynomial (Idx E) ℚ →+* ℚ => g (X c)) (triOf_spec E ht).2
  simp only [ev_X] at h
  exact h

lemma point_L {t : Ring (chart E) →+* ℚ} : (chart E).L t = Lt (triOf E t) := rfl

lemma finite_points {P : ℕ × ℕ × ℕ → Prop} (h : {τ ∈ E.S | P τ}.Finite) :
    {t ∈ points (chart E) | P (triOf E t)}.Finite := by
  apply Set.Finite.of_finite_image _ ((triOf_injOn E).mono fun t ht => ht.1)
  refine h.subset ?_
  rintro _ ⟨t, ⟨ht, hP⟩, rfl⟩
  exact ⟨(triOf_spec E ht).1, hP⟩

lemma Lt_nonneg (τ : ℕ × ℕ × ℕ) : 0 ≤ Lt τ := Real.log_natCast_nonneg _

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
lemma q_dvd_n {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : qOf τ ∣ τ.2.1 :=
  (Nat.Prime.dvd_iff_one_le_factorization (q_prime hτ) (E.sub hτ).2.1).mpr
    (lt_of_le_of_lt (Nat.zero_le _) (j_lt_l hτ))

variable {E} in
lemma exists_nat_val {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) (c : Coord E.r) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ (τ.1 + τ.2.1) ^ 3 ∧ (val E τ c = N ∨ val E τ c = (N : ℚ)⁻¹) := by
  have h := E.sub hτ
  have hm0 : τ.1 ≠ 0 := h.1
  have hn0 : τ.2.1 ≠ 0 := h.2.1
  have hc := E.card τ hτ
  have hq := q_prime hτ
  set S := τ.1 + τ.2.1
  have hmS : τ.1 ≤ S := Nat.le_add_right _ _
  have hnS : τ.2.1 ≤ S := Nat.le_add_left _ _
  have hS1 : 1 ≤ S := by omega
  have hmn2 : τ.1 * τ.2.1 ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul hmS hnS
  have hS23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hqS : qOf τ ≤ S := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (q_dvd_n hτ)).trans hnS
  have hS3 : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hp (i : Fin E.r) : slot E.r τ i ≤ τ.1 * τ.2.1 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hm0 hn0))
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (slot_mem hc i)))
  have hp1 (i : Fin E.r) : 2 ≤ slot E.r τ i := (slot_prime hc i).two_le
  have hpm (i : Fin E.r) : slot E.r τ i ^ (expm E.r τ i + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : slot E.r τ i ^ expm E.r τ i ≤ τ.1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd _ _)
    calc _ ≤ τ.1 * (τ.1 * τ.2.1) := Nat.mul_le_mul h1 (hp i)
      _ ≤ S * S ^ 2 := Nat.mul_le_mul hmS hmn2
      _ = S ^ 3 := by ring
  have hpn (i : Fin E.r) : slot E.r τ i ^ (expn E.r τ i + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : slot E.r τ i ^ expn E.r τ i ≤ τ.2.1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd _ _)
    calc _ ≤ τ.2.1 * (τ.1 * τ.2.1) := Nat.mul_le_mul h1 (hp i)
      _ ≤ S * S ^ 2 := Nat.mul_le_mul hnS hmn2
      _ = S ^ 3 := by ring
  have hqj : qOf τ ^ (jOf τ + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : qOf τ ^ jOf τ ≤ τ.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd _ _)
    calc _ ≤ τ.1 * S := Nat.mul_le_mul h1 hqS
      _ ≤ S * S := Nat.mul_le_mul_right _ hmS
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 3 := hS23
  have hql : qOf τ ^ (lOf τ + 1) ≤ S ^ 3 := by
    rw [pow_succ]
    have h1 : qOf τ ^ lOf τ ≤ τ.2.1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd _ _)
    calc _ ≤ τ.2.1 * S := Nat.mul_le_mul h1 hqS
      _ ≤ S * S := Nat.mul_le_mul_right _ hnS
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 3 := hS23
  have hpow (a e : ℕ) (ha : 2 ≤ a) : 1 ≤ a ^ e := Nat.one_le_pow _ _ (by omega)
  have hq2 := hq.two_le
  cases c with
  | one => exact ⟨1, le_rfl, Nat.one_le_pow _ _ hS1, Or.inl (by simp [val])⟩
  | two => exact ⟨_, hpow _ _ hq2, hql, Or.inl (by simp [val])⟩
  | mq => exact ⟨_, by omega, hqS.trans hS3, Or.inl (by simp [val])⟩
  | mqi => exact ⟨_, by omega, hqS.trans hS3, Or.inr (by simp [val])⟩
  | mq1 =>
    refine ⟨qOf τ - 1, by omega, (Nat.sub_le _ _).trans (hqS.trans hS3), Or.inl ?_⟩
    rw [Nat.cast_sub (by omega)]; simp [val]
  | mq1i =>
    refine ⟨qOf τ - 1, by omega, (Nat.sub_le _ _).trans (hqS.trans hS3), Or.inr ?_⟩
    rw [Nat.cast_sub (by omega)]; simp [val]
  | mj => exact ⟨_, hpow _ _ hq2, hqj, Or.inl (by simp [val])⟩
  | mji => exact ⟨_, hpow _ _ hq2, hqj, Or.inr (by simp [val])⟩
  | free i =>
    exact ⟨_, by have := hp1 i; omega, (hp i).trans (hmn2.trans hS23),
      Or.inl (by simp [val])⟩
  | pp i =>
    exact ⟨_, by have := hp1 i; omega, (hp i).trans (hmn2.trans hS23),
      Or.inl (by simp [val])⟩
  | ppi i =>
    exact ⟨_, by have := hp1 i; omega, (hp i).trans (hmn2.trans hS23),
      Or.inr (by simp [val])⟩
  | zm i => exact ⟨_, hpow _ _ (hp1 i), hpm i, Or.inl (by simp [val])⟩
  | zmi i => exact ⟨_, hpow _ _ (hp1 i), hpm i, Or.inr (by simp [val])⟩
  | zn i => exact ⟨_, hpow _ _ (hp1 i), hpn i, Or.inl (by simp [val])⟩
  | zni i => exact ⟨_, hpow _ _ (hp1 i), hpn i, Or.inr (by simp [val])⟩
  | qq i =>
    refine ⟨slot E.r τ i - 1, by have := hp1 i; omega,
      (Nat.sub_le _ _).trans ((hp i).trans (hmn2.trans hS23)), Or.inl ?_⟩
    rw [Nat.cast_sub (by have := hp1 i; omega)]; simp [val]
  | qqi i =>
    refine ⟨slot E.r τ i - 1, by have := hp1 i; omega,
      (Nat.sub_le _ _).trans ((hp i).trans (hmn2.trans hS23)), Or.inr ?_⟩
    rw [Nat.cast_sub (by have := hp1 i; omega)]; simp [val]

/-- **The size hypothesis.** -/
theorem sizeHyp : SizeHyp (chart E) 3 := by
  refine ⟨by norm_num, fun t ht => ⟨Lt_nonneg _, fun c => ?_⟩⟩
  rw [point_val E ht c, point_L]
  obtain ⟨N, h1, hN, h | h⟩ := exists_nat_val (triOf_spec E ht).1 c.1 <;>
  · rw [h]
    try rw [height_inv]
    exact height_nat_le h1 hN

/-! ### Absolute values at a finite place of `ℚ` -/

lemma abv_res (w : FinPlace ℚ) : w.abv (w.resPrime.val : ℚ) = (w.resPrime.val : ℝ)⁻¹ := by
  have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  exact PPlace.abv_p (K := ℚ) (p := w.resPrime.val) ⟨w, rfl⟩

lemma abv_coprime (w : FinPlace ℚ) {n : ℕ} (h : ¬ w.resPrime.val ∣ n) : w.abv (n : ℚ) = 1 := by
  have := (w.abv_eq_one_iff (n : 𝓞 ℚ)).mpr (by rw [FinPlace.natCast_mem]; exact h)
  simpa using this

lemma abv_nat_le (w : FinPlace ℚ) (n : ℕ) : w.abv (n : ℚ) ≤ 1 := by
  simpa using w.abv_le_one (n : 𝓞 ℚ)

lemma abv_nat_ge (w : FinPlace ℚ) {n : ℕ} (hn : n ≠ 0) : (n : ℝ)⁻¹ ≤ w.abv (n : ℚ) := by
  have hp := w.resPrime.property
  obtain ⟨a, o, ho, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _ hp.ne_one
  push_cast
  rw [map_mul, map_pow, abv_res, abv_coprime w ho, mul_one]
  have h2 : (1 : ℝ) ≤ (o : ℝ) := by
    have : o ≠ 0 := by rintro rfl; exact hn (by simp)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hp0 : (0 : ℝ) < (w.resPrime.val : ℝ) := by exact_mod_cast hp.pos
  rw [mul_inv, inv_pow]
  calc ((w.resPrime.val : ℝ) ^ a)⁻¹ * (o : ℝ)⁻¹ ≤ ((w.resPrime.val : ℝ) ^ a)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h2) (by positivity)
    _ = _ := mul_one _

lemma abv_inv_le (w : FinPlace ℚ) {n : ℕ} (hn : n ≠ 0) : w.abv ((n : ℚ)⁻¹) ≤ n := by
  rw [map_inv₀]
  have h0 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have := abv_nat_ge w hn
  calc (w.abv (n : ℚ))⁻¹ ≤ ((n : ℝ)⁻¹)⁻¹ := inv_anti₀ h0 this
    _ = n := inv_inv _

lemma abv_inv_coprime (w : FinPlace ℚ) {n : ℕ} (h : ¬ w.resPrime.val ∣ n) :
    w.abv ((n : ℚ)⁻¹) = 1 := by
  rw [map_inv₀, abv_coprime w h, inv_one]

/-- A place over `p` (junk for non-primes). -/
noncomputable def placeOf (p : ℕ) : FinPlace ℚ :=
  if h : p.Prime then (haveI := Fact.mk h; (Classical.arbitrary (PPlace ℚ p)).val)
  else (haveI := Fact.mk Nat.prime_two; (Classical.arbitrary (PPlace ℚ 2)).val)

lemma placeOf_res {p : ℕ} (h : p.Prime) : (placeOf p).resPrime.val = p := by
  have := Fact.mk h
  rw [placeOf, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.arbitrary (PPlace ℚ p)).property

/-! ### The non-free primes are `exp(o(L))` -/

variable {E} in
lemma pow_le_S {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) {p e : ℕ} (h : p ^ e ∣ τ.1 ∨ p ^ e ∣ τ.2.1)
    (hp : 2 ≤ p) : (e : ℝ) * Real.log p ≤ Lt τ := by
  have hP := E.sub hτ
  have hm0 : τ.1 ≠ 0 := hP.1
  have hn0 : τ.2.1 ≠ 0 := hP.2.1
  have hle : p ^ e ≤ τ.1 + τ.2.1 := by
    rcases h with h | h
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h).trans (Nat.le_add_right _ _)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h).trans (Nat.le_add_left _ _)
  rw [← Real.log_pow, Lt]
  have h0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have : (0 : ℝ) < (p : ℝ) ^ e := pow_pos h0 e
  exact Real.log_le_log this (by exact_mod_cast hle)

lemma finite_of_injOn {f : ℕ × ℕ × ℕ → ℕ} (hf : Set.InjOn f E.S) (B : ℕ) :
    {τ ∈ E.S | f τ ≤ B}.Finite := by
  apply Set.Finite.of_finite_image _ (hf.mono fun _ h => h.1)
  exact (Set.finite_Iic B).subset (by rintro _ ⟨τ, hτ, rfl⟩; exact hτ.2)

lemma log_slot_small (i : Fin E.r) (hi : i ∉ E.s) : ∃ c : ℝ, 0 ≤ c ∧ ∀ η : ℝ, 0 < η →
    {τ ∈ E.S | η * Lt τ + c < Real.log (slot E.r τ i)}.Finite := by
  have hexp (f : ℕ × ℕ × ℕ → ℕ) (hf : Set.InjOn f E.S)
      (hdvd : ∀ τ ∈ E.S, slot E.r τ i ^ f τ ∣ τ.1 ∨ slot E.r τ i ^ f τ ∣ τ.2.1) :
      ∀ η : ℝ, 0 < η → {τ ∈ E.S | η * Lt τ + 0 < Real.log (slot E.r τ i)}.Finite := by
    intro η hη
    refine (finite_of_injOn E hf ⌈η⁻¹⌉₊).subset ?_
    rintro τ ⟨hτ, hbad⟩
    refine ⟨hτ, ?_⟩
    by_contra hB
    push Not at hB
    have hp := slot_prime (E.card τ hτ) i
    have hL := pow_le_S hτ (hdvd τ hτ) hp.two_le
    have hlp : 0 ≤ Real.log (slot E.r τ i) := Real.log_natCast_nonneg _
    have he : η⁻¹ ≤ (f τ : ℝ) := by
      have h1 := Nat.le_ceil η⁻¹
      have h2 : ((⌈η⁻¹⌉₊ : ℕ) : ℝ) < f τ := by exact_mod_cast hB
      linarith
    have h1 : 1 ≤ η * f τ := by
      rw [← mul_inv_cancel₀ hη.ne']; exact mul_le_mul_of_nonneg_left he hη.le
    nlinarith
  rcases E.rest i hi with ⟨c₀, hc₀⟩ | hm | hn
  · refine ⟨Real.log c₀, Real.log_natCast_nonneg _, fun η hη => ?_⟩
    convert Set.finite_empty
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hτ
    rw [hc₀ τ hτ]
    nlinarith [Lt_nonneg τ]
  · exact ⟨0, le_rfl, hexp _ hm fun τ _ => Or.inl (Nat.ordProj_dvd _ _)⟩
  · exact ⟨0, le_rfl, hexp _ hn fun τ _ => Or.inr (Nat.ordProj_dvd _ _)⟩

/-! ### The weight `q^{j+1} ∏ p` over the non-free slots -/

/-- The non-free slots. -/
abbrev ns : Finset (Fin E.r) := Finset.univ.filter (· ∉ E.s)

/-- `W = q^{j+1} ∏_{i ∉ s} p_i`. -/
noncomputable def Wn (τ : ℕ × ℕ × ℕ) : ℕ := qOf τ ^ (jOf τ + 1) * ∏ i ∈ ns E, slot E.r τ i

variable {E} in
lemma one_le_Wn {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : 1 ≤ Wn E τ := by
  have hq := (q_prime hτ).pos
  have hp (i : Fin E.r) : 0 < slot E.r τ i := (slot_prime (E.card τ hτ) i).pos
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.mul_pos (Nat.pow_pos hq) (Finset.prod_pos fun i _ => hp i)))

variable {E} in
lemma log_Wn {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : Real.log (Wn E τ : ℝ) =
    (jOf τ + 1) * Real.log (qOf τ) + ∑ i ∈ ns E, Real.log (slot E.r τ i) := by
  have hq : (qOf τ : ℝ) ≠ 0 := by exact_mod_cast (q_prime hτ).ne_zero
  have hp (i : Fin E.r) : (slot E.r τ i : ℝ) ≠ 0 := by
    exact_mod_cast (slot_prime (E.card τ hτ) i).ne_zero
  simp only [Wn]
  push_cast
  rw [Real.log_mul (pow_ne_zero _ hq) (Finset.prod_ne_zero_iff.mpr fun i _ => hp i),
    Real.log_pow, Real.log_prod fun i _ => hp i]
  push_cast; ring

theorem Wn_small (D : Decay E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η →
    {τ ∈ E.S | η * Lt τ + C < Real.log (Wn E τ)}.Finite := by
  choose! c hc0 hc using log_slot_small E
  refine ⟨∑ i ∈ ns E, c i, Finset.sum_nonneg fun i hi => hc0 i (by simpa using hi),
    fun η hη => ?_⟩
  set k : ℝ := ((ns E).card : ℝ) + 2
  have hk : 0 < k := by positivity
  set η' := η / k
  have hη' : 0 < η' := div_pos hη hk
  have hfin : ({τ ∈ E.S | η' * Lt τ ≤ jOf τ * Real.log (qOf τ)} ∪
      {τ ∈ E.S | lOf τ ≤ ⌈η'⁻¹⌉₊} ∪
      ⋃ i ∈ ns E, {τ ∈ E.S | η' * Lt τ + c i < Real.log (slot E.r τ i)}).Finite :=
    ((D.hj η' hη').union (D.hl _)).union
      (Set.Finite.biUnion (ns E).finite_toSet fun i hi => hc i (by simpa using hi) η' hη')
  refine hfin.subset ?_
  rintro τ ⟨hτ, hbad⟩
  by_contra hout
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_and, not_le,
    not_exists, not_lt] at hout
  obtain ⟨⟨hj, hl⟩, hs⟩ := hout
  have hj := hj hτ
  have hl := hl hτ
  have hq := q_prime hτ
  have hlq : 0 ≤ Real.log (qOf τ) := Real.log_natCast_nonneg _
  have hL := pow_le_S hτ (Or.inr (Nat.ordProj_dvd τ.2.1 (qOf τ))) hq.two_le
  have hlog_q : Real.log (qOf τ) ≤ η' * Lt τ := by
    have he : η'⁻¹ ≤ (lOf τ : ℝ) := by
      have h1 := Nat.le_ceil η'⁻¹
      have h2 : ((⌈η'⁻¹⌉₊ : ℕ) : ℝ) < lOf τ := by exact_mod_cast hl
      linarith
    have h1 : 1 ≤ η' * lOf τ := by
      rw [← mul_inv_cancel₀ hη'.ne']; exact mul_le_mul_of_nonneg_left he hη'.le
    have : (lOf τ : ℝ) * Real.log (qOf τ) ≤ Lt τ := hL
    nlinarith
  have hsum : ∑ i ∈ ns E, Real.log (slot E.r τ i) ≤ ∑ i ∈ ns E, (η' * Lt τ + c i) :=
    Finset.sum_le_sum fun i hi => hs i hi hτ
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [log_Wn hτ] at hbad
  have hkη : k * η' = η := by simp only [η']; field_simp
  have : (jOf τ + 1 : ℝ) * Real.log (qOf τ) = jOf τ * Real.log (qOf τ) + Real.log (qOf τ) := by
    ring
  rw [this] at hbad
  have : η * Lt τ = ((ns E).card : ℝ) * (η' * Lt τ) + η' * Lt τ + η' * Lt τ := by
    rw [← hkη]; simp only [k]; ring
  linarith

/-! ### Proximity at the marked prime -/

variable {E} in
lemma placeOf_q {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : (placeOf (qOf τ)).resPrime.val = qOf τ :=
  placeOf_res (q_prime hτ)

variable {E} in
lemma abv_q_pow {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) (e : ℕ) :
    (placeOf (qOf τ)).abv ((qOf τ : ℚ) ^ e) = ((qOf τ : ℝ)⁻¹) ^ e := by
  have h := abv_res (placeOf (qOf τ))
  rw [placeOf_q hτ] at h
  rw [map_pow, h]

variable {E} in
lemma not_q_dvd_slot_pow {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) (i : Fin E.r) (e : ℕ) :
    ¬ qOf τ ∣ slot E.r τ i ^ e := by
  intro h
  have hq := q_prime hτ
  have hp := slot_prime (E.card τ hτ) i
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  exact slot_ne_q (E.card τ hτ) i this.symm

variable {E} in
lemma le_Wn_q {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : qOf τ ^ (jOf τ + 1) ≤ Wn E τ := by
  have hp (i : Fin E.r) : 0 < slot E.r τ i := (slot_prime (E.card τ hτ) i).pos
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => hp i)

variable {E} in
lemma le_Wn_slot {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) {i : Fin E.r} (hi : i ∉ E.s) :
    slot E.r τ i ≤ Wn E τ := by
  have hq := (q_prime hτ).pos
  have hp (i : Fin E.r) : 1 ≤ slot E.r τ i := (slot_prime (E.card τ hτ) i).one_lt.le
  calc slot E.r τ i ≤ ∏ i ∈ ns E, slot E.r τ i :=
        Finset.single_le_prod (fun i _ => hp i) (by simpa using hi)
    _ ≤ Wn E τ := Nat.le_mul_of_pos_left _ (Nat.pow_pos hq)

variable {E} in
lemma abv_val_le {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) (c : Idx E) :
    (placeOf (qOf τ)).abv (val E τ c.1) ≤ Wn E τ := by
  set w := placeOf (qOf τ)
  have hw : w.resPrime.val = qOf τ := placeOf_q hτ
  have hW : (1 : ℝ) ≤ Wn E τ := by exact_mod_cast one_le_Wn hτ
  have hq := q_prime hτ
  have hc := E.card τ hτ
  have hint {N : ℕ} (e : val E τ c.1 = N) : w.abv (val E τ c.1) ≤ Wn E τ := by
    rw [e]; exact (abv_nat_le w N).trans hW
  have hcop {N : ℕ} (hN : ¬ qOf τ ∣ N) (e : val E τ c.1 = (N : ℚ)⁻¹) :
      w.abv (val E τ c.1) ≤ Wn E τ := by
    rw [e, abv_inv_coprime w (by rwa [hw])]; exact hW
  have hle {N : ℕ} (hN : N ≠ 0) (hNW : N ≤ Wn E τ) (e : val E τ c.1 = (N : ℚ)⁻¹) :
      w.abv (val E τ c.1) ≤ Wn E τ := by
    rw [e]; exact (abv_inv_le w hN).trans (by exact_mod_cast hNW)
  have hqW : qOf τ ≤ Wn E τ :=
    (Nat.le_self_pow (by omega) _).trans (le_Wn_q hτ)
  obtain ⟨c, hv⟩ := c
  have hge (i : Fin E.r) : 2 ≤ slot E.r τ i := (slot_prime hc i).two_le
  cases c with
  | one => exact hint (N := 1) (by simp [val])
  | two => exact hint (N := qOf τ ^ (lOf τ + 1)) (by simp [val])
  | mq => exact hint (N := qOf τ) (by simp [val])
  | mq1 => exact hint (N := qOf τ - 1) (by simp only [val]; rw [Nat.cast_sub hq.one_le]; simp)
  | mj => exact hint (N := qOf τ ^ (jOf τ + 1)) (by simp [val])
  | free i => exact hint (N := slot E.r τ i) rfl
  | pp i => exact hint (N := slot E.r τ i) rfl
  | zm i => exact hint (N := slot E.r τ i ^ (expm E.r τ i + 1)) (by simp [val])
  | zn i => exact hint (N := slot E.r τ i ^ (expn E.r τ i + 1)) (by simp [val])
  | qq i =>
    exact hint (N := slot E.r τ i - 1)
      (by simp only [val]; rw [Nat.cast_sub (by have := hge i; omega)]; simp)
  | mqi => exact hle hq.ne_zero hqW (by simp [val])
  | mji => exact hle (pow_ne_zero _ hq.ne_zero) (le_Wn_q hτ) (by simp [val])
  | mq1i =>
    refine hcop (N := qOf τ - 1) (fun h => ?_)
      (by simp only [val]; rw [Nat.cast_sub hq.one_le]; simp)
    have := Nat.le_of_dvd (by have := hq.two_le; omega) h
    have := hq.two_le
    omega
  | zmi i => exact hcop (not_q_dvd_slot_pow hτ i (expm E.r τ i + 1)) (by simp [val])
  | zni i => exact hcop (not_q_dvd_slot_pow hτ i (expn E.r τ i + 1)) (by simp [val])
  | ppi i => exact hcop (by simpa using not_q_dvd_slot_pow hτ i 1) (by simp [val])
  | qqi i =>
    exact hle (show slot E.r τ i - 1 ≠ 0 by have := hge i; omega)
      ((Nat.sub_le _ _).trans (le_Wn_slot hτ hv))
      (by simp only [val]; rw [Nat.cast_sub (by have := hge i; omega)]; simp)

/-- **The proximity hypothesis** at the marked prime. -/
noncomputable def proxHyp (D : Decay E) : ProxHyp (chart E) where
  place t := placeOf (qOf (triOf E t))
  T := max 1 D.hε.choose⁻¹
  one_le_T := le_max_left _ _
  L_nonneg t _ := Lt_nonneg _
  marked t ht := by
    have hτ := (triOf_spec E ht).1
    obtain ⟨hε0, hε⟩ := D.hε.choose_spec
    set ε := D.hε.choose
    have hv := point_val E ht (MarkedChart.twoIdx (chart E))
    rw [hv, point_L]
    change Lt _ / _ ≤ -Real.log ((placeOf (qOf (triOf E t))).abv ((qOf (triOf E t) : ℚ) ^
      (lOf (triOf E t) + 1)))
    rw [abv_q_pow hτ, Real.log_pow, Real.log_inv]
    have hL := Lt_nonneg (triOf E t)
    have h1 : Lt (triOf E t) / max 1 ε⁻¹ ≤ Lt (triOf E t) / ε⁻¹ :=
      div_le_div_of_nonneg_left hL (inv_pos.mpr hε0) (le_max_right _ _)
    rw [div_inv_eq_mul] at h1
    have h2 := hε _ hτ
    have hlq : 0 ≤ Real.log (qOf (triOf E t)) := Real.log_natCast_nonneg _
    push_cast
    nlinarith
  cR := (Wn_small E D).choose
  cR_nonneg := (Wn_small E D).choose_spec.1
  small ε hε := by
    obtain ⟨hC0, hC⟩ := (Wn_small E D).choose_spec
    refine (finite_points E (hC ε hε)).subset ?_
    rintro t ⟨ht, c, hc⟩
    have hτ := (triOf_spec E ht).1
    refine ⟨ht, ?_⟩
    rw [point_val E ht c, point_L] at hc
    have hpos : 0 < (placeOf (qOf (triOf E t))).abv (val E (triOf E t) c.1) :=
      (placeOf _).abv.pos (val_ne_zero hτ c.1)
    exact hc.trans_le (Real.log_le_log hpos (abv_val_le hτ c))

/-! ### Counting -/

/-- `N = q (q − 1) ∏_{i ∉ s} p_i (p_i − 1)`. -/
noncomputable def Nq (τ : ℕ × ℕ × ℕ) : ℕ :=
  qOf τ * (qOf τ - 1) * ∏ i ∈ ns E, (slot E.r τ i * (slot E.r τ i - 1))

lemma dvd_Nq_slot {τ : ℕ × ℕ × ℕ} {i : Fin E.r} (hi : i ∉ E.s) :
    slot E.r τ i * (slot E.r τ i - 1) ∣ Nq E τ :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (by simpa using hi)) _

lemma q_dvd_Nq (τ : ℕ × ℕ × ℕ) : qOf τ ∣ Nq E τ :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma q1_dvd_Nq (τ : ℕ × ℕ × ℕ) : qOf τ - 1 ∣ Nq E τ :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

variable {E} in
lemma Nq_pos {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) : 0 < Nq E τ := by
  have hq := (q_prime hτ).two_le
  have hp (i : Fin E.r) : 2 ≤ slot E.r τ i := (slot_prime (E.card τ hτ) i).two_le
  refine Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Finset.prod_pos fun i _ => ?_)
  have := hp i
  exact Nat.mul_pos (by omega) (by omega)

variable {E} in
lemma Nq_le (τ : ℕ × ℕ × ℕ) : Nq E τ ≤ Wn E τ ^ 2 := by
  have hqW : qOf τ * ∏ i ∈ ns E, slot E.r τ i ≤ Wn E τ :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  calc Nq E τ ≤ qOf τ * qOf τ * ∏ i ∈ ns E, (slot E.r τ i * slot E.r τ i) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          (Finset.prod_le_prod fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (qOf τ * ∏ i ∈ ns E, slot E.r τ i) ^ 2 := by rw [Finset.prod_mul_distrib]; ring
    _ ≤ Wn E τ ^ 2 := Nat.pow_le_pow_left hqW 2

lemma abv_lt_one_dvd (w : FinPlace ℚ) {N : ℕ} (h : w.abv (N : ℚ) < 1) :
    w.resPrime.val ∣ N := by
  by_contra hn
  rw [abv_coprime w hn] at h
  exact lt_irrefl _ h

lemma one_le_abv_inv (w : FinPlace ℚ) {N : ℕ} (hN : N ≠ 0) : 1 ≤ w.abv ((N : ℚ)⁻¹) := by
  rw [map_inv₀]
  have h0 : 0 < w.abv (N : ℚ) := w.abv.pos (by exact_mod_cast hN)
  exact (one_le_inv₀ h0).mpr (abv_nat_le w N)

variable {E} in
lemma dvd_Nq_of_lt (w : FinPlace ℚ) {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ E.S) (c : Idx E)
    (h : w.abv ((val E τ c.1)⁻¹) < 1) : w.resPrime.val ∣ Nq E τ := by
  have hc := E.card τ hτ
  have hp := w.resPrime.property
  have hq := q_prime hτ
  obtain ⟨c, hv⟩ := c
  have hne (i : Fin E.r) : slot E.r τ i ≠ 0 := (slot_prime hc i).ne_zero
  have hge (i : Fin E.r) : 2 ≤ slot E.r τ i := (slot_prime hc i).two_le
  have hcontra {N : ℕ} (hN : N ≠ 0) (e : val E τ c = N) : False := by
    rw [e] at h; exact absurd (one_le_abv_inv w hN) (not_le.mpr h)
  have hinv {N : ℕ} (e : val E τ c = (N : ℚ)⁻¹) (hN : N ∣ Nq E τ ∨
      (∃ M, N = M ^ 2 ∧ False)) : w.resPrime.val ∣ Nq E τ := by
    rcases hN with hN | ⟨_, _, hf⟩
    · rw [e, inv_inv] at h; exact (abv_lt_one_dvd w h).trans hN
    · exact hf.elim
  have hpow {M e : ℕ} (hM : M ∣ Nq E τ) (hval : val E τ c = ((M ^ e : ℕ) : ℚ)⁻¹) :
      w.resPrime.val ∣ Nq E τ := by
    rw [hval, inv_inv] at h
    exact (hp.dvd_of_dvd_pow (by simpa using abv_lt_one_dvd w h)).trans hM
  cases c with
  | one => simp [val] at h
  | two =>
    exact (hcontra (N := qOf τ ^ (lOf τ + 1)) (pow_ne_zero _ hq.ne_zero)
      (by simp [val])).elim
  | mq => exact (hcontra hq.ne_zero rfl).elim
  | mq1 =>
    exact (hcontra (show qOf τ - 1 ≠ 0 by have := hq.two_le; omega)
      (by simp only [val]; rw [Nat.cast_sub hq.one_le]; simp)).elim
  | mj =>
    exact (hcontra (N := qOf τ ^ (jOf τ + 1)) (pow_ne_zero _ hq.ne_zero)
      (by simp [val])).elim
  | free i => exact (hcontra (hne i) rfl).elim
  | pp i => exact (hcontra (hne i) rfl).elim
  | zm i =>
    exact (hcontra (N := slot E.r τ i ^ (expm E.r τ i + 1)) (pow_ne_zero _ (hne i))
      (by simp [val])).elim
  | zn i =>
    exact (hcontra (N := slot E.r τ i ^ (expn E.r τ i + 1)) (pow_ne_zero _ (hne i))
      (by simp [val])).elim
  | qq i =>
    exact (hcontra (show slot E.r τ i - 1 ≠ 0 by have := hge i; omega)
      (by simp only [val]; rw [Nat.cast_sub (by have := hge i; omega)]; simp)).elim
  | mqi => exact hinv (N := qOf τ) (by simp [val]) (Or.inl (q_dvd_Nq E τ))
  | mq1i =>
    exact hinv (N := qOf τ - 1)
      (by simp only [val]; rw [Nat.cast_sub hq.one_le]; simp) (Or.inl (q1_dvd_Nq E τ))
  | mji => exact hpow (M := qOf τ) (e := jOf τ + 1) (q_dvd_Nq E τ) (by simp [val])
  | zmi i =>
    exact hpow (M := slot E.r τ i) (e := expm E.r τ i + 1)
      ((Dvd.intro _ rfl).trans (dvd_Nq_slot E hv)) (by simp [val])
  | zni i =>
    exact hpow (M := slot E.r τ i) (e := expn E.r τ i + 1)
      ((Dvd.intro _ rfl).trans (dvd_Nq_slot E hv)) (by simp [val])
  | ppi i =>
    exact hinv (N := slot E.r τ i) (by simp [val])
      (Or.inl ((Dvd.intro _ rfl).trans (dvd_Nq_slot E hv)))
  | qqi i =>
    exact hinv (N := slot E.r τ i - 1)
      (by simp only [val]; rw [Nat.cast_sub (by have := hge i; omega)]; simp)
      (Or.inl ((Dvd.intro_left _ rfl).trans (dvd_Nq_slot E hv)))

/-- **The counting hypothesis.** -/
noncomputable def countHyp (D : Decay E) : CountHyp (chart E) where
  N t := Nq E (triOf E t)
  N_pos t ht := Nq_pos (triOf_spec E ht).1
  ne t ht c := by rw [point_val E ht c]; exact val_ne_zero (triOf_spec E ht).1 c.1
  dvd t ht w c h := by
    rw [point_val E ht c] at h
    exact dvd_Nq_of_lt w (triOf_spec E ht).1 c h
  marked_unit t ht w hw := by
    have hτ := (triOf_spec E ht).1
    rw [point_val E ht (MarkedChart.twoIdx (chart E))]
    change w.abv ((qOf (triOf E t) : ℚ) ^ (lOf (triOf E t) + 1)) = 1
    have hq : ¬ w.resPrime.val ∣ qOf (triOf E t) ^ (lOf (triOf E t) + 1) := fun h =>
      hw ((w.resPrime.property.dvd_of_dvd_pow h).trans (q_dvd_Nq E _))
    have := abv_coprime w hq
    simpa using this
  c0 := 2 * (Wn_small E D).choose
  small ε hε := by
    obtain ⟨hC0, hC⟩ := (Wn_small E D).choose_spec
    refine (finite_points E (hC (ε / 2) (by positivity))).subset ?_
    rintro t ⟨ht, hbad⟩
    have hτ := (triOf_spec E ht).1
    refine ⟨ht, ?_⟩
    have hb : ε * Lt (triOf E t) + 2 * (Wn_small E D).choose < Real.log (Nq E (triOf E t)) :=
      hbad
    have h1 : (0 : ℝ) < Nq E (triOf E t) := by exact_mod_cast Nq_pos hτ
    have h2 : Real.log (Nq E (triOf E t) : ℝ) ≤ 2 * Real.log (Wn E (triOf E t)) := by
      have e : 2 * Real.log (Wn E (triOf E t) : ℝ) = Real.log ((Wn E (triOf E t) : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [e]
      exact Real.log_le_log h1 (by exact_mod_cast Nq_le _)
    linarith

end AmicableBoundedOmega.MarkedPrimeChart
