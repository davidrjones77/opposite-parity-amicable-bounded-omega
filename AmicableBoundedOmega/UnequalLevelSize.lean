import AmicableBoundedOmega.TwoAdicSize

/-!
# Effective bounds at unequal powers of two and at bounded shared prime powers

Use the scale gap of `TwoAdicSize` without the opposite-parity assumption.
At a gap either the entire pair is small, or a largest deep prime has a
large prime power on **both** sides. If v₂(m) < v₂(n) and the gap starts
above the 2-blocks, the second alternative is impossible. The proof uses
the exact v₂(m+n) in place of oddness.

The rational approximation and scale selection below adapt the corresponding
proofs in `TwoAdicSize` to the more general hypotheses.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace AmicableBoundedOmega.UnequalLevel
open TwoAdic

variable {m n K A p : ℕ}

/-- A common scale gap with no condition on the two-adic levels. -/
structure AtGap (m n K A : ℕ) : Prop where
  m0 : m ≠ 0
  n0 : n ≠ 0
  sm : σ 1 m = m + n
  sn : σ 1 n = m + n
  card : #(m * n).primeFactors ≤ K
  K1 : 1 ≤ K
  A2 : 2 ≤ A
  gapm : Gap A (A ^ (6 * K)) m
  gapn : Gap A (A ^ (6 * K)) n

private lemma sum_order_le (hp : p.Prime) (hm : m ≠ 0)
    (hlt : m.factorization p < n.factorization p) :
    (m+n).factorization p ≤ m.factorization p := by
  by_contra! h
  have hn : p ^ (m.factorization p + 1) ∣ n :=
    dvd_trans (pow_dvd_pow p hlt) (Nat.ordProj_dvd n p)
  have hs : p ^ (m.factorization p + 1) ∣ m+n :=
    dvd_trans (pow_dvd_pow p h) (Nat.ordProj_dvd (m+n) p)
  have := (hp.pow_dvd_iff_le_factorization hm).mp ((Nat.dvd_add_left hn).mp hs)
  omega

/-- The truncation retains the full p-power of the member when that power is small. -/
private lemma block_dvd_small (h : blk m p < A) : blk m p ∣ dpart A m := by
  by_cases hp : p ∈ m.primeFactors
  · exact dvd_prod_of_mem (fun q => blk m q) (mem_Sd.mpr ⟨hp,h⟩)
  · have hv : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [blk, hv]

private lemma den_order_le (hp : p.Prime) (hm : m ≠ 0) (h : p ∉ Se A m)
    {d : ℕ} (hd0 : d ≠ 0) (hs : σ 1 m = d) :
    (bden A m).factorization p ≤ d.factorization p := by
  have hd : ¬ p ∣ ∏ q ∈ Se A m, q := by
    intro hh
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hh
    exact h ((Nat.prime_dvd_prime_iff_eq hp (prime_of_Se hq)).mp hpq ▸ hq)
  have hc : σ 1 (dpart A m) ∣ d := hs ▸ sigma_dpart_dvd hm
  have hc0 : σ 1 (dpart A m) ≠ 0 := (sigma_pos_iff.mpr (dpart_pos m)).ne'
  have hq0 : (∏ q ∈ Se A m, q) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hq => (prime_of_Se hq).ne_zero
  rw [bden, Nat.factorization_mul hc0 hq0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  exact (Nat.factorization_le_iff_dvd hc0 hd0).mpr hc p

namespace AtGap

variable (S : AtGap m n K A)
include S

lemma swap : AtGap n m K A :=
  ⟨S.n0, S.m0, S.sn.trans (add_comm ..), S.sm.trans (add_comm ..),
    by rw [mul_comm]; exact S.card, S.K1, S.A2, S.gapn, S.gapm⟩

lemma cardm : #m.primeFactors ≤ K :=
  le_trans (card_le_card (by rw [Nat.primeFactors_mul S.m0 S.n0]; exact subset_union_left))
    S.card
lemma cardn : #n.primeFactors ≤ K :=
  le_trans (card_le_card (by rw [Nat.primeFactors_mul S.m0 S.n0]; exact subset_union_right))
    S.card

lemma g_sum : g m + g n = 1 := by
  unfold g
  rw [S.sm, S.sn, ← add_div]
  have : ((m + n : ℕ) : ℚ) ≠ 0 := by
    have := S.m0; exact_mod_cast (by omega : m + n ≠ 0)
  push_cast at this ⊢
  exact div_self this

lemma one_le_pow_six : 1 ≤ A ^ (6 * K) := Nat.one_le_pow _ _ (by have := S.A2; omega)

/-- The truncations sum to one exactly. -/
lemma T_sum : T A m + T A n = 1 := by
  by_contra h
  have hB := S.one_le_pow_six
  obtain ⟨lm, um⟩ := member_bounds S.m0 S.cardm hB S.gapm
  obtain ⟨ln, un⟩ := member_bounds S.n0 S.cardn hB S.gapn
  have hgs := S.g_sum
  set Bq : ℚ := ((A ^ (6 * K) : ℕ) : ℚ) with hBq
  have hBpos : (0:ℚ) < Bq := by rw [hBq]; exact_mod_cast hB
  set δ : ℚ := ((2:ℚ) ^ K - 1) / Bq
  have hK2 : (1:ℚ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hδ : 0 ≤ δ := div_nonneg (by linarith) hBpos.le
  have tm0 := T_nonneg (A := A) m
  have tm1 := T_le_one (A := A) m
  have tn0 := T_nonneg (A := A) n
  have tn1 := T_le_one (A := A) n
  have e1 : T A m * δ ≤ δ := by nlinarith
  have e2 : T A n * δ ≤ δ := by nlinarith
  have habs : |T A m + T A n - 1| ≤ 2 * δ := by
    rw [abs_le]; constructor <;> nlinarith
  rw [T_eq, T_eq] at h habs
  have hlow := one_div_le_abs (bden_pos m) (bden_pos n) h
  set bm := bden A m
  set bn := bden A n
  have hbm : (0:ℚ) < bm := by exact_mod_cast bden_pos (A := A) m
  have hbn : (0:ℚ) < bn := by exact_mod_cast bden_pos (A := A) n
  have hA1 : 1 ≤ A := by have := S.A2; omega
  have hQ : (bm : ℚ) * bn ≤ ((A ^ (4 * K) : ℕ) : ℚ) := by
    have h1 := bden_le (A := A) hA1 S.cardm
    have h2 := bden_le (A := A) hA1 S.cardn
    have : bm * bn ≤ A ^ (2 * K) * A ^ (2 * K) := Nat.mul_le_mul h1 h2
    rw [← pow_add] at this
    have : bm * bn ≤ A ^ (4 * K) := by rwa [show 2 * K + 2 * K = 4 * K by ring] at this
    exact_mod_cast this
  have h2K : (2:ℚ) ^ (K + 1) ≤ ((A ^ (2 * K) : ℕ) : ℚ) := by
    have : 2 ^ (K + 1) ≤ A ^ (2 * K) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by have := S.K1; omega))
        (Nat.pow_le_pow_left (by have := S.A2; omega) _)
    exact_mod_cast this
  -- combine
  have hQpos : (0:ℚ) < bm * bn := mul_pos hbm hbn
  have key : Bq ≤ 2 * ((2:ℚ) ^ K - 1) * (bm * bn) := by
    have := le_trans hlow habs
    rw [div_le_iff₀ hQpos] at this
    have h' : 1 ≤ 2 * δ * (bm * bn) := by linarith
    have : 2 * δ * (bm * bn) = 2 * ((2:ℚ) ^ K - 1) * (bm * bn) / Bq := by
      simp only [δ]; ring
    rw [this, le_div_iff₀ hBpos] at h'
    linarith
  have hsplit : Bq = ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) := by
    rw [hBq, ← Nat.cast_mul, ← pow_add]; congr 2; ring
  have hlt : 2 * ((2:ℚ) ^ K - 1) < 2 ^ (K + 1) := by rw [pow_succ]; linarith
  have : 2 * ((2:ℚ) ^ K - 1) * (bm * bn) < ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) := by
    calc 2 * ((2:ℚ) ^ K - 1) * (bm * bn) < 2 ^ (K + 1) * (bm * bn) :=
          mul_lt_mul_of_pos_right hlt hQpos
      _ ≤ ((A ^ (2 * K) : ℕ) : ℚ) * ((A ^ (4 * K) : ℕ) : ℚ) :=
          mul_le_mul h2K hQ hQpos.le (by positivity)
  linarith

/-- The cleared identity. -/
lemma eqn : anum A m * bden A n + anum A n * bden A m = bden A m * bden A n := by
  have h := S.T_sum
  rw [T_eq, T_eq] at h
  have hbm : ((bden A m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (bden_pos (A := A) m).ne'
  have hbn : ((bden A n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (bden_pos (A := A) n).ne'
  field_simp at h
  have h' : anum A m * bden A n + bden A m * anum A n = bden A m * bden A n := by exact_mod_cast h
  rw [mul_comm (bden A m) (anum A n)] at h'
  exact h'

/-- A deep prime missed by the other member has to divide a predecessor
of another deep prime on the same side. -/
theorem shared_of_clean (hP : p ∈ Se A n)
    (hclean : ∀ q ∈ Se A n, ¬ p ∣ q - 1) : p ∈ Se A m := by
  by_contra hmiss
  have hp := prime_of_Se hP
  have hpA := (mem_Se.mp hP).2
  have hm : blk m p < A := by
    by_cases hpm : p ∈ m.primeFactors
    · exact by_contradiction fun h => hmiss (mem_Se.mpr ⟨⟨hpm,h⟩,hpA⟩)
    · have h : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
      rw [blk,h,pow_zero]
      exact lt_of_le_of_lt hp.one_le hpA
  have hlt : m.factorization p < n.factorization p :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hm.trans_le (not_lt.mp (mem_Se.mp hP).1.2))
  have hs0 : m+n ≠ 0 := by have := S.m0; omega
  have hden := (den_order_le hp S.m0 hmiss hs0 S.sm).trans (sum_order_le hp S.m0 hlt)
  have hpn : ¬ p ∣ anum A n := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq hp (prime_of_Sd hq)).mp (hp.dvd_of_dvd_pow hpq)
      exact Sd_Se_disjoint (eq ▸ hq) hP
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      exact hclean q hq hpq
  have hbn : p ∣ bden A n := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hP) _
  let v := (bden A m).factorization p
  have hbm : p ^ v ∣ bden A m := Nat.ordProj_dvd _ _
  have ham : p ^ v ∣ anum A m :=
    dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p hden) (block_dvd_small hm)) _
  have h1 : p ^ (v+1) ∣ anum A m * bden A n := by
    rw [pow_succ]; exact mul_dvd_mul ham hbn
  have h2 : p ^ (v+1) ∣ anum A m * bden A n + anum A n * bden A m := by
    rw [S.eqn, pow_succ]; exact mul_dvd_mul hbm hbn
  have h3 := (Nat.dvd_add_right h1).mp h2
  have h4 : p ^ (v+1) ∣ bden A m :=
    ((hp.coprime_iff_not_dvd.mpr hpn).pow_left _).dvd_of_dvd_mul_left h3
  exact Nat.not_succ_le_self v ((hp.pow_dvd_iff_le_factorization (bden_pos m).ne').mp h4)

theorem shared_largest (hP : p ∈ Se A n) (htop : ∀ q ∈ Se A n, q ≤ p) :
    p ∈ Se A m := by
  refine S.shared_of_clean hP fun q hq hd => ?_
  have := htop q hq
  have := (prime_of_Se hq).two_le
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma Se_empty_of_disjoint (h : Disjoint (Se A m) (Se A n)) : Se A n = ∅ := by
  by_contra hne
  have hSe := nonempty_iff_ne_empty.mpr hne
  have hP := max'_mem _ hSe
  exact disjoint_left.mp h (S.shared_largest hP fun _ hq => le_max' _ _ hq) hP

private lemma Sf_empty_of_disjoint (h : Disjoint (Se A m) (Se A n)) : Sf A m = ∅ := by
  by_contra hne
  have h1 := g_lt_T S.m0 (S.swap.Se_empty_of_disjoint h.symm) (nonempty_iff_ne_empty.mpr hne)
  have h2 := g_le_T S.n0 (S.Se_empty_of_disjoint h)
  have := S.g_sum; have := S.T_sum; linarith

lemma le_of_small {N : ℕ} (hN : N ≠ 0) (he : Se A N = ∅) (hf : Sf A N = ∅)
    (hK : #N.primeFactors ≤ K) : N ≤ A ^ K := by
  have hd : dpart A N = N := by
    rw [dpart, Sd_eq_of_empty he hf, prod_blk_primeFactors hN]
  rw [← hd]
  refine le_trans dpart_le (Nat.pow_le_pow_right (by have := S.A2; omega) ?_)
  rw [Sd_eq_of_empty he hf]; exact hK

/-- If no deep prime appears on both sides, the whole pair lies below the gap's end. -/
theorem small_of_disjoint (h : Disjoint (Se A m) (Se A n)) : m + n < A ^ (6 * K) := by
  have h1 := S.le_of_small S.m0 (S.swap.Se_empty_of_disjoint h.symm)
    (S.Sf_empty_of_disjoint h) S.cardm
  have h2 := S.le_of_small S.n0 (S.Se_empty_of_disjoint h)
    (S.swap.Sf_empty_of_disjoint h.symm) S.cardn
  have hA := S.A2
  have hK := S.K1
  calc m + n ≤ 2 * A ^ K := by omega
    _ ≤ A * A ^ K := Nat.mul_le_mul_right _ hA
    _ = A ^ (K + 1) := by ring
    _ < A ^ (6 * K) := Nat.pow_lt_pow_right (by omega) (by omega)

/-- If both 2-blocks lie below the gap and have unequal levels, there can be
no deep block on the smaller-level side. Otherwise both truncated terms are
even at 2, since their denominators have order at most v₂(m). -/
theorem no_deep_of_unequal (hlt : m.factorization 2 < n.factorization 2)
    (h2 : blk n 2 < A) : Se A m = ∅ := by
  have h1 : blk m 2 < A := lt_trans (Nat.pow_lt_pow_right Nat.prime_two.one_lt hlt) h2
  have h2m : 2 ∉ Se A m := fun h => (mem_Se.mp h).1.2 h1
  have h2n : 2 ∉ Se A n := fun h => (mem_Se.mp h).1.2 h2
  have hs0 : m+n ≠ 0 := by have := S.m0; omega
  have hv := sum_order_le Nat.prime_two S.m0 hlt
  have hdm := (den_order_le Nat.prime_two S.m0 h2m hs0 S.sm).trans hv
  have hdn := (den_order_le Nat.prime_two S.n0 h2n hs0 S.sn).trans hv
  by_contra hne
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hne
  have hodd := (prime_of_Se hq).eq_two_or_odd'.resolve_left (by rintro rfl; contradiction)
  have hp : 2 ∣ ∏ r ∈ Se A m, (r - 1) :=
    dvd_trans (even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd odd_one)) (dvd_prod_of_mem _ hq)
  let a := (bden A m).factorization 2
  let b := (bden A n).factorization 2
  have ha : 2^(a+1) ∣ anum A m := by
    rw [pow_succ]
    exact mul_dvd_mul (dvd_trans (pow_dvd_pow 2 hdm) (block_dvd_small h1)) hp
  have hb : 2^(b+1) ∣ anum A n :=
    dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow 2 (Nat.lt_of_le_of_lt hdn hlt)) (block_dvd_small h2)) _
  have hsum : 2^(a+b+1) ∣ bden A m * bden A n := by
    rw [← S.eqn]
    apply dvd_add
    · rw [show a+b+1 = a+1+b by omega, pow_add]
      exact mul_dvd_mul ha (Nat.ordProj_dvd _ _)
    · rw [show a+b+1 = b+1+a by omega, pow_add]
      exact mul_dvd_mul hb (Nat.ordProj_dvd _ _)
  have hm := (bden_pos (A:=A) m).ne'
  have hn := (bden_pos (A:=A) n).ne'
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hm hn),
    Nat.factorization_mul hm hn, Finsupp.add_apply] at hsum
  exact Nat.not_succ_le_self _ hsum

end AtGap

/-- Existence of a gap starting at or above the chosen level. -/
theorem exists_atGap (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n) (hK : #(m * n).primeFactors ≤ K)
    (hK1 : 1 ≤ K) (k : ℕ) :
    ∃ A, 2^(k+1) ≤ A ∧ AtGap m n K A ∧ A^(6*K) ≤ 2^((k+1)*(6*K)^(3*K+1)) := by
  set P := (m * n).primeFactors
  set V := P ∪ P.image (blk m) ∪ P.image (blk n)
  have hV : #V ≤ 3 * K := by
    calc #V ≤ #(P ∪ P.image (blk m)) + #(P.image (blk n)) := card_union_le _ _
      _ ≤ (#P + #(P.image (blk m))) + #(P.image (blk n)) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (#P + #P) + #P := Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
      _ ≤ 3 * K := by omega
  obtain ⟨j, hj, hgap⟩ := exists_gap (k := k) hK1 V hV
  have hsub : ∀ {N : ℕ}, N.primeFactors ⊆ P → (∀ p ∈ P, blk N p ∈ V) →
      Gap (thr k K j) (thr k K j ^ (6 * K)) N := by
    intro N hN hb p hp
    rw [← thr_succ]
    exact ⟨hgap _ (hb p (hN hp)), hgap _ (mem_union_left _ (mem_union_left _ (hN hp)))⟩
  have hPm : m.primeFactors ⊆ P := by
    simp only [P, Nat.primeFactors_mul hm0 hn0]; exact subset_union_left
  have hPn : n.primeFactors ⊆ P := by
    simp only [P, Nat.primeFactors_mul hm0 hn0]; exact subset_union_right
  have hA : 2 ^ (k+1) ≤ thr k K j := by
    unfold thr
    apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h4 : 2 ≤ 2 ^ (k+1) := Nat.le_self_pow (by omega) _
  refine ⟨_, hA, ⟨hm0,hn0,h1,h2,hK,hK1,h4.trans hA,?_,?_⟩,?_⟩
  · exact hsub hPm fun p hp => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))
  · exact hsub hPn fun p hp => mem_union_right _ (mem_image_of_mem _ hp)
  · rw [← thr_succ]
    exact thr_mono hK1 (by omega)

/-- For any pair with unequal powers of two, an effective polynomial bound
in its larger 2-block, with degree depending only on the joint prime count. -/
theorem sum_lt_two_pow (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n) (hK : #(m * n).primeFactors ≤ K)
    (hlt : m.factorization 2 < n.factorization 2) :
    m + n < 2 ^ ((n.factorization 2 + 1) * (6 * K) ^ (3 * K + 1)) := by
  have hk : 1 ≤ n.factorization 2 := by omega
  have h2n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr hk
  have hK1 : 1 ≤ K := by
    have hmem : 2 ∈ (m * n).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_of_dvd_right h2n _, mul_ne_zero hm0 hn0⟩
    exact le_trans (card_pos.mpr ⟨_, hmem⟩) hK
  obtain ⟨A, hA, S, hB⟩ := exists_atGap hm0 hn0 h1 h2 hK hK1 (n.factorization 2)
  have hsmall := lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.prime_two.one_lt
    (Nat.lt_succ_self _)) hA
  exact lt_of_lt_of_le (S.small_of_disjoint (by rw [S.no_deep_of_unequal hlt hsmall]; simp)) hB

/-- At large size there is one common prime with high exponent and a
quantitative share of the entire logarithmic size on **both** sides.
No hypotheses about parity or an infinite family enter the statement. -/
theorem exists_large_shared (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n)
    (hK : #(m * n).primeFactors ≤ K) (hK1 : 1 ≤ K)
    (hlarge : 2^((6*K)^(3*K+1)) ≤ m+n) :
    ∃ p : ℕ, p.Prime ∧ 6*K < min (m.factorization p) (n.factorization p) ∧
      m+n < (p ^ min (m.factorization p) (n.factorization p)) ^ (2*(6*K)^(3*K)) := by
  let E := (6*K)^(3*K+1)
  have hE : 1 < 2^E := Nat.one_lt_pow (by unfold E; positivity) (by norm_num)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.log_pos hE (show 2^E ≤ m+n from hlarge)).ne'
  have hl : 2^((k+1)*E) ≤ m+n := by
    have h := Nat.pow_log_le_self (2^E) (by omega : m+n ≠ 0)
    rwa [hk, ← pow_mul, mul_comm E] at h
  have hu : m+n < 2^((k+1+1)*E) := by
    have h := Nat.lt_pow_succ_log_self hE (m+n)
    rw [hk, ← pow_mul, mul_comm E] at h
    exact h
  obtain ⟨A, hA, S, hB⟩ := exists_atGap hm0 hn0 h1 h2 hK hK1 k
  have hdis : ¬ Disjoint (Se A m) (Se A n) :=
    fun h => (S.small_of_disjoint h).not_ge (hB.trans hl)
  obtain ⟨p, hpm, hpn⟩ := not_disjoint_iff.mp hdis
  have hp := prime_of_Se hpm
  have hmin : A ^ (6*K) ≤ p ^ min (m.factorization p) (n.factorization p) := by
    rcases le_total (m.factorization p) (n.factorization p) with hm | hn
    · rw [min_eq_left hm]
      exact blk_ge_of_not_lt S.gapm (mem_Se.mp hpm).1.1 (mem_Se.mp hpm).1.2
    · rw [min_eq_right hn]
      exact blk_ge_of_not_lt S.gapn (mem_Se.mp hpn).1.1 (mem_Se.mp hpn).1.2
  refine ⟨p,hp,?_,?_⟩
  · exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      ((Nat.pow_lt_pow_left (mem_Se.mp hpm).2 (by omega : 6*K ≠ 0)).trans_le hmin)
  · apply hu.trans_le
    apply le_trans _ (Nat.pow_le_pow_left hmin _)
    apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hA (6*K)) _)
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    calc (k+1+1)*E ≤ (2*(k+1))*E := Nat.mul_le_mul_right E (by omega)
      _ = (k+1)*((6*K)*(2*(6*K)^(3*K))) := by unfold E; rw [pow_succ]; ring

/-- A polynomial size bound in the gcd alone, at fixed joint prime count. -/
theorem sum_lt_gcd_pow (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (h1 : σ 1 m = m + n) (h2 : σ 1 n = m + n)
    (hK : #(m * n).primeFactors ≤ K) (hK1 : 1 ≤ K) :
    m+n < max (2^((6*K)^(3*K+1))) ((m.gcd n) ^ (2*(6*K)^(3*K))) := by
  by_cases h : 2^((6*K)^(3*K+1)) ≤ m+n
  · obtain ⟨p, _, _, hbig⟩ := exists_large_shared hm0 hn0 h1 h2 hK hK1 h
    have hd : p ^ min (m.factorization p) (n.factorization p) ∣ m.gcd n :=
      Nat.dvd_gcd (dvd_trans (pow_dvd_pow p (min_le_left ..)) (Nat.ordProj_dvd m p))
        (dvd_trans (pow_dvd_pow p (min_le_right ..)) (Nat.ordProj_dvd n p))
    exact lt_max_of_lt_right (hbig.trans_le (Nat.pow_le_pow_left
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm0)) hd) _))
  · exact lt_max_of_lt_left (lt_of_not_ge h)

end AmicableBoundedOmega.UnequalLevel
