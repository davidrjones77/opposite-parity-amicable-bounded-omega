module

public import AmicableBoundedOmega.DenseFamilySections
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# The two boundaries and the final height contradiction

A conditional interface for the remaining height input. We use just two
laws of the height machine along a sequence eventually avoiding each proper
closed subset. The counting estimate, proximity estimate, size bound and
application of the truncated Vojta theorem are separate hypotheses.
-/

@[expose] public section
noncomputable section

open ArithmeticFunction AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

namespace AmicableBoundedOmega.ArcSection

variable {Y : Scheme.{0}}

/-- Heights along a generic sequence. All constants may depend on the
fixed bundles, including the exponents chosen after the sequence. -/
structure Heights (Y : Scheme.{0}) where
  h : Y.Line → ℕ → ℝ
  tensor (A B C : Y.Line) : (A * B).Isomorphic C →
    ∃ b : ℝ, ∀ᶠ i in atTop, |h C i - (h A i + h B i)| ≤ b
  lower (A : Y.Line) : Eff A → ∃ b : ℝ, ∀ᶠ i in atTop, b ≤ h A i

variable (h : Heights Y)

theorem Heights.power_upper (A : Y.Line) (n : ℕ) :
    ∃ b : ℝ, ∀ᶠ i in atTop, h.h (A ^ n) i ≤ (n : ℝ) * h.h A i + b := by
  induction n with
  | zero =>
    obtain ⟨b, hb⟩ := h.tensor 1 1 1 (by rw [one_mul])
    refine ⟨b, ?_⟩
    filter_upwards [hb] with i hi
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_add]
    linarith only [(abs_le.mp hi).1]
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := h.tensor (A ^ n) A (A ^ (n+1)) (by rw [pow_succ])
    refine ⟨b+c, ?_⟩
    filter_upwards [hb, hc] with i hi hj
    rw [Nat.cast_succ]
    linarith only [hi, (abs_le.mp hj).2]

theorem Heights.qEff_lower {A : Y.Line} (hA : QEff A) :
    ∃ b : ℝ, ∀ᶠ i in atTop, b ≤ h.h A i := by
  obtain ⟨n, hn, he⟩ := hA
  obtain ⟨b, hb⟩ := h.lower _ he
  obtain ⟨c, hc⟩ := h.power_upper A n
  refine ⟨(b-c)/n, ?_⟩
  filter_upwards [hb, hc] with i hi hj
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  linarith only [hi, hj]

/-- Sections for every exponent rule out a fixed negative linear slope. -/
theorem Heights.no_negative {A H : Y.Line} (hs : ∀ a : ℕ, QEff (A ^ a * H))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {c C b : ℝ} (hc : 0 < c) (hneg : ∀ᶠ i in atTop, h.h A i ≤ -c * L i + b)
    (hH : ∀ᶠ i in atTop, h.h H i ≤ C * L i) : False := by
  obtain ⟨a, ha⟩ := exists_nat_gt (C / c)
  have hpos : 0 < (a:ℝ)*c - C := sub_pos.mpr ((div_lt_iff₀ hc).mp ha)
  obtain ⟨d, hd⟩ := h.qEff_lower (hs a)
  obtain ⟨e, he⟩ := h.power_upper A a
  obtain ⟨f, hf⟩ := h.tensor (A ^ a) H _ (.refl _)
  have ht := hL.eventually (eventually_gt_atTop (((a:ℝ)*b + e + f - d) / (a*c - C)))
  obtain ⟨i, hi, hj, hk, hl, hm, hn⟩ :=
    (ht.and (hd.and (he.and (hf.and (hneg.and hH))))).exists
  have hu := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) a)
  linarith only [(div_lt_iff₀ hpos).mp hi, hj, hk, (abs_le.mp hl).2, hu, hn]

variable {k ι τ : Type} [Field k] {π : Y ⟶ Sp k} {D E : Set Y}

/-- D and E have no common divisor components. The product of their
ideals cuts out the reduced union, including at intersections. -/
theorem log_union (hD : SNC π D) (hE : SNC π E)
    (he : boundaryIdeal (D ∪ E) = boundaryIdeal D * boundaryIdeal E) :
    (logCanonical π D * boundaryLine E).Isomorphic (logCanonical π (D ∪ E)) := by
  rw [logCanonical, logCanonical, mul_assoc]
  exact (Isomorphic.refl _).mul (boundaryLine_union_of_mul hD.isCartier hE.isCartier he).symm

/-- The full numerical deduction on a supplied model. The last hypothesis
is the eventual rational-point inequality for D ∪ E, with counting term N.
The section theorem is applied with the smaller boundary D alone. -/
theorem no_dense_pairs_of_heights [CharZero k] [Finite ι] [DecidableEq τ]
    [IsIntegral Y] [IsProjective π] (hD : SNC π D) (hE : SNC π E)
    (he : boundaryIdeal (D ∪ E) = boundaryIdeal D * boundaryIdeal E)
    (H : Y.Line) (hH : Big H) (x : ι → Y.Fn) (one : ι) (hx : x one = 1)
    (hinf : InfinityChart Y D x)
    (L N : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hN : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, N i ≤ ε * L i)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hsize : ∀ᶠ i in atTop, h.h H i ≤ C * L i)
    (hprox : ∀ᶠ i in atTop, c * L i ≤ h.h (boundaryLine E) i)
    (hvojta : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ᶠ i in atTop,
      h.h (logCanonical π (D ∪ E)) i ≤ N i + ε * h.h H i + b) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin k (Set.range x) = ⊤ → DensePairs k x τ → False := by
  let := π.spFn.toAlgebra
  intro hgen T
  have hs := fun a => qEff_of_dense_pairs hD H hH x one hx hinf a hgen T
  obtain ⟨d, hd⟩ := h.tensor _ _ _ (log_union hD hE he)
  let ε := c / (2 * (1 + C))
  have hp : 0 < 2 * (1 + C) := by linarith
  have hε : 0 < ε := div_pos hc hp
  have hε' : ε * (2 * (1 + C)) = c := div_mul_cancel₀ _ hp.ne'
  obtain ⟨b, hb⟩ := hvojta ε hε
  refine h.no_negative hs L hL (b := b+d) (show 0 < c/2 by linarith) ?_ hsize
  filter_upwards [hd, hb, hN ε hε, hsize, hprox] with i hi hj hk hl hm
  linarith only [(abs_le.mp hi).1, hj, hk, mul_le_mul_of_nonneg_left hl hε.le,
    hm, congrArg (fun z => z * L i) hε']

end AmicableBoundedOmega.ArcSection
