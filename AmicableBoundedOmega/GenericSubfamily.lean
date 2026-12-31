import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Generic subfamilies and slot extraction

Two combinatorial inputs for the arithmetic closure of a hypothetical infinite
family of pairs.

* `exists_generic`: an infinite set of ring maps out of a Noetherian ring has an
  infinite subset whose common kernel is prime and which eventually avoids every
  hypersurface not containing it. This is the minimal-closure argument in algebraic
  form: no scheme or descent from `ℚ̄` is needed.
* `exists_const_or_injOn`: finitely many natural-valued functions on an infinite set
  become, on an infinite subset, each either constant or injective. Injective means
  divergent along the cofinite filter.
-/

set_option autoImplicit false

namespace AmicableBoundedOmega.GenericSubfamily

section Generic

variable {A K : Type*} [CommRing A] [CommRing K]

/-- The ideal of elements killed by every map in `S`. -/
def vanishing (S : Set (A →+* K)) : Ideal A where
  carrier := {f | ∀ ρ ∈ S, ρ f = 0}
  add_mem' := fun ha hb ρ hρ => by rw [map_add, ha ρ hρ, hb ρ hρ, add_zero]
  zero_mem' := fun ρ _ => map_zero ρ
  smul_mem' := fun c x hx ρ hρ => by rw [smul_eq_mul, map_mul, hx ρ hρ, mul_zero]

lemma mem_vanishing {S : Set (A →+* K)} {f : A} : f ∈ vanishing S ↔ ∀ ρ ∈ S, ρ f = 0 :=
  Iff.rfl

lemma vanishing_anti {S T : Set (A →+* K)} (h : S ⊆ T) : vanishing T ≤ vanishing S :=
  fun _ hf ρ hρ => hf ρ (h hρ)

/-- **Generic subfamily.** -/
theorem exists_generic [IsNoetherianRing A] [IsDomain K] (P : Set (A →+* K)) (hP : P.Infinite) :
    ∃ S ⊆ P, S.Infinite ∧ (vanishing S).IsPrime ∧
      ∀ f ∉ vanishing S, {ρ ∈ S | ρ f = 0}.Finite := by
  let C : Set (Ideal A) := {I | ∃ S ⊆ P, S.Infinite ∧ I = vanishing S}
  have hC : C.Nonempty := ⟨_, P, subset_rfl, hP, rfl⟩
  obtain ⟨I, ⟨S, hSP, hS, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance C hC
  have hfin : ∀ f ∉ vanishing S, {ρ ∈ S | ρ f = 0}.Finite := by
    intro f hf
    by_contra hinf
    apply hmax (vanishing {ρ ∈ S | ρ f = 0}) ⟨_, fun ρ hρ => hSP hρ.1, hinf, rfl⟩
    refine lt_of_le_of_ne (vanishing_anti fun ρ hρ => hρ.1) fun h => hf ?_
    rw [h]; exact fun ρ hρ => hρ.2
  refine ⟨S, hSP, hS, ⟨?_, ?_⟩, hfin⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    obtain ⟨ρ, hρ⟩ := hS.nonempty
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using h1 ρ hρ)
  · intro f g hfg
    by_contra hc
    push Not at hc
    apply hS
    apply ((hfin f hc.1).union (hfin g hc.2)).subset
    intro ρ hρ
    have h0 : ρ f * ρ g = 0 := by rw [← map_mul]; exact hfg ρ hρ
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl ⟨hρ, h⟩
    · exact Or.inr ⟨hρ, h⟩

/-- Evaluations at a generic subfamily separate the quotient ring. -/
theorem separates {S : Set (A →+* K)} (z w : A ⧸ vanishing S)
    (h : ∀ ρ (hρ : ρ ∈ S), Ideal.Quotient.lift (vanishing S) ρ (fun _ ha => ha ρ hρ) z =
      Ideal.Quotient.lift (vanishing S) ρ (fun _ ha => ha ρ hρ) w) : z = w := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [Ideal.Quotient.eq]
  intro ρ hρ
  have := h ρ hρ
  simp only [Ideal.Quotient.lift_mk] at this
  rw [map_sub, this, sub_self]

end Generic

section Extraction

variable {α : Type*}

lemma exists_const_or_injOn_one (S : Set α) (hS : S.Infinite) (f : α → ℕ) :
    ∃ S' ⊆ S, S'.Infinite ∧ ((∃ c, ∀ x ∈ S', f x = c) ∨ Set.InjOn f S') := by
  by_cases h : ∃ c, {x ∈ S | f x = c}.Infinite
  · obtain ⟨c, hc⟩ := h
    exact ⟨_, fun x hx => hx.1, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · push Not at h
    have himg : (f '' S).Infinite := by
      intro hfin
      apply hS
      apply (hfin.biUnion fun c _ => h c).subset
      intro x hx
      exact Set.mem_biUnion (Set.mem_image_of_mem f hx) ⟨hx, rfl⟩
    classical
    have : Nonempty α := ⟨hS.nonempty.some⟩
    refine ⟨Function.invFunOn f S '' (f '' S), ?_, ?_, Or.inr ?_⟩
    · rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact Function.invFunOn_mem ⟨x, hx, rfl⟩
    · refine himg.image ?_
      intro y₁ h₁ y₂ h₂ he
      rw [← Function.invFunOn_eq h₁, ← Function.invFunOn_eq h₂]
      exact congrArg f he
    · rintro _ ⟨y₁, h₁, rfl⟩ _ ⟨y₂, h₂, rfl⟩ he
      have e1 := Function.invFunOn_eq h₁
      have e2 := Function.invFunOn_eq h₂
      have : y₁ = y₂ := by rw [← e1, ← e2]; exact he
      rw [this]

/-- **Slot extraction.** -/
theorem exists_const_or_injOn {ι : Type*} (s : Finset ι) (S : Set α) (hS : S.Infinite)
    (f : ι → α → ℕ) :
    ∃ S' ⊆ S, S'.Infinite ∧ ∀ i ∈ s, (∃ c, ∀ x ∈ S', f i x = c) ∨ Set.InjOn (f i) S' := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty => exact ⟨S, subset_rfl, hS, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨S₁, h₁, hS₁, hp⟩ := ih S hS
    obtain ⟨S₂, h₂, hS₂, hq⟩ := exists_const_or_injOn_one S₁ hS₁ (f j)
    refine ⟨S₂, h₂.trans h₁, hS₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq
    · rcases hp i hi with ⟨c, hc⟩ | hinj
      · exact Or.inl ⟨c, fun x hx => hc x (h₂ hx)⟩
      · exact Or.inr (hinj.mono h₂)

end Extraction

end AmicableBoundedOmega.GenericSubfamily
