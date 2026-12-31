module

public import AmicableBoundedOmega.ArcSections
public import AmicableBoundedOmega.AffineChart
public import AmicableBoundedOmega.PolynomialCurves

@[expose] public section

/-!
# The untwisted affine chart in the Vojta arc argument

The affine embedding has a distinguished 1-coordinate. Each invertible coordinate
is recorded together with its inverse. Use the smaller boundary (infinity), so
the 2-power is permitted to vanish. The geometric data below are specialized
from OpenAI's Arc.Data (Apache 2.0, see OAI/LICENSE). No tensor is requested.
-/

noncomputable section

open Module Polynomial
open scoped RatFunc
open OAI.NumberTheory.Vojta.Geometry.Arc

namespace AmicableBoundedOmega.ArcSection
open AffineLine

/-- The geometric input at a generic point of the affine chart.
At good places (divisors), e is the local logarithmic tangent frame.
The pivot p is a coordinate with maximal pole, so 1/x_p is a local
equation for the pullback of infinity, with its multiplicities. -/
structure AffineData (k F ι α : Type) [Field k] [Field F] [Algebra k F] where
  x : ι → F
  one : ι
  x_one : x one = 1
  gen : IntermediateField.adjoin k (Set.range x) = ⊤
  good : α → Prop
  O : α → ValuationSubring F
  base_mem (v) (a : k) : algebraMap k F a ∈ O v
  cover (R : ValuationSubring F) (hR : ∀ a : k, algebraMap k F a ∈ R) : ∃ v, O v = R
  p : α → ι
  xp_ne (v) : x (p v) ≠ 0
  xp_pivot (v i) : x i / x (p v) ∈ O v
  r : ℕ
  e : α → Basis (Fin r) F (Derivation k F F)
  y : α → Fin r → F
  y_ne (v i) : y v i ≠ 0
  y_mem (v i) : y v i ∈ O v
  y_inv_mem (v i) (h : x (p v) ∈ O v) : (y v i)⁻¹ ∈ O v
  dlog_y (v i j) : e v i (y v j) / y v j = if i = j then 1 else 0
  good_mem (v) (hv : good v) (i) (z : F) (hz : z ∈ O v) : e v i z ∈ O v
  good_boundary (v) (hv : good v) (i) :
    e v i (1 / x (p v)) / (1 / x (p v)) ∈ O v
  h : α → F
  h_ne (v) : h v ≠ 0
  big {s : Set F} (hs : s.Finite) : ∃ (n : ℕ) (c : F), 0 < n ∧ c ≠ 0 ∧
    ∀ v, h v ^ n * c ∈ O v ∧ ∀ z ∈ s, h v ^ n * c * z ∈ O v

variable {k F ι α τ : Type} [Field k] [Field F] [Algebra k F]

/-- Empty tensor with value one and twist zero. The boundary index set
contains just the homogenizing coordinate. -/
def AffineData.toArc (A : AffineData k F ι α) : Data k F ι α where
  x := A.x
  one := A.one
  x_one := A.x_one
  gen := A.gen
  B := {A.one}
  good := A.good
  O := A.O
  base_mem := A.base_mem
  cover := A.cover
  p := A.p
  xp_ne := A.xp_ne
  xp_pivot := A.xp_pivot
  q := fun _ => A.one
  q_mem := fun _ => rfl
  xq_ne := fun _ => A.x_one ▸ one_ne_zero
  xq_pivot v i hi := by
    obtain rfl := Set.mem_singleton_iff.mp hi
    simp [A.x_one]
  r := A.r
  e := A.e
  y := A.y
  y_ne := A.y_ne
  y_mem := A.y_mem
  y_inv_mem v i h := A.y_inv_mem v i (by simpa [A.x_one] using h)
  dlog_y := A.dlog_y
  good_mem := A.good_mem
  good_boundary v hv i := by simpa only [A.x_one] using A.good_boundary v hv i
  h := A.h
  h_ne := A.h_ne
  big := A.big
  d := 0
  t := MultilinearMap.constOfIsEmpty F _ (1 : F)
  t_ne := by
    intro h
    have hh := DFunLike.congr_fun h (fun _ => 0)
    simp at hh
  N := 0
  t_cost v i := by simp

/-- All coefficients from the fixed and invertible blocks belong to this
algebra. We include the inverses of the moving bases and predecessors in x. -/
def headRing (k : Type) [Field k] [Algebra k F] (x : ι → F) : Subalgebra k F :=
  Algebra.adjoin k {z | ∃ i j, z = x i ∧ x i * x j = 1}

/-- Equation and open conditions on the function field. The affine tuple
can contain redundant coordinates from the head algebra. -/
structure Shape (k : Type) [Field k] [Algebra k F] (x : ι → F) (τ : Type) [DecidableEq τ] where
  s : Finset τ
  u : τ → ℕ
  w : τ → ℕ
  two : ι
  prime : τ → ι
  a : F
  b : F
  c : F
  d : F
  ha : a ∈ headRing k x
  hb : b ∈ headRing k x
  hc : c ∈ headRing k x
  hd : d ∈ headRing k x
  coords (i : ι) : x i ∈ headRing k x ∨ i = two ∨ ∃ j ∈ s, i = prime j
  equation : Equation s u w a b c d (x two) (x ∘ prime)
  good : Good s u w a b c d (x two) (x ∘ prime)

variable [DecidableEq τ]

/-- A polynomial trajectory through the generic point must be constant.
The coordinates may have relations. The field map retains all of them. -/
def AffineRigid (k : Type) [Field k] [Algebra k F] (x : ι → F) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] (φ : F →ₐ[k] K⟮X⟯) (P : ι → K[X]),
    (∀ i, (P i).eval 0 = algebraMap F K (x i)) →
    (∀ i, φ (x i) = algebraMap K[X] K⟮X⟯ (P i)) →
    ∀ i, P i = C (algebraMap F K (x i))

/-- Passing from the affine chart to the upstream homogeneous coordinates. -/
theorem rigid_of_affine (S : Data k F ι α) (hB : S.B = {S.one}) (h : AffineRigid k S.x) :
    Rigid S := by
  intro K _ _ _ _ _ _ φ P h0 hx hprim
  have hone : P S.one = 1 := AffineChart.denominator_one hB hprim (by rw [h0, S.x_one, map_one])
  exact h K φ P h0 fun i => by rw [hx, hone, map_one, div_one]

/-- The amicable equations and endpoint exclusions imply affine rigidity. -/
theorem rigid_of_shape {x : ι → F} (T : Shape k x τ) : AffineRigid k x := by
  intro K _ _ _ _ _ _ φ P h0 hp
  let J := algebraMap K[X] K⟮X⟯
  let j := algebraMap F K
  let ψ := (IsScalarTower.toAlgHom k K K⟮X⟯).comp (IsScalarTower.toAlgHom k F K)
  have hψ (z) : ψ z = J (C (j z)) := by
    change algebraMap K K⟮X⟯ (j z) = algebraMap K[X] K⟮X⟯ (C (j z))
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have heq : headRing k x ≤ φ.equalizer ψ := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, l, rfl, h⟩
    have hu : J (P i) * J (P l) = 1 := by rw [← hp, ← hp, ← map_mul, h, map_one]
    rw [SetLike.mem_coe, AlgHom.mem_equalizer, hp, hψ]
    exact congrArg J ((AffineChart.torus_constant_of_mul hu).trans (congrArg C (h0 i)))
  have hfix {z} (h : z ∈ headRing k x) : φ z = J (C (j z)) :=
    ((AlgHom.mem_equalizer φ ψ z).mp (heq h)).trans (hψ _)
  have eqn : Equation T.s T.u T.w (C (j T.a)) (C (j T.b)) (C (j T.c)) (C (j T.d))
      (P T.two) (P ∘ T.prime) := by
    have h := T.equation.map φ.toRingHom
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Function.comp_apply, hp,
      hfix T.ha, hfix T.hb, hfix T.hc, hfix T.hd] at h
    unfold Equation balance blocks sums at *
    apply RatFunc.algebraMap_injective K
    change J _ = J _
    simpa only [Function.comp_apply, map_mul, map_add, map_prod, map_pow, map_sum, map_sub,
      map_one, map_ofNat] using h
  have hop : Good T.s T.u T.w (j T.a) (j T.b) (j T.c) (j T.d)
      ((P T.two).eval 0) (fun i => (P (T.prime i)).eval 0) := by
    simpa only [h0, Function.comp_apply] using T.good.map j (algebraMap F K).injective
  obtain ⟨h2, hr⟩ := polynomial_constant _ _ _ _ _ _ _ _ _ eqn hop
  intro i
  rcases T.coords i with hi | rfl | ⟨l, hl, rfl⟩
  · exact RatFunc.algebraMap_injective K ((hp i).symm.trans (hfix hi))
  · exact h2.trans (congrArg C (h0 _))
  · exact (hr l hl).trans (congrArg C (h0 _))

/-- Valuation inequalities giving an effective positive power of
H ⊗ (K+D)^a for every a. No positive twist, determinant positivity
or assumption on rational curves appears in the input. -/
theorem section_of_rigid [Finite ι] [CharZero F] (A : AffineData k F ι α)
    (h : AffineRigid k A.x) (p : Basis (Fin A.r) F (Derivation k F F)) (a : ℕ) :
    ∃ (m : ℕ) (c : F), 0 < m ∧ c ≠ 0 ∧
      ∀ v, A.good v → (A.h v * p.det (A.e v) ^ a) ^ m * c ∈ A.O v := by
  have h := det_pseudo_of_rigid A.toArc (rigid_of_affine _ rfl h) p a
  obtain ⟨m, c, hm, hc, hv⟩ := h
  exact ⟨m, c, hm, hc, fun v hgood => hv ⟨v, hgood⟩⟩

end AmicableBoundedOmega.ArcSection
