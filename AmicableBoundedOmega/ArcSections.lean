module
public import OAI.NumberTheory.Vojta.Geometry.Arc.Effectivity
import all OAI.NumberTheory.Vojta.Geometry.Arc.HigherCoefficients
import all OAI.NumberTheory.Vojta.Geometry.Arc.Effectivity
import OAI.NumberTheory.Vojta.Geometry.Arc.DeterminantBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Matrices
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# From polynomial rigidity to the logarithmic determinant

Adapted from OpenAI's `HigherCoefficients`, `Effectivity` and `EffectivityTheorem`
at openai/math 25d68c071 (Apache 2.0, see OAI/LICENSE). The change is to accept
polynomial rigidity directly. We use the full tangent frame and need neither
a positive twist nor the tensor certificate. The two `import all` statements
give access to the upstream proofs of `low_lift` and `budget`.
-/

@[expose] public section
noncomputable section
open Module
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Arc
open OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration

namespace AmicableBoundedOmega.ArcSection

variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open scoped Polynomial RatFunc

/-- Generic polynomial trajectories in the complement of the boundary are constant.
The initial point is the tuple of elements of the function field. -/
def Rigid : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] (φ : F →ₐ[k] K⟮X⟯) (P : ι → K[X]),
    (∀ i, (P i).eval 0 = algebraMap F K (S.x i)) →
    (∀ i, φ (S.x i) = algebraMap K[X] K⟮X⟯ (P i) / algebraMap K[X] K⟮X⟯ (P S.one)) →
    (¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0) →
    ∀ i, P i = Polynomial.C (algebraMap F K (S.x i))

open PowerSeries in
theorem barrier_of_rigid [Finite ι] (rigid : Rigid S) : ∃ D, S.Barrier D := by
  obtain ⟨D, hD, hlift⟩ := S.low_lift
  use D
  intro K _ _ _ _ _ _ H hH s hs N hhigh
  let P i := trunc (N+1) (s * H (S.x i))
  have h0 i : (P i).eval 0 = algebraMap F K (S.x i) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc, ite_eq_left (Nat.succ_pos _),
      coeff_zero_eq_constantCoeff, map_mul, hs, one_mul, hH]
  by_cases hprim : ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0
  · right
    simpa only [P, trunc_apply, Finset.range_eq_Ico, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using hprim
  have hd i : (P i).natDegree ≤ N / D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm] at hj
    rw [coeff_trunc]
    split
    · exact hhigh i j (by omega) hj
    · rfl
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(X : K⟦X⟧) ^ (N+1)})
  have hq (z) : q z = 0 ↔ ∀ j < N+1, coeff j z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans X_pow_dvd_iff)
  let toPS : K[X] →ₐ[k] K⟦X⟧ :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        exact Polynomial.coe_C (algebraMap k K a) }
  have hi (g : K[X]) (dg : g.natDegree ≤ D * (N / D)) (hg : q g = 0) : g = 0 := by
    have dg' : g.natDegree ≤ N := dg.trans (Nat.mul_div_le _ _)
    ext j
    rw [Polynomial.coeff_zero]
    rcases le_or_gt j N with hj | hj
    · rw [← Polynomial.coeff_coe]
      exact (hq _).mp hg j (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (dg'.trans_lt hj)
  have hn (m : ℕ) : q s ^ m ≠ 0 := by
    intro he
    rw [← map_pow, hq] at he
    specialize he 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_constantCoeff, map_pow, hs, one_pow] at he
    exact one_ne_zero he
  have hP i : q (P i) = q s * q (H (S.x i)) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hq]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hj, sub_self]
  obtain ⟨φ, hφ⟩ := hlift K _ (q.comp toPS) P _ (q.comp H) (q s) hd hi hn hP
  left
  intro i j hj hj'
  have h := congrArg (fun p : K[X] => p.coeff j)
    (rigid K φ P h0 hφ hprim i)
  simpa [P, coeff_trunc, Nat.lt_succ_of_le hj', Polynomial.coeff_C, hj.ne, hj.ne'] using h

private theorem pseudo_distribution [Finite ι] [CharZero F]
    {L : ℕ} (hL : S.Barrier L) {r : ℕ} (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
    (E : S.V → Fin r → Derivation k F F)
    (hE : ∀ v i, S.Regular v.val (E v i))
    (b : S.V → Fin r → Fin r → F)
    (htri : ∀ v i j, j < i → b v i j = 0)
    (htrans : ∀ v j, E v j = ∑ i, b v i j • D i) :
    S.Pseudo (fun v => ∏ i, b v i i) := by
  obtain ⟨n, c, hn, hc, h⟩ := S.big (Set.finite_range S.x)
  have budget := S.budget hn hc (fun v => (h v.val).1)
  intro k
  obtain ⟨m, hm, d, hd, h'⟩ := cheapDeterminant S.O' _ budget (r + 1) L _
    (fun N _ => S.test hL D hD E hE b htri htrans _
      (fun v => (h v.val).2 _ (Set.mem_range_self _)) N)
    (k * n)
  refine ⟨n * m, c ^ m * d, Nat.mul_pos hn hm, mul_ne_zero (pow_ne_zero _ hc) hd, fun v => ?_⟩
  specialize h' v
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h'
  rw [pow_mul, Pi.mul_apply, mul_pow (S.height v), Pi.pow_apply, ← pow_mul,
    ← mul_assoc, ← mul_pow, mul_right_comm _ _ c]
  exact h'


/-- The valuation form of effectivity up to any positive height allowance.
The exponent N in the upstream data may be zero. -/
theorem det_pseudo_of_rigid [Finite ι] [CharZero F] (rigid : Rigid S)
    (p : Basis (Fin S.r) F (Derivation k F F)) :
    S.Pseudo (fun v => p.det (S.e v.val)) := by
  obtain ⟨L, hL⟩ := barrier_of_rigid S rigid
  choose c hu hi hr using fun v : S.V =>
    InvariantTheory.triangulate (S.O' v) p (S.e v.val)
  let f : S.Cost := fun v => (c v).det (S.e v.val)
  have hf : S.Pseudo f := by
    apply Arc.Data.Eff.pseudo
    apply S.eff f 1 one_ne_zero
    intro v
    rw [mul_one]
    unfold f
    rw [Basis.det_apply, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => hi ..)
  have hg := pseudo_distribution S hL p p.linearIndependent (fun v j => c v j) hr
    (fun v i j => p.repr (c v j) i) (fun v i j h => hu v j i h)
    (fun v j => (p.sum_repr _).symm)
  convert hg.mul hf using 1
  funext v
  have he : p.det (c v) = ∏ j, p.repr (c v j) j := by
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
    · rfl
    · exact fun i j h => hu v j i h
  rw [Pi.mul_apply, ← he]
  exact (p.det_mul_det (c v) (S.e v.val)).symm

end AmicableBoundedOmega.ArcSection
