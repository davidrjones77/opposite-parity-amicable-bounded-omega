module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

@[expose] public section

/-!
# Normalization in a single affine chart

For the projective closure of an affine embedding with homogenizing
coordinate j, a polynomial tuple avoiding the boundary everywhere has
constant j-coordinate. After normalizing at the origin, j is 1. Encoding
a torus coordinate together with its inverse then forces both to be constant.
-/

open Polynomial
open scoped RatFunc

namespace AmicableBoundedOmega.AffineChart

variable {ι K : Type*} [Field K]

/-- The no-common-zero condition for a single boundary coordinate. -/
theorem denominator_one [IsAlgClosed K] {B : Set ι} {P : ι → K[X]} {j : ι}
    (hB : B = {j}) (hprim : ¬ ∃ a : K, ∀ i ∈ B, (P i).eval a = 0)
    (hone : (P j).eval 0 = 1) : P j = 1 := by
  have hd : (P j).degree = 0 := by
    by_contra h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (P j) h
    refine hprim ⟨a, ?_⟩
    rw [hB]
    exact fun i hi => Set.mem_singleton_iff.mp hi ▸ ha
  rw [eq_C_of_degree_eq_zero hd, coeff_zero_eq_eval_zero, hone, map_one]

/-- Both coordinates of a polynomial point of the multiplicative group are constant. -/
theorem torus_constant {p q : K[X]} (h : p*q = 1) : p = C (p.eval 0) := by
  have hu : IsUnit p := isUnit_iff_dvd_one.mpr ⟨q, h.symm⟩
  rw [← coeff_zero_eq_eval_zero]
  exact eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.mp hu)

/-- Variant when the equation is available only after mapping to the function field. -/
theorem torus_constant_of_mul {p q : K[X]}
    (h : algebraMap K[X] K⟮X⟯ p * algebraMap K[X] K⟮X⟯ q = 1) :
    p = C (p.eval 0) := by
  apply torus_constant (q := q)
  apply RatFunc.algebraMap_injective K
  rw [map_mul, map_one, h]

end AmicableBoundedOmega.AffineChart
