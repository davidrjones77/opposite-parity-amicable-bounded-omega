import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems

/-!
# Local heights at a single place

For OpenAI's weak metrics (`HeightMetric`) we define the local height of a section,
`lam m s x v = price_v(x) − log |s(x)|_v`, and prove the facts used for the proximity input
Used for the proximity estimate: it is bounded below where the section does not vanish, additive on products,
independent of the metric up to a `PlaceBound`, bounded above by the coordinates of a
generating family, and the global height dominates a single place up to a constant.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace AmicableBoundedOmega.LocalHeight

variable {X : Scheme.{0}} {L M : X.Line}

/-- Local height of a section: `price − log |s|`. -/
noncomputable def lam (m : HeightMetric L) (s : X.Raw) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (v : Place F) : ℝ :=
  m.price x v - Real.log (v.abv (x.eval s))

lemma eval_ne_zero_of_isUnit {s : X.Raw} {F : Type} [Field F] [NumberField F] (x : X.pt F)
    (h : IsUnit (s x.support)) : x.eval s ≠ 0 :=
  (h.map x.evalOs).ne_zero

/-- Additivity on products. -/
lemma lam_mul (l : HeightMetric L) (m : HeightMetric M) (s t : X.Raw)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F)
    (hs : x.eval s ≠ 0) (ht : x.eval t ≠ 0) :
    lam (l.mul m) (s * t) x v = lam l s x v + lam m t x v := by
  have hs' : v.abv (x.eval s) ≠ 0 := (v.abv.pos hs).ne'
  have ht' : v.abv (x.eval t) ≠ 0 := (v.abv.pos ht).ne'
  simp only [lam, map_mul, Real.log_mul hs' ht']
  change (l.price x v + m.price x v) - _ = _
  ring

/-- Transport of a metric along an equality of lines. -/
def cast (h : L = M) (m : HeightMetric L) : HeightMetric M := h ▸ m

lemma cast_price (h : L = M) (m : HeightMetric L) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (v : Place F) : (cast h m).price x v = m.price x v := by
  subst h; rfl

lemma lam_cast (h : L = M) (m : HeightMetric L) (s : X.Raw) {F : Type} [Field F]
    [NumberField F] (x : X.pt F) (v : Place F) : lam (cast h m) s x v = lam m s x v := by
  simp only [lam, cast_price]

/-- Metric powers `L^(n+1)`. -/
noncomputable def mpow (m : HeightMetric L) : (n : ℕ) → HeightMetric (L ^ (n + 1))
  | 0 => cast (pow_one L).symm m
  | n + 1 => cast (pow_succ L (n + 1)).symm ((mpow m n).mul m)

lemma lam_mpow (m : HeightMetric L) (s : X.Raw) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (v : Place F) (hs : x.eval s ≠ 0) (n : ℕ) :
    lam (mpow m n) (s ^ (n + 1)) x v = (n + 1) * lam m s x v := by
  induction n with
  | zero => simp [mpow, lam_cast]
  | succ n ih =>
    rw [mpow, lam_cast, pow_succ s (n + 1), lam_mul _ _ _ _ x v (by rw [map_pow]; exact pow_ne_zero _ hs) hs,
      ih]
    push_cast; ring

section Uniform

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K] (π : X ⟶ Sp K) [IsProper π]
include S π

/-- The local height of a regular section is bounded below where it does not vanish. -/
lemma lam_lower (m : HeightMetric L) {s : X.Raw} (hs : L.Reg s) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      x.eval s ≠ 0 → -C v.base ≤ lam m s x v := by
  obtain ⟨C, hC⟩ := m.uniform_upper S π hs
  exact ⟨C, fun x v hx => by have := hC x v hx; unfold lam; linarith⟩

/-- Two metrics on one line agree up to a `PlaceBound`. -/
lemma price_near (m₁ m₂ : HeightMetric L) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      |m₁.price x v - m₂.price x v| ≤ C v.base := by
  refine S.uniform π (fun x v b => |m₁.price x v - m₂.price x v| ≤ b)
    (fun _ _ _ _ le h => h.trans le) ?_
  intro I u F _ _ x v c hc
  obtain ⟨t, ht⟩ := L.exists_frame' c
  have ht' := Pi.isUnit_iff.mp t.isUnit c
  obtain ⟨C₁, h₁⟩ := m₁.near hc ht ht'
  obtain ⟨C₂, h₂⟩ := m₂.near hc ht ht'
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with i hi hj
  rw [Finsupp.add_apply]
  calc |m₁.price (x i) (v i) - m₂.price (x i) (v i)|
      ≤ |m₁.price (x i) (v i) - Real.log ((v i).abv ((x i).eval t))| +
        |m₂.price (x i) (v i) - Real.log ((v i).abv ((x i).eval t))| := by
        rw [abs_sub_comm (m₂.price _ _)]; exact abs_sub_le _ _ _
    _ ≤ _ := add_le_add hi hj

/-- The local height of a member of a generating family is at most the log of the
largest coordinate ratio, up to a `PlaceBound`. -/
lemma lam_upper {ι : Type} [Finite ι] {s : ι → X.Raw} (m : HeightMetric L)
    (hs : L.Generates s) :
    ∃ D : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      m.price x v - Real.log (v.abvMax (fun j => x.eval (s j))) ≤ D v.base :=
  S.uniform π
    (fun x v b => m.price x v - Real.log (v.abvMax (fun j => x.eval (s j))) ≤ b)
    (fun _ _ _ _ le h => le_trans h le) (by
      intro I u F _ _ x v c hc
      obtain ⟨j, hj⟩ := hs.exists_isUnit c
      obtain ⟨E, hE⟩ := m.frame hc (hs.reg j c) hj
      refine ⟨E, ?_⟩
      filter_upwards [hE, hc.eventually_ne (hs.reg j c) hj] with i hi hn
      exact (sub_le_sub_left (Real.log_le_log ((v i).abv.pos hn)
        ((v i).le_abvMax (Set.finite_range fun k => (x i).eval (s k)) j)) _).trans
          (abs_le.mp hi).2)

end Uniform

/-- The global height dominates the local height at any one place. -/
lemma lam_le_height (m : HeightMetric L) (s : X.Raw) (C : PlaceBound)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (_hx : x.eval s ≠ 0)
    (hC : ∀ v : Place F, -C v.base ≤ lam m s x v) (v₀ : Place F) :
    v₀.weight * (lam m s x v₀ + C v₀.base) ≤ m.height x + ∑ᶠ b, C b := by
  let g1 : Place F → ℝ := fun v => v.weight * m.price x v
  let g2 : Place F → ℝ := fun v => v.weight * Real.log (v.abv (x.eval s))
  let g3 : Place F → ℝ := fun v => v.weight * C v.base
  have h1 : Function.HasFiniteSupport g1 := (m.finite_price x).mul_right Place.weight
  have h2 : Function.HasFiniteSupport g2 :=
    (Place.hasFiniteSupport_log (x.eval s)).mul_right Place.weight
  have h3 : Function.HasFiniteSupport g3 :=
    (Place.hasFiniteSupport_base (K := F) C.hasFiniteSupport).mul_right Place.weight
  have h12 : Function.HasFiniteSupport fun v => g1 v - g2 v := h1.sub h2
  let f : Place F → ℝ := fun v => v.weight * (lam m s x v + C v.base)
  have hf_eq : f = fun v => (g1 v - g2 v) + g3 v := by
    funext v; simp only [f, g1, g2, g3, lam]; ring
  have hf : Function.HasFiniteSupport f := by rw [hf_eq]; exact h12.add h3
  have h0 : ∀ v, 0 ≤ f v := fun v =>
    mul_nonneg v.weight_pos.le (by have := hC v; linarith)
  have hle := single_le_finsum v₀ hf h0
  have e : ∑ᶠ v, f v = m.height x + ∑ᶠ b, C b := by
    rw [hf_eq, finsum_add_distrib h12 h3, finsum_sub_distrib h1 h2]
    have p2 : ∑ᶠ v, g2 v = 0 := Place.product_formula (x.eval s)
    have p3 : ∑ᶠ v, g3 v = ∑ᶠ b, C b := Place.weighted_base F C.hasFiniteSupport
    rw [p2, p3, sub_zero]
    rfl
  exact hle.trans e.le

end AmicableBoundedOmega.LocalHeight
