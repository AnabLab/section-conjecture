import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing
import SectionConjecture.LogBound.PlaneAnchor.PencilDenominator
import SectionConjecture.LogBound.PlaneAnchor.PlaneStarLift

/-!
# The vertical fibre as an open in forms and times

On the punctured chart the coefficient change has a continuous inverse.
Clear the powers of time in the extra localization instead of requiring
that the frame was defined for every smooth equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients.LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F) (A : Plain E τ)

/-- Put time in slot `none` and the actual coefficients in the remaining slots. -/
def verticalCoordinates (y : A.H.Pt × (line E).H.Pt) : Option τ → ℂ :=
  splice (A.coord y.1) ((line E).coord y.2 ())

/-- The vertical chart of the pencil, including any extra localization at `F`. -/
theorem vertical_product (s : S.H.Pt) (a b : τ → ℂ)
    (c : Hom P.star.U.H A.H) (g : Hom P.star.U.H (line E).H)
    (ht : ∀ x, (line E).coord (g.pt x) () = P.coords x (X none))
    (hc : ∀ x, P.base.pt x = s → ∀ i, A.coord (c.pt x) i =
      a i + P.coords x (X none) * b i + P.coords x (X none) ^ 2 * P.coords x (X (some i))) :
    ∃ (Q : MvPolynomial (Option τ) ℂ)
      (e : {x // P.base.pt x = s} ≃ₜ
        {y : A.H.Pt × (line E).H.Pt // eval (verticalCoordinates A y) Q ≠ 0}),
      ∀ x, (e x).val = (c.pt x.val, g.pt x.val) := by
  let Y := A.H.Pt × (line E).H.Pt
  let w (y : Y) := (line E).coord y.2 ()
  have hw (y : Y) : w y ≠ 0 := ((good_iff E _).mp ((line E).good_coord y.2)).1
  let u (y : Y) := splice
    (fun i => (A.coord y.1 i - a i - w y * b i) / w y ^ 2) (w y)
  have hu : Continuous u := by
    have h : Continuous w :=
      (continuous_apply ()).comp ((line E).continuous_coord.comp continuous_snd)
    apply continuous_pi
    rintro (_ | i)
    · exact h
    · have h' := (continuous_apply i).comp (A.continuous_coord.comp
        (continuous_fst : Continuous (Prod.fst : Y → A.H.Pt)))
      exact ((h'.sub continuous_const).sub (h.mul continuous_const)).div (h.pow 2)
        (fun y => pow_ne_zero _ (hw y))
  obtain ⟨k, Q, hQ⟩ := pencil_denominator s.toRingHom F a b
  have good (y : Y) : eval (verticalCoordinates A y) Q ≠ 0 ↔
      eval₂ s.toRingHom (u y) F ≠ 0 := by
    rw [hQ _ (hw y)]
    exact mul_ne_zero_iff_left (pow_ne_zero _ (hw y))
  let U := {x // P.base.pt x = s}
  let V := {y : Y // eval (verticalCoordinates A y) Q ≠ 0}
  let j (x : U) : Y := (c.pt x.val, g.pt x.val)
  have hj (x : U) (i) : u (j x) i = P.coords x.val (X i) := by
    cases i with
    | none => exact ht x.val
    | some i =>
      change (A.coord (c.pt x.val) i - a i - w (j x) * b i) / w (j x) ^ 2 = _
      rw [div_eq_iff (pow_ne_zero _ (hw (j x))), hc _ x.property, ← ht]
      have tw : w (j x) = (line E).coord (g.pt x.val) () := rfl
      rw [tw]
      ring
  have ok (x : U) : eval (verticalCoordinates A (j x)) Q ≠ 0 := by
    have eq : eval₂Hom s.toRingHom (u (j x)) = P.coords x.val := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · rw [eval₂Hom_C, PlaneChart.coords_C, x.property]
        rfl
      · exact (eval₂_X ..).trans (hj x i)
    apply (good _).mpr
    change eval₂Hom s.toRingHom (u (j x)) F ≠ 0
    rw [eq]
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map
      (P.star.loc.pt x.val).toRingHom).ne_zero
  obtain ⟨f, hf, hb, hx⟩ := P.lift_vertical s (fun y : V => u y.val)
    (hu.comp continuous_subtype_val) (fun y => hw y.val)
    (fun y => (good _).mp y.property)
  have left (x : U) : f ⟨j x, ok x⟩ = x.val := by
    apply P.coords_inj
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · rw [PlaneChart.coords_C, PlaneChart.coords_C, hb, x.property]
    · exact (hx _ _).trans (hj x i)
  have right (y : V) : j ⟨f y, hb y⟩ = y.val := by
    have tw : P.coords (f y) (X none) = w y.val := hx y none
    apply Prod.ext
    · apply A.injective_coord
      funext i
      change A.coord (c.pt (f y)) i = _
      rw [hc _ (hb y), tw, hx y (some i)]
      change a i + w y.val * b i + w y.val ^ 2 *
        ((A.coord y.val.1 i - a i - w y.val * b i) / w y.val ^ 2) = _
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (hw y.val))]
      ring
    · apply (line E).injective_coord
      funext i
      cases i
      exact (ht (f y)).trans tw
  refine ⟨Q, { toFun := fun x => ⟨j x, ok x⟩
               invFun := fun y => ⟨f y, hb y⟩
               left_inv := fun x => Subtype.ext (left x)
               right_inv := fun y => Subtype.ext (right y)
               continuous_toFun := ?_
               continuous_invFun := hf.subtype_mk hb }, fun x => rfl⟩
  exact ((c.pt.continuous.prodMk g.pt.continuous).comp continuous_subtype_val).subtype_mk ok

open PlaneEquation Tangent

/-- The vertical map for the very same projective curve as in the link. -/
theorem PlaneSmoothing.vertical [Current] [Finite ι] {d : ℕ}
    {F : MvPolynomial (Option (Terms d)) S.A} {P : PlaneChart S z F}
    {A : Plain E (Terms d)} {n : Type} [Fintype n] [DecidableEq n]
    {Y : Panel 2 S.H n} {B : PlaneSection P Y} (M : PlaneSmoothing B A) (s : S.H.Pt) :
    ∃ (Q : MvPolynomial (Option (Terms d)) ℂ)
      (e : {x // P.base.pt x = s} ≃ₜ
        {y : A.H.Pt × (line E).H.Pt // eval (verticalCoordinates A y) Q ≠ 0}),
      ∀ x, (e x).val = (M.c.pt x.val, B.g.pt x.val) := by
  apply vertical_product P A s (fun i => s (M.a i)) (fun i => s (M.b i)) M.c B.g.toHom
  · intro x
    obtain ⟨t, rfl⟩ := P.star.U.H.surjective x
    rw [← B.g.loc_lift]
    exact B.coord_eq t
  · intro x hx i
    change x (M.c.ψ (A.X i)) = _
    rw [M.coeff]
    change P.coords x (C (M.a i) + X none * C (M.b i) + X none ^ 2 * X (some i)) = _
    rw [map_add, map_add, map_mul, map_mul, map_pow, PlaneChart.coords_C,
      PlaneChart.coords_C, hx]

end SectionConjecture.LogBound.PlaneAnchor
