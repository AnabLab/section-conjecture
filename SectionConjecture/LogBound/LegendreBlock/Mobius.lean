import SectionConjecture.LogBound.LegendreBlock.Chart

/-!
# Logarithmic derivatives of the two parameters

Along the boundary the two d log w coefficients agree. Along the
base they differ by d log y. These identities hold in the marked
frames for every lift of the two maps.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Chart

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open KaehlerDifferential

theorem ratio {c : ℂ} {w y : ℂ → ℂ} {w' y' : ℂ} (hc : c ≠ 0)
    (hw : w 0 ≠ 0) (hy : y 0 ≠ 0) (hd : 1+(y 0-1)*w 0 ≠ 0)
    (dw : HasDerivAt w w' 0) (dy : HasDerivAt y y' 0)
    {t : ℂ → ℂ} {t' : ℂ} (dt : HasDerivAt t t' 0)
    (eq : ∀ z, t z = c*y z*w z / (1+(y z-1)*w z)) :
    t' / t 0 =
      w' / w 0 * (1+(y 0-1)*w 0)⁻¹ +
      y' * ((1-w 0) * (y 0)⁻¹ * (1+(y 0-1)*w 0)⁻¹) := by
  have f := ((dy.const_mul c).mul dw).div (((dy.sub_const 1).mul dw).const_add 1) hd
  rw [funext eq] at dt
  rw [dt.unique f, eq]
  simp only [Pi.mul_apply]
  field_simp
  ring

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (c : E)

/-- The coefficients with respect to dw/w and dy. -/
def coeff (b : Bool) (i : Option Unit) : (chart c).A :=
  match i with
  | none => Ring.inverse (denom c b)
  | some _ => if b then (1-(chart c).X none) * Ring.inverse (multiplier c b) *
      Ring.inverse (denom c b) else 0

theorem mult_unit (b : Bool) : IsUnit (multiplier c b) :=
  (Plain.unit_hall (chart c).H _).mpr fun s => (clear c b s).1

theorem coeff_face (b : Bool) (s : (chart c).D.Pt) :
    (chart c).base.pt s (coeff c b none) = 1 := by
  change ((chart c).base.pt s).toRingHom (Ring.inverse _) = _
  rw [inverse_eval _ (denom_unit c b)]
  change ((chart c).base.pt s (denom c b))⁻¹ = _
  rw [(values c b _).2.1, BoundaryPair.coord_base]
  simp [splice]

theorem formula {f : Pass (chart c).U (line E).H} {hc : c ≠ 0} {b : Bool}
    (h : f.toHom = map c hc b) (x : (chart c).U.Mark) :
    let w := (chart c).U.eval x ((chart c).open.X none)
    let y := if b then (chart c).U.eval x ((chart c).open.X (some ())) else 1
    coord (f.lift x) = (c : ℂ)*y*w / (1+(y-1)*w) := by
  rw [coord_lift c h, value, (values c b _).2.2, (values c b _).2.1, BoundaryPair.coord_loc]
  rfl


theorem eval_form (b : Bool) (g : Plot (chart c).U) :
    let s := (chart c).loc.pt ((chart c).U.loc (g.pt 0))
    let w := (chart c).coord s none
    let dw := g.hit (D ℚ _ ((chart c).open.X none))
    let dy := if b then g.hit (D ℚ _ ((chart c).open.X (some ()))) else 0
    form (B := chart c) (coeff c b) g =
      dw / w * (s (denom c b))⁻¹ +
      dy * ((1-w) * (s (multiplier c b))⁻¹ * (s (denom c b))⁻¹) := by
  intro s w dw dy
  have eq : w = (chart c).U.eval (g.pt 0) ((chart c).open.X none) := by
    unfold w s
    rw [BoundaryPair.coord_loc]
    rfl
  have h : s (coeff c b none) = (s (denom c b))⁻¹ :=
    inverse_eval s.toRingHom (denom_unit c b)
  rw [form, Fintype.sum_option]
  simp only [Fintype.sum_unique, Option.elim_none, Option.elim_some, div_one]
  rw [← eq, h]
  congr 1
  cases b
  · change _ * s.toRingHom 0 = 0 * _
    rw [map_zero, mul_zero, zero_mul]
  · change _ * s.toRingHom ((1-(chart c).X none) * Ring.inverse (multiplier c true) *
        Ring.inverse (denom c true)) = _
    rw [map_mul, map_mul, map_sub, map_one, inverse_eval _ (mult_unit c true),
      inverse_eval _ (denom_unit c true)]
    rfl

/-- The logarithmic lift for either parameter. -/
def data {f : Pass (chart c).U (line E).H} {hc : c ≠ 0} {b : Bool}
    (h : f.toHom = map c hc b) : Parameter (chart c) f where
  t := parameter c b
  unit := regular c b
  zero := vanishes c b
  value := coord_lift c h
  u := coeff c b
  logder g := by
    let s := (chart c).loc.pt ((chart c).U.loc (g.pt 0))
    have hw := ((chart c).good_open _ |>.mp ((chart c).open.good_coord
      ((chart c).U.loc (g.pt 0)))).2
    have hy := (clear c b s).1
    have hd := (clear c b s).2.1
    have hm := (values c b s).1
    have he := (values c b s).2.1
    rw [hm] at hy
    rw [he] at hd
    have es : (chart c).coord s = (chart c).open.coord ((chart c).U.loc (g.pt 0)) :=
      (chart c).coord_loc _
    rw [es] at hy hd
    let y := fun z => if b then (chart c).U.eval (g.pt z) ((chart c).open.X (some ())) else 1
    have dy : HasDerivAt y
        (if b then g.hit (D ℚ _ ((chart c).open.X (some ()))) else 0) 0 := by
      cases b
      · exact hasDerivAt_const _ _
      · exact g.der _
    rw [eval_form, he, hm, es]
    exact ratio (c := (c : ℂ)) (by exact_mod_cast hc) hw hy hd (g.der _) dy
      ((f.plot g).der _) (fun z => formula c h (g.pt z))

end
end SectionConjecture.LogBound.LegendreBlock.Chart
