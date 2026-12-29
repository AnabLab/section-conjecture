import SectionConjecture.LogBound.LegendreBlock.Parameter

/-!
# The two Legendre maps on one boundary chart

On the face the only restriction is that the base coordinate y be
nonzero. In the open part remove the poles and the preimages of
the two other singular values under both maps. No disjointness of
the removed sections is needed for the logarithmic connection.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open MvPolynomial

variable {E : IntermediateField ℚ ℂ} (c : E)

/-- Denominators in the coordinates w, y. -/
def cuts : MvPolynomial (Option Unit) E :=
  let w := X none
  let y := X (some ())
  let d := 1 + (y-1)*w
  y * d * ((C c*w)^2-1) * ((C c*y*w)^2-d^2)

lemma cuts_face :
    aeval (splice (X (R := E) (σ := Unit)) 0) (cuts c) = X () := by
  simp [cuts, splice]
  ring

/-- The boundary is w = 0. The coefficient c can be chosen after the
base value is known. -/
def chart : BoundaryPair E Unit where
  poly := cuts c
  ne := by
    intro h
    have p := cuts_face c
    rw [h, map_zero] at p
    exact X_ne_zero () p.symm
  zero_ne := by rw [cuts_face]; exact X_ne_zero _

theorem good_chart (z : Option Unit → ℂ) :
    z ∈ (chart c).good ↔
      let w := z none
      let y := z (some ())
      let d := 1 + (y-1)*w
      y ≠ 0 ∧ d ≠ 0 ∧ ((c : ℂ)*w)^2 ≠ 1 ∧ ((c : ℂ)*y*w)^2 ≠ d^2 := by
  change aeval z (cuts c) ≠ 0 ↔ _
  simp [cuts, sub_ne_zero, and_assoc]

theorem good_face (z : Unit → ℂ) : z ∈ (chart c).face.good ↔ z () ≠ 0 := by
  rw [BoundaryPair.good_face, good_chart]
  simp [splice]

variable [FiniteDimensional ℚ E]

namespace Chart

/-- At false the multiplier is constant. At true it is the base coordinate. -/
def multiplier (b : Bool) : (chart c).A :=
  if b then (chart c).X (some ()) else 1

def denom (b : Bool) : (chart c).A :=
  1 + (multiplier c b - 1) * (chart c).X none

def top (b : Bool) : (chart c).A :=
  algebraMap E (chart c).A c * multiplier c b * (chart c).X none

def parameter (b : Bool) : (chart c).A :=
  top c b * Ring.inverse (denom c b)

theorem values (b : Bool) (s : (chart c).H.Pt) :
    let w := (chart c).coord s none
    let y := if b then (chart c).coord s (some ()) else 1
    s (multiplier c b) = y ∧ s (denom c b) = 1 + (y-1)*w ∧
      s (top c b) = (c : ℂ)*y*w := by
  change s.toRingHom _ = _ ∧ s.toRingHom _ = _ ∧ s.toRingHom _ = _
  cases b <;> simp [denom, top, multiplier, Plain.coord]

theorem clear (b : Bool) (s : (chart c).H.Pt) :
    s (multiplier c b) ≠ 0 ∧ s (denom c b) ≠ 0 ∧ s (top c b) ^ 2 ≠ s (denom c b) ^ 2 := by
  have h := (good_chart c _).mp ((chart c).good_coord s)
  obtain ⟨hm, hd, ht⟩ := values c b s
  rw [hm, hd, ht]
  cases b
  · simpa using h.2.2.1
  · exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem denom_unit (b : Bool) : IsUnit (denom c b) :=
  (Plain.unit_hall (chart c).H _).mpr fun s => (clear c b s).2.1

theorem value (b : Bool) (s : (chart c).H.Pt) :
    s (parameter c b) = s (top c b) / s (denom c b) := by
  change s.toRingHom (_ * _) = _
  rw [map_mul, inverse_eval _ (denom_unit c b), div_eq_mul_inv]
  rfl

theorem regular (b : Bool) : IsUnit (parameter c b ^ 2 - 1) := by
  apply (Plain.unit_hall (chart c).H _).mpr
  intro s
  change s.toRingHom (_ ^ 2 - 1) ≠ _
  rw [map_sub, map_one, map_pow, sub_ne_zero]
  change (s (parameter c b))^2 ≠ 1
  rw [value, div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (clear c b s).2.1)]
  exact (clear c b s).2.2

theorem vanishes (b : Bool) (s : (chart c).D.Pt) :
    (chart c).base.pt s (parameter c b) = 0 := by
  rw [value, (values c b _).2.2, BoundaryPair.coord_base]
  simp [splice]

/-- The two parameters actually give maps on the unmarked opens. -/
def map (hc : c ≠ 0) (b : Bool) : Hom (chart c).U (line E).H :=
  (line E).liftHom (chart c).U le_rfl (fun _ => (chart c).loc.ψ (parameter c b)) <|
    ((line E).defined_iff ..).mpr fun x => by
      let s := (chart c).loc.pt x
      rw [good_iff]
      change s (parameter c b) ≠ 0 ∧ s (parameter c b) ^ 2 ≠ 1
      constructor
      · rw [value]
        apply div_ne_zero _ (clear c b s).2.1
        rw [(values c b s).2.2]
        have w : (chart c).coord s none ≠ 0 := by
          rw [show (chart c).coord s = (chart c).open.coord x from (chart c).coord_loc x]
          exact ((chart c).good_open _ |>.mp ((chart c).open.good_coord x)).2
        have y := (clear c b s).1
        rw [(values c b s).1] at y
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hc) y) w
      · have h := ((regular c b).map s.toRingHom).ne_zero
        rw [map_sub, map_one, map_pow, sub_ne_zero] at h
        exact h

theorem map_X (hc : c ≠ 0) (b : Bool) :
    (map c hc b).ψ ((line E).X ()) = (chart c).loc.ψ (parameter c b) :=
  (line E).liftHom_X _ _ _ _ ()

/-- Independent of the choice of lift through the covering space. -/
theorem coord_lift {f : Pass (chart c).U (line E).H} {hc : c ≠ 0} {b : Bool}
    (h : f.toHom = map c hc b) (x : (chart c).U.Mark) :
    coord (f.lift x) = (chart c).loc.pt ((chart c).U.loc x) (parameter c b) := by
  rw [coord, f.eval_lift, RingHom.comp_apply]
  rw [h, map_X]
  rfl

end Chart
end
end SectionConjecture.LogBound.LegendreBlock
