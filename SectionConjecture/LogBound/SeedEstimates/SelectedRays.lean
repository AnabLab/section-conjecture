import SectionConjecture.LogBound.SeedCategory.DetectorSharp
import SectionConjecture.LogBound.SeedEstimates.AdmissibleInputs
import SectionConjecture.LogBound.SeedEstimates.SpeedRich

/-!
# Ordinary inputs of the chosen generators on a gauge open

For #2721, trperiod 1129–1155. A generator specifies its system and its
actual pass from the initial desk. Fix one growth term and precision
parameter for that generator, then one bounded detector at the chosen
mark for each order. Either axis of that detector may be used on the
open where its gauge determinant is a unit. The choice precedes all
slopes and the subsequent scale and picks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}

/-- A named family of generators can be specified by the range of its
system and pass pairs. Membership includes the actual pass. -/
abbrev Generators (d : Subtype P) :=
  ∀ X : SystemData, Pass d.1 X.X.H → Prop

/-- One order at the chosen mark, before any slope. The packet template
allows later regauging, keeping the same point comparisons. -/
structure AxisTest {D : Desk K} {X : SystemData} (f : Pass D X.X.H) (m cost k : ℕ) where
  n : FI
  Y : HodgeEstimate n
  w : DetectorData X Y
  bounded : w.SatisfiesBounds m cost k (f.lift D.zero)
  nz : X.X.H.eval (f.lift D.zero) (Detector.denominator w) ≠ 0
  sharp : ∃ b, Y.Sharp b
  packets : PacketsOn w m cost
  windows : EveryWindow Y

/-- The growth term and precision parameter apply to every order. -/
structure DetectorTests {D : Desk K} {X : SystemData} (f : Pass D X.X.H) where
  good : X.X.Good
  t : GrowthTerm
  k : ℕ
  test (m : ℕ) : AxisTest (D := D) (X := X) f m (t.eval m) k

theorem detectorTests [HodgeMetric.Rules] {D : Desk K} (X : SystemData)
    (f : Pass D X.X.H) (hx : X.X.Good) [Nonempty X.X.n] (gw : DetectorFamily X.X.V) :
    Nonempty (DetectorTests (D := D) (X := X) f) := by
  obtain ⟨t, k, h⟩ := fixed_template_windows X hx gw
  have tests : ∀ m, Nonempty (AxisTest (D := D) (X := X) f m (t.eval m) k) := by
    intro m
    obtain ⟨n, Y, w, windows, marks⟩ := h m
    obtain ⟨g, e, bounded⟩ := marks (f.lift D.zero)
    refine ⟨⟨n, regauge Y g e, regaugeData w g e, bounded, ?_, Detector.sharp_bound hx bounded,
      ?_, windows⟩⟩
    · change X.X.H.eval (f.lift D.zero) (g.map (w.j.ψ.comp Y.B.base.ψ)).det ≠ 0
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_ne_zero,
        ← Matrix.isUnit_iff_isUnit_det]
      change IsUnit (((sheet g).map w.j.ψ).map (X.X.H.eval (f.lift D.zero)))
      rw [w.j.eval_matrix]
      exact bounded.boundedGauge.unit
    apply fixed_packet _ (k := k)
    intro s
    obtain ⟨g', e', h'⟩ := marks s
    exact ⟨g', e', h'⟩
  exact ⟨⟨hx, t, k, fun m => Classical.choice (tests m)⟩⟩

variable {d : Subtype P}

/-- Choose the tests once for each member of the generator family. -/
abbrev Tests (N : Generators d) :=
  ∀ X f, N X f → DetectorTests (D := d.1) (X := X) f

theorem tests [HodgeMetric.Rules] (N : Generators d)
    (h : ∀ X f, N X f → X.X.Good ∧ Nonempty X.X.n ∧ DetectorFamily X.X.V) :
    Nonempty (Tests N) := by
  refine ⟨fun X f x => Classical.choice ?_⟩
  obtain ⟨good, ne, gw⟩ := h X f x
  exact detectorTests (D := d.1) X f good gw

variable {N : Generators d}

/-- An occurrence is selected only on the prescribed composite pass, on
one of the two specified axes, inside this very detector's gauge open. -/
inductive Tests.Selected (B : Tests N) :
    ∀ (D : Subtype P) {X : SystemData} {n : FI} {Y : HodgeEstimate n}
      {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A},
      Detector.Ray w f a c → Type 1
  | mk {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)
      {D : Subtype P} (i : d ≤ D) {a : ((B X f x).test m).Y.ι} {c : D.1.A}
      (r : Detector.Ray ((B X f x).test m).w
        (f.comp (Desk.arrow (show d.1 ≤ D.1 from i))) a c)
      (axis : a = ((B X f x).test m).w.t ∨ a = ((B X f x).test m).w.u)
      (unit : IsUnit ((Desk.arrow (show d.1 ≤ D.1 from i)).ψ
        (f.ψ (Detector.denominator ((B X f x).test m).w)))) :
      Tests.Selected B D r

/-- A selected occurrence retains a recoverable origin for use by the
recursion on admissible inputs. -/
def Tests.selection (B : Tests N) : RaySelection P := by
  intro D X n Y w f a c r
  exact Nonempty (Tests.Selected B D r)

variable (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)

/-- Invertibility on the chosen open proves regularity of both formal arms. -/
theorem Tests.admits {D : Subtype P} (i : d ≤ D)
    {a : ((B X f x).test m).Y.ι} {c : D.1.A}
    (r : Detector.Ray ((B X f x).test m).w
      (f.comp (Desk.arrow (show d.1 ≤ D.1 from i))) a c)
    (axis : a = ((B X f x).test m).w.t ∨ a = ((B X f x).test m).w.u)
    (unit : IsUnit ((Desk.arrow (show d.1 ≤ D.1 from i)).ψ
      (f.ψ (Detector.denominator ((B X f x).test m).w)))) :
    admissible d B.selection D r.input :=
  ⟨.pair i r axis (r.regular unit) ⟨.mk x m i r axis unit⟩⟩

/-- Both axes at this slope can be taken on exactly the same open. -/
theorem Tests.admits_both {D : Subtype P} (i : d ≤ D)
    (unit : IsUnit ((Desk.arrow (show d.1 ≤ D.1 from i)).ψ
      (f.ψ (Detector.denominator ((B X f x).test m).w)))) (c : D.1.A) :
    let w := ((B X f x).test m).w
    let g := f.comp (Desk.arrow (show d.1 ≤ D.1 from i))
    ∃ (r : Detector.Ray w g w.t c) (s : Detector.Ray w g w.u c),
      r.Regular ∧ s.Regular ∧ admissible d B.selection D r.input ∧
        admissible d B.selection D s.input := by
  let w := ((B X f x).test m).w
  let g := f.comp (Desk.arrow (show d.1 ≤ D.1 from i))
  obtain ⟨r, s, hr, hs⟩ := Detector.paired w D.1 g unit c
  exact ⟨r, s, hr, hs, B.admits x m i r (.inl rfl) unit, B.admits x m i s (.inr rfl) unit⟩

section Principal

variable {D₀ : Desk K} {d : Subtype (principal D₀)} {N : Generators d}
    (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)

/-- Discharge the speed admission hypothesis for the chosen generator. -/
theorem Tests.admitsSpeed :
    Detector.AdmitsSpeed (admissible d B.selection) ((B X f x).test m).w d f := by
  intro D i c r unit _
  exact B.admits x m i r (.inr rfl) unit

/-- Start above any given principal desk, for example the desk of the
fixed quotient. Retain the prescribed composite pass to the generator
and a single representative of this slope for both axes. -/
theorem Tests.rays_above
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    {T : Desk K} (hT : principal D₀ T) (i : d.1 ≤ T) (b : K) :
    let w := ((B X f x).test m).w
    ∃ (V : Subtype (principal D₀)) (j : T ≤ V.1) (c : V.1.A)
      (r : Detector.Ray w (f.comp (Desk.arrow (i.trans j))) w.t c)
      (s : Detector.Ray w (f.comp (Desk.arrow (i.trans j))) w.u c),
      V.1.val c = b ∧ IsUnit ((Desk.arrow (i.trans j)).ψ (f.ψ (Detector.denominator w))) ∧
      r.Regular ∧ s.Regular ∧ admissible d B.selection V r.input ∧
        admissible d B.selection V s.input := by
  let A := (B X f x).test m
  have nz : f.ψ (Detector.denominator A.w) ≠ 0 := by
    intro e
    apply A.nz
    rw [Pass.eval_lift, RingHom.comp_apply, e, map_zero]
  have nz' := (map_ne_zero_iff _ (principal.transition d.property hT i).injective).mpr nz
  obtain ⟨E, j, hE, u⟩ := principal.inlet hT _ nz'
  obtain ⟨F, l, hF, _, c, hc⟩ := principal.value hK hE b
  have unit : IsUnit ((Desk.arrow (i.trans (j.trans l))).ψ (f.ψ (Detector.denominator A.w))) := by
    rw [Desk.arrow_trans i (j.trans l), Desk.arrow_trans j l]
    exact u.unit.map (Desk.arrow l).ψ
  let V : Subtype (principal D₀) := ⟨F, hF⟩
  have h : d ≤ V := i.trans (j.trans l)
  obtain ⟨r, s, hr, hs, ar, as'⟩ := B.admits_both x m h unit c
  exact ⟨V, j.trans l, c, r, s, hc, unit, hr, hs, ar, as'⟩

/-- Use this same selected detector at every slope in the fraction field. -/
theorem Tests.rich {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)
    (M : Model (admissible d B.selection))
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K) : M.C.Rich :=
  let A := (B X f x).test m
  Detector.principalRich A.w d f M hK A.bounded A.nz (Detector.paired A.w)
    (B.admitsSpeed x m)

end Principal

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
