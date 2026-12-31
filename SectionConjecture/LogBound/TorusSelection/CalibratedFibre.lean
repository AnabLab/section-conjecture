import SectionConjecture.LogBound.TorusSelection.WindowSelection
import SectionConjecture.LogBound.TorusSelection.StageCalibration
import SectionConjecture.LogBound.TorusSelection.StagePlanOK
import SectionConjecture.LogBound.SeedBridge.MarkedOrigin
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The calibrated windows at one prescribed origin

Every member of the finite list has a window on the actual desk.
The unchanged display uses the original mark. Each embedding over the
desk field has a matching rebase at the same prescribed point of the
fibre, with the common exponential on all the sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

/-- The equality is on the abelian point, including for a point of a
different component. Only the selected mark is used for the logarithm. -/
def FibreAgreement {k : Type} [Field k] {F : IntermediateField ℚ ℂ}
    (D : Desk F) {Y I : Type} (read : I → D.A →+* k)
    (left right : D.Mark → Y) (v₀ : I) (ψ : k →+* ℂ) (o : D.Mark) : Prop :=
  D.eval o = ψ.comp (read v₀) ∧
    (∀ v, JetChart.OverGround D (ψ.comp (read v))) ∧
    ∀ v y, D.eval y = ψ.comp (read v) → left o = right y

open Filter

/-- Apply to the last clause of `Covers`. Only the finite rebase
index is chosen on the sample. All windows are already fixed. -/
theorem StageCalibration.match_on_sample {J T : Type} [Finite J] {ok : T → Prop} {hit : T → J → Prop}
    (cover : ∀ t, ok t → ∃ j, hit t j) (ν : ℕ → T) (U₀ : Ultrafilter ℕ)
    (hν : ∀ᶠ n in U₀.toFilter, ok (ν n)) :
    ∃ j, ∀ᶠ n in U₀.toFilter, hit (ν n) j :=
  (Ultrafilter.eventually_exists_iff (f := U₀) (P := fun j n => hit (ν n) j)).mp
    (hν.mono fun n hn => cover (ν n) hn)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K]

  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ}
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedBridge AbelianPanel Filter

attribute [local instance] Clarity.holds
variable [Tangent.Current] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K ℂ]
variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

    {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)

namespace StageCalibration

variable (cal : StageCalibration w)
    (P : w.toPlan.B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover w.toPlan.B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover w.toPlan.B.ring))
    (mark : Option cal.ι → w.display.Ed.1.Mark)

set_option quotPrecheck false in
local notation "pass₀" =>
  A.p.comp (A.f.comp (O.g.comp (Desk.arrow (show O.D ≤ w.display.Ed.1 from w.display.le))))

set_option maxHeartbeats 400000 in
/-- Compare all sheets using the same logarithm at the selected rebase. -/
def Matches (ψ : k →+* ℂ) (i : cal.ι) : Prop :=
  FibreAgreement w.display.Ed.1
    (fun v : w.toPlan.B.Fibre => v.toRingHom.comp w.toPlan.δ)
    (fun z => A.E.total.exp (AbelianPanel.base A.H) (A.L ((pass₀).lift z)))
    (fun y => atMark A.E.total A.Z ((pass₀).lift y))
    (P.fibreEquiv w.toPlan.B.ring u₀) ψ (mark (some i))

set_option maxHeartbeats 400000 in
/-- AtOrigin includes both legs, every allowed basis, the log gate and ranks
on the same issued window. Use the original mark at none. -/
def Covers (ground : w.display.Ed.1.E →+* k) : Prop :=
  (∀ x, algebraMap k ℂ (ground x) = x.val) ∧
  mark none = w.toPlan.m (P.fibreEquiv w.toPlan.B.ring u₀) ∧
  (∀ i, w.display.AtOrigin (P := P) (w.display.prepared.withOriginal cal.refs i)
    (mark i) cal.tests (cal.win i) w.toPlan.δ w.x O.closed) ∧
  ∀ ψ : k →+* ℂ, ψ.comp ground = algebraMap w.display.Ed.1.E ℂ →
    ∃ i, cal.Matches O w P u₀ mark ψ i

end StageCalibration
end
end SectionConjecture.LogBound.TorusSelection.Coverage
