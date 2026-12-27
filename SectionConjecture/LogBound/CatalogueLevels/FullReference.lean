import SectionConjecture.LogBound.BoundaryCosts.ReferenceForm
import SectionConjecture.LogBound.CatalogueLevels.JointReading
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ShapeBounds

/-!
# The joint reference at every full reading

Trwindow 118–133 and trcal 153–189. The five tests require only three
depths. Record the form of the recentered ray followed by the two
ancillary expressions in the order used by `JointCast.warm`.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

namespace CatalogueLevels.PhysicalLayer

/-- Already determined by the common list before any schedule or request. -/
def referenceDepth (S : MarkedWires.Shape) (width ε : ℝ) : Test → ℕ
  | .F => (S.format width).levels ε + 2
  | .V => (S.format width).levels ε + 4
  | _ => 1

/-- The outer permutation identifies the ray with the paired pages. -/
def referenceForm (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) (J : ℝ) (j : Test) :
    ResidueForm :=
  .perm (FlagMetric.RayCharts.form J (t * ScaleCap.width) (referenceDepth S width ε j))

/-- The three factors heated before adjoining the two unused mode registers. -/
def jointReference (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) (J : ℝ) (j : Test)
    (x y : ResidueForm) : ResidueForm :=
  .tensor (referenceForm S width ε t J j) (.tensor x y)

/-- The two size estimates for the expression and for its compiled shape. -/
def ReferenceBound (n : ℕ) (f : ResidueForm) : Prop :=
  f.leaves ≤ n ∧ f.temp ≤ (n : ℝ) ∧ (logo f).depth ≤ n ∧ (logo f).bound ≤ (n : ℝ)

/-- After fixing the finite invoices, choose one bound for every pair
of ancillary forms. The bound precedes the lifts, markings and casts. -/
theorem uniform_references (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) (J : ℝ)
    {X Y : Type} [Finite X] [Finite Y] (left : X → ResidueForm) (right : Y → ResidueForm) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Test) (x : X) (y : Y),
      ReferenceBound N (jointReference S width ε t J j (left x) (right y)) := by
  have bound (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
  refine eventually_all.mpr fun j => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  let f := jointReference S width ε t J j (left x) (right y)
  exact (eventually_ge_atTop f.leaves).and ((bound f.temp).and
    ((eventually_ge_atTop (logo f).depth).and (bound (logo f).bound)))

section Entry

variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α η D : ℝ}
  {s : Seeds I M w α}

/-- Read off the forms with the alphabets stored on the seeds. -/
abbrev rayForm (q : Physical.CentreTest s η D) : ResidueForm :=
  @SeedExpr.form _ _ _ q.expr

abbrev movingForm (s : Seeds I M w α) : ResidueForm :=
  @SeedExpr.form _ _ _ (@SeedPreparation.anc _ _ _ _ s.d)

abbrev scalarForm (s : Seeds I M w α) : ResidueForm :=
  @SeedExpr.form _ _ _ (@SeedPreparation.anc _ _ _ _ s.d')

/-- The full reading may be named independently of the particular
register (common or arc) in which the ray was constructed. -/
private def atDistance {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x r : c.fuel.A Z} (l : Link s x η) {n t : ℕ} (hr : ProbeReadings.AtDepth n t r)
    (hd : D = dist x r / (ScaleCap.width * √(Real.log k))) :
    {q : Physical.CentreTest s η D // q.y = l.v ∧
      rayForm q = .perm (FlagMetric.RayCharts.form s.J (t * ScaleCap.width) n)} := by
  subst D
  exact ⟨l.test hr, Link.test_y l hr, Link.test_form l hr⟩

/-- The reference input to the warm installation, for any reading
with the prescribed ray form and two issued invoices. -/
theorem reference_bound {S : MarkedWires.Shape} {width ε J : ℝ} {t K : ℕ}
    {X Y : Type} {left : X → ResidueForm} {right : Y → ResidueForm}
    (hb : ∀ (j : Test) (x : X) (y : Y),
      ReferenceBound K (jointReference S width ε t J j (left x) (right y)))
    (q : Physical.CentreTest s η D) {j : Test}
    (hq : rayForm q = referenceForm S width ε t s.J j)
    (hJ : s.J = J ∧ s.J' = J)
    (hx : ∃ x, movingForm s = left x) (hy : ∃ y, scalarForm s = right y) :
    rayForm q = referenceForm S width ε t s.J' j ∧
      ReferenceBound K (.tensor (rayForm q) (.tensor (movingForm s) (scalarForm s))) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  rw [hq, hJ.1, hJ.2, hx, hy]
  exact ⟨rfl, hb j x y⟩

end Entry

end CatalogueLevels.PhysicalLayer

open CatalogueLevels.PhysicalLayer

namespace Plant.Linked

variable {k η α ε : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}
  {Z W : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
  [PeriodBounds.Alphabet W] [AddCommGroup W]
  {common : Γ → a.c.fuel.A Z} {arc : Γ → a.c.fuel.A W}

/-- At one index the two actual products suffice, with the five
ordinary ray witnesses and their distances. Keep the nominated scalar
endpoint and the form of the installed ray on every marking. -/
theorem exists_readings (P : Linked a w α η m e common arc) (hΓ : Nonempty Γ) (hη : 0 < η)
    {S : MarkedWires.Shape} {width : ℝ} {t : ℕ}
    {F E G : a.c.fuel.A Z} {V : Request h d → a.c.fuel.A Z} {H : a.c.fuel.A W}
    (rays : ProbeReadings.AtDepth (referenceDepth S width ε .F) t F ∧
      ProbeReadings.AtDepth 1 t E ∧ ProbeReadings.AtDepth 1 t G ∧
      (∀ ν, ProbeReadings.AtDepth (referenceDepth S width ε .V) t (V ν)) ∧
      ProbeReadings.AtDepth 1 t H)
    (X : Request h d → Test → Γ → ℝ)
    (hx : ∀ ν x,
      X ν .F x = dist (common x) F / (ScaleCap.width * √(Real.log k)) ∧
      X ν .E x = dist (common x) E / (ScaleCap.width * √(Real.log k)) ∧
      X ν .graph x = dist (common x) G / (ScaleCap.width * √(Real.log k)) ∧
      X ν .V x = dist (common x) (V ν) / (ScaleCap.width * √(Real.log k)) ∧
      X ν .H x = dist (arc x) H / (ScaleCap.width * √(Real.log k))) :
    ∃ R : Readings a P.1 e X η, ∀ ν j x b,
      R.target ν j x b = Link.endpoint j (P.2 ν j x b).1 ∧
      rayForm (R.test ν j x b) = referenceForm S width ε t (P.1.seed ν j x b).J j := by
  let entry (ν : Request h d) (j : Test) (x : Γ) (b : Fin (m ν j)) :
      {q : Physical.CentreTest (P.1.seed ν j x b) η (X ν j x) //
        q.y = Link.endpoint j (P.2 ν j x b).1 ∧
        rayForm q = referenceForm S width ε t (P.1.seed ν j x b).J j} := by
    have he := hx ν x
    let l := (P.2 ν j x b).1
    cases j with
    | F => exact atDistance l rays.1 he.1
    | E => exact atDistance l rays.2.1 he.2.1
    | graph => exact atDistance l rays.2.2.1 he.2.2.1
    | V => exact atDistance l (rays.2.2.2.1 ν) he.2.2.2.1
    | H => exact atDistance l rays.2.2.2.2 he.2.2.2.2
  let R : Readings a P.1 e X η :=
    ⟨hΓ, hη, fun ν j x b => (P.2 ν j x b).2,
      fun ν j x b => Link.endpoint j (P.2 ν j x b).1,
      fun ν j x b => ⟨(entry ν j x b).1, (entry ν j x b).2.1⟩⟩
  exact ⟨R, fun ν j x b => ⟨rfl, (entry ν j x b).2.2⟩⟩

end Plant.Linked
end SectionConjecture.LogBound
end
