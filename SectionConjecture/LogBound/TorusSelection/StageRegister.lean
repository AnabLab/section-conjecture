import SectionConjecture.LogBound.TorusSelection.StageOrder
import SectionConjecture.LogBound.SeedBridge.WindowBand
import SectionConjecture.LogBound.TorusSelection.GatePrefix

/-!
# The prefix parameters on the actual display

Trperiod 1233–1256 and trrank 109–116. The choice of a reference
can change the markings. Reserve space for the whole finite family,
at the degree and order fixed before either centre was chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

namespace StageOrder

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
    {ι : Type} [Finite ι] (refs : ι → PreparedTilt.Reference w.display.plan)
    {tests : Set w.display.Ed.1.A}
    (win : ∀ i, w.display.IssuedWindow (w.display.prepared.withOriginal refs i) tests)

/-- Exactly the parameters used by `PrefixChart` at the current stage.
The register includes both flag blocks on the actual target dimension.
The fixed `q` is the common exponent for scalar lengths and coefficients. -/
def PrefixAt (q : ℕ) (room : ℝ)
    (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ) : Prop :=
  ∃ b : w.display.BandAt refs win (2 * f.π.a) q room,
    base a = b.base ∧ P a = b.P ∧ energy a = SectorDisplay.shiftEnergy q ∧
      bound a = b.bound ∧ extra a = b.extra

/-- The functions are needed only at `a`. All five choices come from
the same register. -/
theorem prefix_at (q : ℕ) (room : ℝ) :
    ∃ (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ),
      w.PrefixAt refs win q room base P energy bound extra := by
  have dim : (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim) = 2 * f.π.a := by rw [model_target_dim, two_mul]
  obtain ⟨b⟩ := w.display.band_at refs win dim q room
  exact ⟨fun _ => b.base, fun _ => b.P, fun _ => SectorDisplay.shiftEnergy q,
    fun _ => b.bound, fun _ => b.extra, b, rfl, rfl, rfl, rfl, rfl⟩

/-- The ordinary and reference windows used in the prefix. The reference
family may be chosen on the final cover. Even when the reference index
is empty, the original window remains mandatory. -/
def IssuedPrefix (base : StageAt e → FI) (P : StageAt e → ℕ)
    (energy bound extra : StageAt e → ℝ) : Prop :=
  ∃ (ι : Type) (fi : Finite ι) (refs : ι → PreparedTilt.Reference w.display.plan)
    (tests : Set w.display.Ed.1.A)
    (win : ∀ i, w.display.IssuedWindow (w.display.prepared.withOriginal refs i) tests)
    (q : ℕ) (room : ℝ), letI := fi; w.PrefixAt refs win q room base P energy bound extra

include win in
/-- Choose the parameters for all the supplied charts at once. -/
theorem issued_prefix (q : ℕ) (room : ℝ) :
    ∃ (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ),
      w.IssuedPrefix base P energy bound extra := by
  obtain ⟨base, P, energy, bound, extra, h⟩ := w.prefix_at refs win q room
  exact ⟨base, P, energy, bound, extra, ι, inferInstance, refs, tests, win, q, room, h⟩

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
