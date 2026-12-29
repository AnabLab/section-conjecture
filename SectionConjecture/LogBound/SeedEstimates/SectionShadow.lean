import SectionConjecture.LogBound.SeedEstimates.TowerShadow
import SectionConjecture.LogBound.SeedEstimates.TuplePorts

/-!
# Retain the arithmetic sections of each ordered tower

Trmark 189–211. Use the same face maps in the equations and in the
arithmetic transport. The two loop systems are fixed on those equations
before taking the common centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

open VariationTuple

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (u : Assembly q a)
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing L] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* L)

local notation "A₀" => u.atArcs q.template
local notation "O₀" => GradePresentation.O (u.atArcs q.template)
local notation "V₀" => GradePresentation.V (u.atArcs q.template)
local notation "Y₀" => fun ℓ p' => u.atArcs (q.arcsAt ℓ p')


variable {σ hz h u}

/-- The original sections provide both the prescribed equations, including
all their chosen arcs, and the turn of every arithmetic return. -/
def TowerPlan.HasSections {M : ℕ} (t : TowerPlan (p := p) (e := e) u σ hz h M) : Prop :=
  ∃ (dp : SectionPorts E.1 (O₀))
    (read : ∀ ℓ (w : EmbeddingReturn E.1), ReadsOn (V₀) (dp.arcs w.y) (u.atArcs (q.arcsAt ℓ w)).V),
    t.eqs = dp.equations (A := (A₀)) (X := (Y₀)) read ∧
    ∀ w, Motion.liftTurn ((V₀).tr (dp.route w)) = (s.shot w).move 0

variable (u σ hz h)

set_option maxHeartbeats 400000 in
/-- Choose the tower from the sections which witness the turn, and
retain the two loop families at that very presentation. -/
theorem Assembly.section_shadow {M : ℕ} (cost : u.fee ≤ M)
    (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ t : TowerPlan (p := p) (e := e) u σ hz h M, t.Shadowed ∧ t.HasSections := by
  obtain ⟨dp, read, turn⟩ := u.carries q.template
  let v := dp.equations (A := (A₀)) (X := (Y₀)) read
  obtain ⟨t, eqs, shadow⟩ := u.tower_shadow σ hz h v cost hf hp he y hy
  exact ⟨t, shadow, dp, read, eqs, turn⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
