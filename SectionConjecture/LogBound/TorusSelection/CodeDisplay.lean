import SectionConjecture.LogBound.TorusSelection.CodeChart
import SectionConjecture.LogBound.TorusSelection.JoinedTables
import SectionConjecture.LogBound.SeedEstimates.PinnedStops

/-!
# The display used both at the ledger and at the price menu

Trmark 163–220. Keep a single preliminary tour and the full family
of frame torsors it uses, over the rational chart of the chosen pass.
This precedes the assignment of names in the joint graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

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
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)

open Matrix Polynomial ArchSlice.Wire.ReferenceFeet
local instance displayDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Algebra.IsAlgebraic ℚ k]

/-- The order of choices is fixed before the joint diagram. The frame
is chosen before the visits, and the ledger does not depend on the
windows selected later by the price menu. -/
structure DisplayData (A : Prop) (Model : Type*) (Chart : A → Model → Type*)
    (Frames : ∀ a m, Chart a m → Type*) (Cover : A → Model → Prop)
    (Stops : ∀ a m h, Frames a m h → Type*)
    (Names : ∀ a m h, Frames a m h → Cover a m → Prop) where
  fibre : A
  M : Model
  h : Chart fibre M
  frame : Frames fibre M h
  cov : Cover fibre M
  u : Stops fibre M h frame
  ledger : Names fibre M h frame cov

/-- A single frame for the stop column and every occurrence of the
code on this chart. The cover has degree one over the ordered hall. -/
abbrev Display (a : CodeSeed σ B.spreadChart V₀) (e : Setup l) (n det : ℕ) :=
  DisplayData (Nonempty B.Fibre) a.EmptyModel
    (fun present M => a.OnChart M present)
    (fun _ _ h => Frame h n det)
    (fun present M => IsCoveringMap (id : (a.hallAt M present).Pt → _))
    (fun _ M h F => TowerStops (H := B) σ l.sectionAtZero (fun g : e.Y => g.val) M.D F 1 h.aux)
    (fun present M h F cov => ∀ {Tag : Type} (W : Tag → Set (a.hallAt M present).Pt),
      (⟨(F.cover cov W).C.W, (F.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
        ⟨(a.cageAt M present).W,
          (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm)).pull h.r⟩)

/-- Use the identity covering of the ordered hall, as in
`TowerPlan.cover`. Keep the exact determinant and use the interpolation
request at this centre. Level one is fixed before any order is issued. -/
theorem display [Nonempty I₀] (e : Setup l) {n det : ℕ}
    (p₀ : a.Loops n det) (aux : a.Q.aux = 1) (present : Nonempty B.Fibre) :
    Nonempty (a.Display e n det) := by
  obtain ⟨M, ⟨h⟩⟩ := a.chart_for_stops aux present
  obtain ⟨G, hG⟩ := frame_for_stops h p₀
  obtain ⟨u⟩ := tower_stops (H := B) σ l.sectionAtZero (fun g : e.Y => g.val)
    M.D G 1 present rfl h.aux Function.surjective_id h.extra e.gen
  have cov : IsCoveringMap (id : (a.hallAt M present).Pt → _) := by
    intro x
    apply IsClosedMap.id.isEvenlyCovered_of_openPartialHomeomorph (Set.finite_singleton x)
    intro y _
    exact ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, Set.mem_univ y, rfl⟩
  exact ⟨⟨present, M, h, G, cov, u, hG cov⟩⟩

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
