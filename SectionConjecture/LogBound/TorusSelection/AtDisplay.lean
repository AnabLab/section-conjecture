import SectionConjecture.LogBound.TorusSelection.DisplayPrices
import SectionConjecture.LogBound.TorusSelection.DisplayLoops
import SectionConjecture.LogBound.TorusSelection.DisplayTowers
import SectionConjecture.LogBound.SeedEstimates.TowerOn
import SectionConjecture.LogBound.SeedEstimates.TowerShadow

/-!
# The actual request tensors at the common centre

Trmark 95–119 and 155–220. Select one ordered presentation of every
code before the common descent. The comparison for the actual list
is the restriction of that descent to those prescribed origins.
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
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

open SeedEstimates.GeneratingLine

open Ordinary.Requests
open scoped Polynomial

variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    {J : Type} [Finite J]
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    (hz : ∀ x : k, (e.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)


open SeedEstimates SeedEstimates.RootedSweep LegendreBlock Polynomial

variable [Algebra K ℂ] {M : ℕ}
  {L : IntermediateField K ℂ} {H : Centre U (2 * p) K L}
  (plans : ∀ j, DisplayTower s B₀ δ e hz M j)
  (cmp : TupleOrigin.Comparisons B₀ e (fun j => (plans j).origin) H)
  (j : DisplayCode s)

/-- Tensor of the displayed code with the original order of its slots. -/
abbrev displayTensor :=
  Ordinary.GradePresentation.V ((displayAssembly s j).atArcs
    (Ordinary.requests.{0,0} (s j.1).plan (s j.1).allowed j.2).template)

variable {s B₀ δ e hz}

set_option maxHeartbeats 400000 in
/-- Use the descended tuple indexed by this code, keeping the original
directions on its arms. The chart retains all interpolation requests. -/
abbrev atDisplay : CodeSeed σ H.spreadChart (displayTensor s j) :=
  CodeSeed.ofTuple (displayTensor s j) (plans j).centre
    (atCentre plans cmp j (Empty.elim : Empty → B₀.ring)
      Set.finite_empty Set.finite_empty Set.finite_empty)
    (TupleOrigin.onCentre_chart cmp j)

set_option maxHeartbeats 400000 in
/-- Preserve both systems of loops and the determinant of the first
system on the actual chart of each prescribed origin. -/
theorem atDisplay_loops
    (cost : (displayAssembly s j).fee ≤ M)
    (shadow : (plans j).Shadowed) :
    (atDisplay plans cmp j).Q.aux = 1 ∧
      Nonempty ((atDisplay plans cmp j).Loops M (plans j).det) := by
  obtain ⟨_, _, _, bright, anti, _⟩ := (displayAssembly s j).template_data cost
  obtain ⟨front, back, η, _, det, clear, seen⟩ := shadow
  exact CodeSeed.ofTuple_loops (displayTensor s j) (plans j).centre
    (atCentre plans cmp j (Empty.elim : Empty → B₀.ring)
      Set.finite_empty Set.finite_empty Set.finite_empty)
    (TupleOrigin.onCentre_chart cmp j) front back clear seen anti cost bright.1 det

set_option maxHeartbeats 400000 in
/-- Make the table before selecting the translated graph. The input is
the full tensor index, which is inhabited even for the unit code. -/
theorem displays_at_centre (setup : Setup l)
    (present : Nonempty H.Fibre) (cost : ∀ j, (displayAssembly s j).fee ≤ M)
    (shadow : ∀ j, (plans j).Shadowed) :
    Nonempty (∀ j, (atDisplay plans cmp j).Display setup M (plans j).det) := by
  refine ⟨fun j => Classical.choice ?_⟩
  haveI := (displayAssembly s j).nonempty
  obtain ⟨aux, ⟨paths⟩⟩ := atDisplay_loops plans cmp j (cost j) (shadow j)
  exact (atDisplay plans cmp j).display setup paths aux present

variable {setup : Setup l} [Finite H.Fibre]

/-- Use the original desk and code indices, without an extra choice of ordering. -/
abbrev displayedColumns
    (G₀ : ∀ j, (atDisplay plans cmp j).Display setup M (plans j).det)
    (i : J) (c : (s i).plan.tree.Code) :
    StopColumn (Ordinary.Requests.frameAt (s i).plan c) :=
  CodeSeed.Display.column (G₀ ⟨i,c⟩)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
