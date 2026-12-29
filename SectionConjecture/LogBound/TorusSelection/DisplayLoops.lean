import SectionConjecture.LogBound.TorusSelection.CodeChart

/-!
# Read the shadow on the tuple chosen on the common centre

Trmark 155–220. Use the actual tuple returned at the ordered base.
The two sets of loops were chosen with the tower before descent.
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
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]


open Polynomial Matrix
local instance instLoopTwo : Digit := ⟨2, Nat.prime_two⟩

set_option maxHeartbeats 400000 in
/-- Apply to `atCentre plans cmp j Empty.elim` with the prescribed
origins of `display_towers_for` and `hf := TupleOrigin.onCentre_chart cmp j`.
Take the loop witnesses from `Assembly.tower_shadow` and the bounds
from `Assembly.template_data`. Use `d₀.tuple.anchor` (as in
`tuple_model_early`) to read the shadow at precisely the ordered mark,
and `d₀.aux` and `map_line` to read the auxiliary vertex. -/
theorem CodeSeed.ofTuple_loops {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    {z : E →+* ℂ} {hz : ∀ a, z (f₀ (MvPolynomial.C a)) = σ a}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)
    {c : TupleIndex O → F} (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {P : Formula c (tupleJet O F)} {w : TupleIndex O → E[X]}
    {o₀ : TupleOrigin f₀ (RingHom.id E[X]) (Polynomial.evalRingHom 0) z}
    {lft : o₀.Lift} {s : Set E} {t : Set E[X]} {extra : Set lft.B}
    (d₀ : TupleAt O σ hz (Empty.elim : Empty → E) w s t P o₀ lft extra)
    {f' : MvPolynomial (Fin g) k →+* lft.B} (hf : lft.base.comp f₀ = f')
    {n det d : ℕ} {δ : ℝ} (p₁ : ColumnLoops V d) (p₂ : ColumnLoops V.dual d)
    (clear : ∀ j, ClearLoops (O.B j) (fun i => Sum.elim p₁.path p₂.path i j) δ)
    (shadow : Shadows P {z ∘ Polynomial.evalRingHom 0 ∘ w}
      (tupleLoops hc (Sum.elim p₁.path p₂.path)) δ)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ n) (bright : V.CenteredVariation d)
    (value : det = p₁.M.det.natAbs) :
    (CodeSeed.ofTuple V hc d₀ hf).Q.aux = 1 ∧
      Nonempty ((CodeSeed.ofTuple V hc d₀ hf).Loops n det) := by
  constructor
  · change (o₀.order.line.map lft.incl).aux = 1
    rw [← d₀.M.map_line]
    change d₀.M.D.incl d₀.M.line.aux = 1
    rw [d₀.aux, map_one]
  · rw [← d₀.tuple.anchor] at shadow
    exact ⟨⟨d, p₁, p₂, δ, clear, shadow, anti, cost, bright, value.symm⟩⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
