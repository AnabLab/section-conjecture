import SectionConjecture.LogBound.SeedEstimates.FuelMoves
import SectionConjecture.LogBound.TorusSelection.PlanArrows
import SectionConjecture.LogBound.TraceCharts.DisplayedHot

/-!
# The ordinary endpoint of a hot arrow on the realized plan

Trmark 188–211. Read the ordered tower on the very factor chosen by the
plan, using the common placement and its original map to the spread.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open LevelTorsors HodgeBounds PuiseuxBounds Tangent
open HodgeBounds.FourierGates SeedEstimates.RootedSweep SeedEstimates.RootedSweep.RoomCap
open SeedEstimates.GeneratingLine SeedEstimates.CuspLine
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
open scoped Grid

attribute [local instance] Clarity.holds

namespace Horizontal.Sources


variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {d₀ D : Subtype P} {Ng : Generators d₀} {Ts : Tests Ng}
  {s : LivePlan (admissible d₀ Ts.selection) D} {h d R₀ : ℕ}
  {Fl : ModuleFlag K₀ (PeriodFlags.Ix h d R₀)} {Yp : Panel 2 D.1 (PeriodFlags.Ix h d R₀)}
  {pl : CentralPlan (admissible d₀ Ts.selection) D Yp Fl s} {a : DisplayColumns pl}
  {ι : Type} [Finite ι] {A : Sources (admissible d₀ Ts.selection) D ι} {H : Horizontal B}
  {E : H.Placement D.1} {S : SeedInput B ε} {Y : SeedSystems S H.emb}
  {r : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).joint.OnCover l.sectionAtZero
    (fun g : e.Y => g.val) H.emb}
  (R : (A.systemsWith E (planFrames a) Y).Realization r)

omit [Algebra.IsAlgebraic ℚ k] in
/-- The left leg of the hot block uses the pass of the fuel occurrence
in the middle diagram. Its system reads the turn of that input at zero. -/
theorem fuel_source (c : s.plan.tree.Code) :
    let n := s.plan.fuelNode c
    let i := planSlot (s := s) (S := S) (H := H) (ι := ι) (.inl n)
    let pass := A.deskPass E (planFrames a) Y R (.inr (.inl n))
    let left := (R.base i).ψ
    let X := (s.plan.nodeVertex planInputs n).system
    pass.ψ = (R.lines.line i).cage.baseHom.ψ.comp left ∧
    (R.lines.line i).M.D.toSpread.comp left = H.spec.comp E.ψ ∧
    X.Integral ∧ (R.frames i).system = X.pull pass ∧
    ∀ q : EmbeddingReturn D.1, HEq (q.move X) (((s.plan.tree.input c).2.shot q).move 0) := by
  let n := s.plan.fuelNode c
  exact ⟨A.deskPass_ψ E (planFrames a) Y R (.inr (.inl n)),
    A.spread_base E (planFrames a) Y R (.inr (.inl n)),
    (s.plan.nodeVertex planInputs n).integral,
    A.frames_system_deskPass E (planFrames a) Y R (.inr (.inl n)),
    s.plan.fuel_moves planInputs c⟩

variable {R}
  [Fintype (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [DecidableEq (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [∀ i, Fintype (Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth i))]
  [∀ i, DecidableEq (Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth i))]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  {L₀ : Region}
  (V : R.lines.VertexSeats levels (planSlot (s := s) (S := S) (H := H) (ι := ι)) L₀.len)
  (c : s.plan.tree.Code)

set_option maxHeartbeats 400000 in
/-- Install the sections on the ordinary factor already chosen for the plan.
The two level inequalities come from that factor and the displayed table. -/
def fuelDisplay {v₂ : Σ i, Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth i)}
    (b : R.lines.DisplayedRow R.frames levels e₀ he₀
      (V.vertex (.inl (s.plan.fuelNode c))) v₂ L₀.len)
    (dp : SectionPorts D.1 b.Fc.O)
    (arm_eq : ∀ i (arm : Arm (rooted b.Fc.C b.Fc.G.cusp b.ℓ.d) (b.Fc.O.B i) b.ℓ.d),
      (projection b.Fc.C b.Fc.G.cusp b.ℓ.d).comp (b.Fc.f i).ψ = arm.sq.openMap →
      b.spread.comp arm.sq.face = (H.spec.comp E.ψ).comp (dp.face i).ψ)
    (turn : ∀ q, HEq (Motion.liftTurn (b.Fc.A.tr (dp.route q)))
      (((s.plan.tree.input c).2.shot q).move 0))
    (bound : L₀.len ≤ b.tp.n)
    (disk : SeedLines.DisplayedDisk b.Fc dp
      ((A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.fuelNode c)))).lift b.s₁)
      (b.σ₀.comp b.tp.β)) :
    R.lines.DisplayedHot R.frames levels e₀ he₀
      (V.vertex (.inl (s.plan.fuelNode c))) v₂ L₀.len := by
  have data := fuel_source R c
  refine ⟨b,
    ⟨dp, A.deskPass E (planFrames a) Y R (.inr (.inl (s.plan.fuelNode c))),
      (R.base (V.vertex (.inl (s.plan.fuelNode c))).1).ψ,
      (s.plan.nodeVertex planInputs (s.plan.fuelNode c)).system⟩,
    data.1, ?_, data.2.2.1, data.2.2.2.1, ?_, V.le (.inl (s.plan.fuelNode c)),
    le_trans bound (le_of_eq b.level), bound, disk⟩
  · intro i arm h
    exact (arm_eq i arm h).trans (congrArg (fun f => f.comp (dp.face i).ψ) data.2.1.symm)
  · exact fun q => eq_of_heq ((turn q).trans (data.2.2.2.2 q).symm)

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
