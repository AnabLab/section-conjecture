import SectionConjecture.LogBound.TorusSelection.StagePlan

/-!
# A vertex on every composite table of a stage plan

Trmark 95–119 and 163–220. Part of #2920 (`gate_lists`): `StagePlan.nonempty_vertex`, which
`GateGoals` (#5329) needs for the nonempty ends of the joined input at a stage.

For plan data `D`, the composite table `D.T` comes with `D.table.matched`: at each seed its
vertices are those of the displayed tour (`CodeSeed.Display.vertices`). A tour has the vertex
`Sum.inl none`, so every `D.T.J t` is nonempty.

## Why the proof is arranged this way

The terms of a plan are very large, with much sharing: the type of `D.table.matched.down t` has
about 6000 distinct subterms, and about `4 * 10 ^ 14` nodes when written as a tree. Two such
terms are compared at once when they are syntactically equal. When they differ in many places,
even only by a beta-redex, the comparison does not finish, and no heartbeat limit stops it. The
direct proof, `CodeSeed.TableAt.nonempty_vertex (D.table.matched.down t)`, is of this kind. So
each step below compares equal terms, or small ones.

* `descentTables.of_agrees` reads a property of the table from the agreement with its frames,
  for an abstract descent. Its arguments here mention only variables, so the unification of
  `CodeSeed.TableAt.nonempty_vertex` inside it is small.
* The parameters of `D.table.towers` come from unfolding `StageTables`, which leaves redexes
  such as `(fun c => StageSlots s σ ε c.B c.δ) u.centres`. The statement that
  `descentTables.of_agrees` returns has them reduced. `beta_reduce` brings both sides to the
  same form before `exact`.
* `D.T` unfolds to `D.table.T` with other auxiliary proofs than those in the type of `D.table`
  (`StagePlan.B._proof_1` for `StageTowers._proof_1`). The check of `D.T = D.table.T` by `rfl`
  is immediate, but that of `Nonempty (D.T.J t) = Nonempty (D.table.T.J t)` does not finish. So
  the last step uses the equation of the two tables, with
  `SeedBase.Tables.nonempty_vertex_congr`.
* The statement is the one that `GateGoals` uses. Hiding it in a `def … : Prop` does not help:
  using such a definition for `∀ t, Nonempty (D.T.J t)` does not finish either.
* The variables of this file are exactly the parameters of `CodeSeed.TableAt` and of
  `StagePlan`. With an unused one in scope, the linter for section variables does not finish on
  this file.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.GeneratingLine

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Clarity.holds

noncomputable section

/-- **A property of the tables of an assembled descent, from the agreement with its frames.**
If `Q` holds for every table that agrees with some frames, whatever the centres, fee bound,
plans and comparison, then it holds for the table of the descent `x` at its own data.

Use this to read `x.matched` when the data of `x` are large terms: `Q` and `hQ` are then
stated on variables. -/
theorem descentTables.of_agrees {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (x : descentTables C T Bound Shadow Sections Comparison Agrees Slots F)
    (Q : ∀ c m t cmp, (F c m t cmp).Tables → Prop)
    (hQ : ∀ c m t cmp G A, (F c m t cmp).agrees G A → Q c m t cmp A) :
    Q x.towers.centres x.towers.M x.towers.plans x.towers.cmp x.T :=
  hQ _ _ _ _ _ _ x.matched.down

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {mₐ : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X mₐ y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}

section Generic

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

/-- **A matched table has a vertex.** At a seed where the table `A` is compared with a display
(`CodeSeed.TableAt`), the vertices of `A` are those of the displayed tour
(`CodeSeed.Display.vertices`), and a tour has the vertex `Sum.inl none`. -/
theorem CodeSeed.TableAt.nonempty_vertex {Λ : Type} [Finite Λ] {O : Λ → VariationTuple}
    {I : Λ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {V : ∀ j, TensorPresentation (O j) (I j)} {N₀ det₀ : Λ → ℕ}
    {D : ∀ j, CodeSeed σ B.spreadChart (V j)} {F : ∀ j, (D j).Display e (N₀ j) (det₀ j)}
    {A : (CodeSeed.base D).Tables e} {t : Λ} (h : CodeSeed.TableAt F A t) :
    Nonempty (A.J t) := by
  obtain ⟨-, ⟨v, -⟩, -⟩ := h
  exact ⟨v (Sum.inl none)⟩

/-- Equal tables have vertices at the same seeds. The hypothesis is an equation of tables,
which is checked at once for the tables of a stage plan. -/
theorem SeedBase.Tables.nonempty_vertex_congr {S : SeedBase B σ} {A A' : S.Tables e}
    (hA : A = A') (h : ∀ t, Nonempty (A'.J t)) : ∀ t, Nonempty (A.J t) := by
  subst hA
  exact h

end Generic

variable {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {σ : k →+* ℂ} {ε : ℝ}
  [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd} [Algebra K ℂ]

namespace StagePlan

variable {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)

/-- `nonempty_vertex` for the table as a field of `D.table`. -/
private theorem nonempty_vertex_table : ∀ t, Nonempty (D.table.T.J t) := by
  have h := descentTables.of_agrees D.table
    (fun _ _ _ _ A => ∀ j, Nonempty (SeedBase.Tables.J A j))
    fun _ _ _ _ _ _ h j => CodeSeed.TableAt.nonempty_vertex (h j)
  beta_reduce at h ⊢
  exact h

/-! `nonempty_vertex` is a `def` rather than a `theorem`, as the results of `PlanArrows.lean`:
writing the `.olean` scans the type of every public theorem (`symbolFrequency`, toolchain
4.34.1), and on this statement the scan does not finish. Definitions are not scanned. -/

set_option linter.defProp false in
/-- **Every composite of plan data has a vertex.** The image of a vertex of its display under
the vertex equivalence of the table (`CodeSeed.Display.vertices`, kept by `D.table.matched`).
Trmark 163–220. -/
@[instance_reducible]
def nonempty_vertex : ∀ t, Nonempty (D.T.J t) := by
  have table : D.T = D.table.T := rfl
  have vertex := D.nonempty_vertex_table
  exact SeedBase.Tables.nonempty_vertex_congr table vertex

end StagePlan

end
end SectionConjecture.LogBound.TorusSelection.Coverage
