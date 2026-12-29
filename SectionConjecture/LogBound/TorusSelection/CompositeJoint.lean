import SectionConjecture.LogBound.TorusSelection.CodeDisplay

/-!
# Register all composite codes of the finite displays

Trmark 95–119, 163–220 and trcal 238–258. Choose the frames once
for the whole display family, before a model or an occupied bin.
Use the translated graph with all slot, composite and desk indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 130000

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
local instance jointDisplayDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Algebra.IsAlgebraic ℚ k]


variable {a} {e : Setup l} {n det : ℕ}

/-- Any windows chosen by the price menu give the very same ledger. -/
def Display.Names (d : a.Display e n det) (entry : Σ J, SeedFrames J) : Prop :=
  ∀ {Tag : Type} (W : Tag → Set (a.hallAt d.M d.fibre).Pt),
    (⟨(d.frame.cover d.cov W).C.W, (d.frame.cover d.cov W).toSeedFrames⟩ :
      Σ J, SeedFrames J) = entry

/-- The cover, specialization to the spread, and the centres of the displayed tour. -/
def Display.record (d : a.Display e n det) {Tag : Type}
    (W : Tag → Set (a.hallAt d.M d.fibre).Pt) : LineRecord (Vertex I₀ d.u.tour.m) B.ring :=
  ⟨a.hallAt d.M d.fibre, a.cageAt d.M d.fibre, (d.frame.cover d.cov W).toSeedFrames,
    d.M.D.toSpread, 0, d.u.X.centre⟩

/-- The displayed tour on the actual pullback. The point, names,
order, raw functions, lifts and centres are the original ones. -/
def Display.Reads (d : a.Display e n det) (P : B.chart.Pullback l.sectionAtZero) : Prop :=
  ∃ v : TowerStops (H := B) σ l.sectionAtZero (fun g : e.Y => g.val)
      d.M.D d.frame 1 d.h.aux, v.tour.R.P = P ∧ d.u.SameStops v

/-- A single equivalence of the vertex sets, with the whole specialized
line on all window families and the original point at each vertex. -/
def Display.vertices (d : a.Display e n det) {S : SeedBase B σ}
    (A : S.Tables e) (t : S.Seed) : Prop :=
  ∃ v : Vertex I₀ d.u.tour.m ≃ A.J t,
    (∀ {Tag : Type} (W : Tag → Set (a.hallAt d.M d.fibre).Pt),
      A.record t v = d.record W) ∧ ∀ j,
      (A.tour t).w (v j) = d.u.tour.R.w j ∧
        HEq (A.coord t (v j)) (d.u.X.centre j)

/-- The table keeps the original frame and vertices. A pullback with
the same marked sections reads the very same ordered tour. -/
def Display.atSeed (d : a.Display e n det) {S : SeedBase B σ}
    (A : S.Tables e) (t : S.Seed) : Prop :=
  d.Names (A.ledger t) ∧ d.vertices A t ∧
    ∀ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
      W.w = (A.tour t).w → d.Reads W.P

variable {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    {N₀ det₀ : Λ → ℕ} {D : ∀ j, CodeSeed σ B.spreadChart (V j)}
    (F : ∀ j, (D j).Display e (N₀ j) (det₀ j))

/-- Compare each display with the corresponding summand of the original seed base. -/
def TableAt (A : (base D).Tables e) (t : Λ) : Prop :=
  (F t).atSeed A t

/-- One table for the whole finite family, chosen before the windows. -/
def HasTables : Prop := ∃ A : (base D).Tables e, ∀ t : Λ, TableAt F A t

/-- The table construction is uniform in the displayed tensor data.
The system, order, coefficient field and all vertex indices are those
of the supplied family. -/
def Installs (B : Centre U N K L') (σ : k →+* ℂ) (e : Setup l) : Prop :=
  ∀ {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    {N₀ det₀ : Λ → ℕ} {D : ∀ j, CodeSeed σ B.spreadChart (V j)}
    (F : ∀ j, (D j).Display e (N₀ j) (det₀ j)), HasTables F

/-- Install the preliminary diagram of each displayed tour with the
line of `d.M` and the pass of `d.h`. For the new vertex lifts use
`d.u.lift` with `d.u.sections`. Apply `TowerStops.lists_line` by
`D.toSpread_eq` and `M.holes_eq`, then use `d.ledger` and
`TowerStops.change_cover` on that same chart. No reindexing by degree
or replacement by an isomorphic frame suffices. -/
theorem tables (B : Centre U N K L') (σ : k →+* ℂ) (e : Setup l) : Installs B σ e := by
  sorry

variable {ε : ℝ}
variable {H : Horizontal B} {ι : Type} [Finite ι] (P : ι → H.Desk)
    {T : SeedInput B ε} (Y : SeedSystems T H.emb)
    {D₀ : ∀ j, CodeSeed H.emb B.spreadChart (V j)}
    (G₀ : ∀ j, (D₀ j).Display e (N₀ j) (det₀ j))

/-- Keep the unmodified table data and the record and tour comparisons
from the realization on this same joint diagram. The witness on the right
of the final conjunction is the one consumed by `TableAt` for `Reads`. -/
def JointTables
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) : Prop :=
  ∃ A : (base D₀).Tables e, (∀ t, TableAt G₀ A t) ∧
    ∃ r : (A.diagram (T := T) (ι := ι)).joint.OnCover l.sectionAtZero
        (fun g : e.Y => g.val) H.emb,
      (A.diagram (T := T) (ι := ι)).Translated H.emb i r ∧
      ∃ R : (A.allSystems P Y).Realization r, A.KeepsRecord P Y r R ∧
        ∀ t : Λ, (∀ j, (r.atSeed (.inr (.inr t))).w (.inl j) = (A.tour t).w j) ∧
          ∃ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
            W.P = r.P ∧ W.w = (A.tour t).w

/-- The actual slots, displayed tables and desks are realized together. -/
theorem composite_joint
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (present : Nonempty B.Fibre) :
    JointTables P Y G₀ i := by
  obtain ⟨A, hA⟩ := tables B H.emb e G₀
  exact ⟨A, hA, A.on_joint_record P Y i hi present⟩

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
