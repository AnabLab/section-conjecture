import SectionConjecture.LogBound.TorusSelection.CodeDisplay

/-!
# Register all composite codes of the finite displays

Trmark 95–119, 163–220 and trcal 238–258. Choose the frames once
for the whole display family, before a model or an occupied bin.
Use the translated graph with all slot, composite and desk indices.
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

variable {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    {N₀ det₀ : Λ → ℕ} {D : ∀ j, CodeSeed σ B.spreadChart (V j)}
    (F : ∀ j, (D j).Display e (N₀ j) (det₀ j))

/-- Install the preliminary diagram of each displayed tour with the
line of `d.M` and the pass of `d.h`. For the new vertex lifts use
`d.u.lift` with `d.u.sections`. Apply `TowerStops.lists_line` by
`D.toSpread_eq` and `M.holes_eq`, then use `d.ledger` and
`TowerStops.change_cover` on that same chart. No reindexing by degree
or replacement by an isomorphic frame suffices. -/
theorem tables :
    ∃ A : (base D).Tables e, ∀ t : Λ, (F t).Names (A.ledger t) ∧
      (∃ f : Vertex (I t) (F t).u.tour.m ≃ A.J t,
        (∀ {Tag : Type} (W : Tag → Set ((D t).hallAt (F t).M (F t).fibre).Pt),
          A.record t f = (F t).record W) ∧ ∀ j,
        (A.tour t).w (f j) = (F t).u.tour.R.w j ∧
          HEq (A.coord t (f j)) ((F t).u.X.centre j)) ∧
      ∀ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
        W.w = (A.tour t).w → (F t).Reads W.P := by
  sorry

variable {ε : ℝ}
variable {H : Horizontal B} {ι : Type} [Finite ι] (P : ι → H.Desk)
    {T : SeedInput B ε} (Y : SeedSystems T H.emb)
    {D₀ : ∀ j, CodeSeed H.emb B.spreadChart (V j)}
    (G₀ : ∀ j, (D₀ j).Display e (N₀ j) (det₀ j))

/-- Apply with `Λ := DisplayCode s` and the slot input of the same
descent. The equality in `Names` is the first conjunct of
`TicketTable.Over` with line `inr (inr t)`. The caller supplies the
visible level on each occupied bin of that line. -/
theorem composite_joint
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (present : Nonempty B.Fibre) :
    ∃ (A : (base D₀).Tables e) (r : (A.diagram (T := T) (ι := ι)).joint.OnCover
        l.sectionAtZero (fun g : e.Y => g.val) H.emb),
      (A.diagram (T := T) (ι := ι)).Translated H.emb i r ∧
      ∃ R : (A.allSystems P Y).Realization r, A.KeepsRecord P Y r R ∧
        ∀ t : Λ, (G₀ t).Names (R.entry (.inr (.inr t))) ∧ (G₀ t).Reads r.P ∧
          ∃ f : Vertex (I t) (G₀ t).u.tour.m ≃ A.J t,
            (∀ {Tag : Type} (W : Tag → Set ((D₀ t).hallAt (G₀ t).M (G₀ t).fibre).Pt),
              R.record (.inr (.inr t)) (fun j : Vertex (I t) (G₀ t).u.tour.m => .inl (f j)) =
                (G₀ t).record W) ∧ ∀ j,
            (r.atSeed (.inr (.inr t))).w (.inl (f j)) = (G₀ t).u.tour.R.w j ∧
              HEq (R.coord (.inr (.inr t)) (.inl (f j))) ((G₀ t).u.X.centre j) := by
  obtain ⟨A, hA⟩ := tables G₀
  obtain ⟨r, hr, R, keep, read⟩ := A.on_joint_record P Y i hi present
  refine ⟨A, r, hr, R, keep, fun t => ?_⟩
  obtain ⟨W, hP, hw⟩ := (read t).2
  obtain ⟨v, hrec, hv⟩ := (hA t).2.1
  refine ⟨?_, ?_, v, ?_, fun j => ⟨((read t).1 (v j)).trans (hv j).1,
    ((keep.1 t).2 (v j)).trans (hv j).2⟩⟩
  · rw [(keep.1 t).1]
    exact (hA t).1
  · rw [← hP]
    exact (hA t).2.2 W hw
  · intro Tag W'
    exact (keep.2 t v).trans (hrec W')

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
