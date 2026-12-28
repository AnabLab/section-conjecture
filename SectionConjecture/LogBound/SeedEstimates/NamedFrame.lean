import SectionConjecture.LogBound.SeedEstimates.NamedTower

/-!
# Fix the chart and the names before the arithmetic levels

Trmark 155–220 and trcal 238–258. Besides the paths on the chart,
retain all the data needed to write the two pages after choosing
the level. In particular the notes use the same tower as the flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open GeneratingLine MarkedCharts HallFrames

local instance namedFrameDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J : Hall} {C : Cage J} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] {d N : ℕ}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (V : TensorPresentation O I) (f : ∀ j, Pass C.W (O.U j))
    (a : Placement C P (fun t => (π t).toRingHom))

/-- The output of the two systems of based loops on a single line.
The determinant and its bound refer to every possible reference mark. -/
structure NamedFrame (N det bound : ℕ) where
  cusp : C.cusp
  large : C.large
  levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n)))
  full : ∀ n, LevelTorsors.IsFrameTorsor (composite_integral V f).onAnchorZ n (levels n)
  block : MarkedBlock P I
  name : I → block.gen.Name
  design : ∀ x : P.Y, ∃ u : PathDesign block.gen x,
    u.name = name ∧ u.mat.det.natAbs = det ∧ u.mat.det.natAbs ≤ bound
  change : ∀ x z h, block.change x z h = V.shift (compositeMark_same (placed a) f x z h)
  plays : (compositeChart V block (compositeMark O (placed a) f)).Plays N
  notes : ∀ β : J.A →+* qbar,
    ∃ n : (a.block (chosen full) block cusp large).Notes,
      ∀ (σ : qbar →+* ℂ) (t : T), (π t).toRingHom = σ.comp β →
        (a.block (chosen full) block cusp large).MatchesFrame n β σ t
          (a.frames (chosen full) block cusp large)

variable {V f a} {det bound : ℕ} (G : NamedFrame V f a N det bound)

abbrev NamedFrame.chart : ArchChart G.block :=
  compositeChart V G.block (compositeMark O (placed a) f)

/-- The very same frame works after reading the affine coefficients
at a displaced point. -/
def NamedFrame.on_arcs (α : ∀ j, Arc (O.B j)) :
    NamedFrame (onArcs V α) f a N det bound where
  cusp := G.cusp
  large := G.large
  levels := G.levels
  full := G.full
  block := G.block
  name := G.name
  design := G.design
  change := G.change
  plays := G.plays
  notes := G.notes

variable (a) {F : Type} [Field F] [Algebra F ℂ] {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    (L : TupleLine C Q b f) (p : ColumnLoops V d) (q : ColumnLoops V.dual d)

include L in
theorem TupleLine.named_frame [Nonempty I]
    (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C.cusp) (large : C.large) :
    Nonempty (NamedFrame V f a N p.M.det.natAbs (N.factorial * (N + 1) ^ N)) := by
  obtain ⟨levels, full, B, name, _, design, change, plays, notes⟩ :=
    L.named_tower a p q front back anti cost bright cusp large
  exact ⟨⟨cusp, large, levels, full, B, name, design, change, plays, notes⟩⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
