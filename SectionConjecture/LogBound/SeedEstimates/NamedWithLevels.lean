import SectionConjecture.LogBound.SeedEstimates.NamedFrame

/-!
# Read the prescribed frame torsors in the named chart

Trmark 155–220. Fix the levels and their tags before taking the
named chart. Keep the actual frame in the comparison of the two
readings, including the tag at the initial sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open GeneratingLine MarkedCharts HallFrames

local instance atLevelsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J : Hall} {C : Cage J} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] {V : TensorPresentation O I} {d N : ℕ}

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (a : Placement C P (fun t => (π t).toRingHom))
    {F : Type} [Field F] [Algebra F ℂ] {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    {f : ∀ j, Pass C.W (O.U j)} (L : TupleLine C Q b f)
    (p : ColumnLoops V d) (q : ColumnLoops V.dual d)

include L in
/-- The supplied torsors and their specified tags give the named
chart with the original bound on all the column determinants. -/
theorem TupleLine.named_with_levels [Nonempty I]
    (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C.cusp) (large : C.large)
    (levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n))))
    (full : ∀ n, LevelTorsors.IsFrameTorsor (composite_integral V f).onAnchorZ n (levels n)) :
    ∃ G : NamedFrame V f a N p.M.det.natAbs (N.factorial * (N + 1) ^ N),
      G.levels = levels ∧ HEq G.full full := by
  obtain ⟨B, name, design, change, plays, notes⟩ :=
    L.marked_named a p q front back anti (bright.width.trans cost)
  refine ⟨⟨cusp, large, levels, full, B, name, ?_, change, plays,
    notes (chosen full) cusp large⟩, rfl, HEq.rfl⟩
  intro x
  obtain ⟨u, hu, det⟩ := design (a.block (chosen full) B cusp large).punctured x
  exact ⟨u, hu, det, det.trans_le (p.det_le (bright.rank.trans cost) cost)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
