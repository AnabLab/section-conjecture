import SectionConjecture.LogBound.SeedEstimates.TensorLevels
import SectionConjecture.LogBound.SeedEstimates.CompositeLine
import SectionConjecture.LogBound.MarkedCharts.HallChosenFrames
import OAI.NumberTheory.Transcendence.Shared.AGL.Tile

/-!
# One determinant bound before the reference lifts or levels

Trmark 155–220, trcal 238–258. Use the rank and column budget of
the original expression to bound the determinant at every initial
mark. Fix the names, the arithmetic tower and the two flags before
selecting the marked point and reading any individual row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open GeneratingLine MarkedCharts HallFrames

local instance namedTowerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J : Hall} {C : Cage J} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] {V : TensorPresentation O I} {d N : ℕ}

/-- Only the previously fixed bound enters the tariff. -/
theorem ColumnLoops.det_le (p : ColumnLoops V d) (rank : Fintype.card I ≤ N)
    (cost : d ≤ N) : p.M.det.natAbs ≤ N.factorial * (N + 1) ^ N := by
  refine (int_natAbs_det_bound _ p.bound).trans (Nat.mul_le_mul (Nat.factorial_le rank) ?_)
  exact (Nat.pow_le_pow_left (cost.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) rank)

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (a : Placement C P (fun t => (π t).toRingHom))
    {F : Type} [Field F] [Algebra F ℂ] {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    {f : ∀ j, Pass C.W (O.U j)} (L : TupleLine C Q b f)
    (p : ColumnLoops V d) (q : ColumnLoops V.dual d)

include L in
/-- Each reference mark supplies its own paths. Their names and their
determinant are those of the same matrix chosen before the tower. -/
theorem TupleLine.named_tower [Nonempty I]
    (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C.cusp) (large : C.large) :
    ∃ (levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n))))
      (full : ∀ n, LevelTorsors.IsFrameTorsor (composite_integral V f).onAnchorZ n (levels n))
      (B : MarkedBlock P I) (name : I → B.gen.Name),
      (∀ α n, LevelTorsors.IsFrameTorsor
        (composite_integral (onArcs V α) f).onAnchorZ n (levels n)) ∧
      (∀ x : P.Y, ∃ u : PathDesign B.gen x,
        u.name = name ∧ u.mat.det.natAbs = p.M.det.natAbs ∧
          u.mat.det.natAbs ≤ N.factorial * (N + 1) ^ N) ∧
      (∀ x z h, B.change x z h = V.shift (compositeMark_same (placed a) f x z h)) ∧
      (compositeChart V B (compositeMark O (placed a) f)).Plays N ∧
      ∀ β : J.A →+* qbar,
        ∃ notes : (a.block (chosen full) B cusp large).Notes,
          ∀ (σ : qbar →+* ℂ) (t : T), (π t).toRingHom = σ.comp β →
            (a.block (chosen full) B cusp large).MatchesFrame notes β σ t
              (a.frames (chosen full) B cusp large) := by
  obtain ⟨levels, full, moved⟩ := tensor_tower V f
  obtain ⟨B, name, design, change, plays, notes⟩ :=
    L.marked_named a p q front back anti (bright.width.trans cost)
  refine ⟨levels, full, B, name, moved, ?_, change, plays, notes _ cusp large⟩
  intro x
  obtain ⟨u, hu, det⟩ := design (a.block (chosen full) B cusp large).punctured x
  exact ⟨u, hu, det, det.trans_le (p.det_le (bright.rank.trans cost) cost)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
