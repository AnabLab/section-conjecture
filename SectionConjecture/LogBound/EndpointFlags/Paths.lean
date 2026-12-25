import SectionConjecture.LogBound.EndpointFlags.Align
import SectionConjecture.LogBound.TapChanges.Link

/-!
# The simultaneous change from paired paths

Theorem 19.1 (`thm:pair5`), part (2). Keep the input
permutation and the output permutation separate on the two
ordered scalar products.
-/

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

/-- The path data for the two marked endpoints on one run.
The long roots are cut to the actual band only after pairing. -/
structure Paths (q : Shared b K C i) (h d : ℕ) where
  points : Type
  [group : AddCommGroup points]
  target : points
  R : Ingress Z K h d
  r : Chart Z K h S target q.final.start
  a : Chart Z K h S target q.final.start
  c : Chart Z K h S target q.final.start
  m : ℕ
  j : ℕ
  W : ℕ
  s : ℕ
  ν : Request h d
  x : PathCoordinates.Mark h (2 ^ (j + m)) target
  f : PathCoordinates.Mark h (2 ^ (j + m)) target
  T : points
  pair : PathReadings.Paired m j x T ν
  split : f.root = T
  cut : 2 ^ (j + m) = W * 2 ^ K.len
  positive : W ≠ 0
  left : a.path = PathLifts.cut x cut positive (by positivity)
  right : c.path = PathLifts.cut f cut positive (by positivity)
  length : ∀ u : ℕ, u ≤ s → Even.cut s K.len (u+1) - Even.cut s K.len u ≤ m
  start : a.torus = q.common
  stop : c.torus = q.final.reference.left

namespace Paths
attribute [local instance] group
variable {q : Shared b K C i} (a : Paths q h d)

local instance alive (q : Shared b K C i) : Nonempty q.run.labels := q.live

/-- The common view, with the nominated diagonal. -/
abbrev common := (view b.dup a.R a.r a.a).central

/-- The arc view in the split chart. -/
abbrev arc := (view b.dup a.R a.r a.c).central

/-- Only the moving factor acts on the input. -/
def input : Equiv.Perm q.run.labels := q.indices.move (a.a.raw a.c)

/-- Choose the output change before all four references and all
their level schedules. -/
theorem exists_change :
    ∃ M : Equiv.Perm q.run.labels,
      q.run.arc * matrix a.input = matrix M * q.run.common ∧
      ∀ (δ : Modes.Schedule) (z : Test), z ≠ .H →
        TapChanges.Link (q.indices.flag a.common a.s a.ν z δ)
          (q.indices.flag a.arc a.s (origin h d) z δ) M := by
  obtain ⟨M, he, hl⟩ := q.aligned a.R a.r a.a a.c a.pair a.split a.cut a.positive
    a.left a.right a.length a.start a.stop
  refine ⟨M, he, fun δ z hz => ?_⟩
  let F := q.indices.flag a.common a.s a.ν z δ
  let G := q.indices.flag a.arc a.s (origin h d) z δ
  exact @TapChanges.levels _ _ _ M (Fin δ.length) _ F.Q G.Q F.fin G.fin F.ne G.ne
    F.π G.π δ.base δ.site (hl δ z hz)

/-- The same permutation will be used at every tap. -/
def output := a.exists_change.choose

end Paths

end
end SectionConjecture.LogBound.EndpointFlags
