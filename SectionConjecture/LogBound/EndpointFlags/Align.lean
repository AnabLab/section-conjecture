import SectionConjecture.LogBound.EndpointFlags.Shared
import SectionConjecture.LogBound.EndpointFlags.Change

/-!
# One comparison on the four references

Lemmas 21.4–21.5 (`lem:permfix`, `lem:fixD`). Match
the common product to the arc before varying the reference,
using the same permutation for all levels.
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

namespace Shared
variable (q : Shared b K C i) (R : Ingress Z K h d)
    (r a c : Chart Z K h S Y q.final.start)
    {m j W s : ℕ} {ν : Request h d}
    {x f : PathCoordinates.Mark h (2 ^ (j + m)) Y} {T : A}
    (hx : PathReadings.Paired m j x T ν) (hf : f.root = T)
    (eq : 2 ^ (j + m) = W * 2 ^ K.len) (hw : W ≠ 0)
    (ha : a.path = PathLifts.cut x eq hw (by positivity))
    (hc : c.path = PathLifts.cut f eq hw (by positivity))
    (hlen : ∀ i : ℕ, i ≤ s → Even.cut s K.len (i+1) - Even.cut s K.len i ≤ m)
    (ht : a.torus = q.common) (hu : c.torus = q.final.reference.left)

include hx hf ha hc hlen ht hu

/-- On a paired path with the prescribed scalar roots, the
same change compares matrices and transports each list of
quotient labels. -/
theorem aligned :
    ∃ M : Equiv.Perm q.run.labels,
      q.run.arc * matrix (q.indices.move (a.raw c)) = matrix M * q.run.common ∧
      ∀ (δ : Modes.Schedule) (z : Test), z ≠ .H →
        let F := q.indices.flag (view b.dup R r a).central s ν z δ
        let G := q.indices.flag (view b.dup R r c).central s (origin h d) z δ
        ∀ l : Fin δ.length, ∃ p : F.Q l ≃ G.Q l, ∀ u, p (F.π l u) = G.π l (M u) := by
  refine ⟨q.indices.bridge a.torus c.torus (a.raw c), ?_, ?_⟩
  · rw [ht, hu]
    exact q.comparison (a.raw c)
  · exact fun δ z hz => q.indices.levels R r a c hx hf eq hw ha hc hlen δ z hz

end Shared

end
end SectionConjecture.LogBound.EndpointFlags
