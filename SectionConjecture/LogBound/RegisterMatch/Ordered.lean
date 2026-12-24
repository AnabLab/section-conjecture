import SectionConjecture.LogBound.RegisterMatch.Transport
import SectionConjecture.LogBound.TorusCovariance.Final

/-!
# The exact scalar products on the original label register

Proposition `prop:scajunction`, finite-place calculation. The
same transformation comparing the two products in the larger
frame descends to the complete label change on the original
register. The Taylor indices are unchanged.
-/

namespace SectionConjecture.LogBound.RegisterMatch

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

namespace Layout

variable (b : Layout Z S I d₀)

variable (a c : TorusActions.Endpoint (2 ^ K.len) y)

open Matrix TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec
variable (J : Type) [Fintype J]
  {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}

/-- The common and arc frames at the actual final torus point. -/
def vertex : Vertex b.shape (2 ^ K.len) := ⟨y, a, c⟩

/-- The endpoint factor in the scalar identity induces the same
contragredient action as the complete change of coordinates on
the register with all the D blocks and both scalar lists. -/
theorem ordered (q : Ordered v o (b.vertex a c))
    (hv : Radicals.Tame (2 ^ K.len) v) (he : o.first = o.second) :
    let t := q.products (TorusCovariance.dual J b.shape (2 ^ K.len))
    let g := between (s := b.shape) a c
    t.arc = matrix (t.act g) * t.common ∧
      ∃ (B : Type) (e : t.labels ≃ B × JointFlags.Labels (b.shape.Wire → Word K) J),
      ∀ j, (e (t.act g j)).1 = (e j).1 ∧
        ∀ (M : AddAut (Columns Z.moving.α K)) (u : JointFlags.Labels (Columns Z.moving.α K) J),
          b.read (labels M J u) (e (t.act g j)).2 =
            labels (b.change a c M) J (b.read u (e j).2) := by
  obtain ⟨eq, B, e, h⟩ := TorusCovariance.matched J q hv he
  refine ⟨eq, B, e, fun j => ⟨(h j).1, ?_⟩⟩
  intro M u
  apply b.transport a c M u
  intro i w
  have h₀ := (h j).2 i w
  rw [between, TorusCovariance.column] at h₀
  exact h₀

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
