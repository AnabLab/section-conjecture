import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves

/-!
# Dependent recursion on the requests of a derivation

The motive can retain ordinary data together with its specification for
the exact evaluator of the issued requests. The terminal desk stays fixed
as the chain of refinements grows towards each detector.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable (Q : ∀ s, Requests.{z,v} B E s → Sort w)

-- Transport the motive with the very cast introduced by the rewrites in foldAt.
private def pullStep {s t : Input E.1.A (EmbeddingReturn E.1)} (e : s = t)
    (a : Requests.{z,v} B E t) (x : Q t a) :
    Q s (Eq.mpr (congrArg (Requests.{z,v} B E) e) a) := by
  cases e
  exact x

variable (onPair : ∀ q : PairRequest B E, Q q.input (pair q))
    (onUnit : Q (unitInput E) (unit B E))
    (onDual : ∀ s (a : Requests.{z,v} B E s), Q s a → Q s.dual a.dual)
    (onTensor : ∀ s t (a : Requests.{z,v} B E s) (b : Requests.{z,v} B E t),
      Q s a → Q t b → Q (s.tensor t) (a.tensor b))

include onPair onUnit onDual onTensor

/-- Recurse on the issued requests, including the same selected witness and
the entire chain of refinements at a detector. -/
def induct {s : Input D.1.A (EmbeddingReturn D.1)}
    (h : Derivation d B.selection D s) (l : RefinementChain D E) :
    Q (l.pull s) (h.requests (B := B) l) := by
  induction h with
  | pair _ r _ regular chosen =>
    exact onPair ⟨_, _, _, _, _, _, _, _, r, regular, Classical.choice chosen, l⟩
  | unit => exact pullStep Q l.pull_unit (unit B E) onUnit
  | pull i _ ih => exact ih (.step i l)
  | @dual _ s h ih =>
    exact pullStep Q (l.pull_dual s) (h.requests (B := B) l).dual (onDual _ _ (ih l))
  | @tensor _ s t h k ih jh =>
    exact pullStep Q (l.pull_tensor s t) ((h.requests (B := B) l).tensor (k.requests (B := B) l))
      (onTensor _ _ _ _ (ih l) (jh l))

/-- Apply the recursion to the actual occurrence specified by the plan. -/
def induct_code {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) (c : p.tree.Code) :
    Q (p.tree.input c).2 (requests (B := B) p h c) :=
  induct Q onPair onUnit onDual onTensor (Classical.choice ((origins_iff p).mp h) c) .nil

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
