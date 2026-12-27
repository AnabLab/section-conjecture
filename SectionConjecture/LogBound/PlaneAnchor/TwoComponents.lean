import SectionConjecture.LogBound.PlaneAnchor.PinchPieces
import SectionConjecture.LogBound.PlaneAnchor.IntegralWaist
import SectionConjecture.LogBound.PlaneAnchor.ComponentColumns
import SectionConjecture.LogBound.PlaneAnchor.WaistExcision
import SectionConjecture.LogBound.PlaneAnchor.WaistRegular

/-!
# Normalization of the central fibre with two components

The component indexed by `true` is the given curve and the other one is
the joining component. The same proper excision square controls both the
integral lifts of component classes and change of coefficients in degree two.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Module OAI.NumberTheory.Transcendence Betti Analytic

/-- The original curve at `true`, the joining component at `false`. -/
def NormalComponent (D J : Type) (b : Bool) : Type :=
  bif b then D else J

instance (D J : Type) [d : TopologicalSpace D] [j : TopologicalSpace J] :
    ∀ b, TopologicalSpace (NormalComponent D J b) :=
  Bool.rec (motive := fun b => TopologicalSpace (NormalComponent D J b)) j d

variable {E X D : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace D]

/-- A normalization square with the prescribed node map and the given map
from the original smooth component. The branch labels need only be finite
and discrete here. -/
structure Normalization (node : C(E, X)) (k : C(D, X)) where
  N : Type
  J : Type
  R : Type
  [topN : TopologicalSpace N]
  [topJ : TopologicalSpace J]
  [topR : TopologicalSpace R]
  [finiteR : Finite R]
  [discreteR : DiscreteTopology R]
  [plots : ∀ b, Plots (NormalComponent D J b)]
  [compact : ∀ b, CompactSpace (NormalComponent D J b)]
  [connected : ∀ b, ConnectedSpace (NormalComponent D J b)]
  regX : BettiRegular X
  regN : BettiRegular N
  reg : ∀ b, BettiRegular (NormalComponent D J b)
  dim : ∀ b, PureDim (NormalComponent D J b) 1
  inc : ∀ b, C(NormalComponent D J b, N)
  split : IsHomeomorph (fun z : Sigma (NormalComponent D J) => inc z.1 z.2)
  π : C(N, X)
  g : C(R, E)
  branches : C(R, N)
  square : Excises g branches node π
  factor : π.comp (inc true) = k

namespace Normalization

attribute [instance] topN topJ topR finiteR discreteR plots compact connected

variable [Finite E] [DiscreteTopology E] {node : C(E, X)} {k : C(D, X)}

/-- The normalized space is compact by the given splitting. Proper excision
therefore applies over both the integers and the rationals. -/
theorem cart (m : Normalization node k) (A : Type) [AddCommGroup A] :
    Cx.IsCart (pull A node) (pull A m.π) (pull A m.g) (pull A m.branches) := by
  have : T2Space X := m.regX.t2
  have : T2Space m.N := m.regN.t2
  have : CompactSpace m.N :=
    Function.Surjective.compactSpace m.split.continuous m.split.surjective
  exact pull_proper_excision A m.regX .discrete m.regN .discrete m.square
    node.continuous.isProperMap m.branches.continuous.isProperMap
    m.π.continuous.isProperMap (T2Space.isSeparatedMap m.π)

/-- The two components each contribute one compact trace. -/
theorem top_rank [TracePurity] (m : Normalization node k) :
    finrank ℚ (cohom ℚ X 2) = 2 :=
  (central_top_rank (Z := NormalComponent D m.J) (m.cart ℚ) m.inc m.split
    (fun b => curveTop (m.reg b) (m.dim b))).trans Fintype.card_bool

/-- The integral top class is detected after extension of coefficients. -/
theorem post_injective [TracePurity] (m : Normalization node k) :
    Function.Injective (extendH ℤ ℚ X 2) :=
  post_two_of_normalization (m.cart ℤ)
    (discrete_integral m.R (i := 1) (by decide)) (discrete_integral E (i := 2) (by decide))
    (post_two_of_components (D := NormalComponent D m.J) m.inc m.split m.reg m.dim)

/-- Lift an integral class from the original curve along its specified map
to the central fibre, setting the joining component to zero. -/
theorem lift_component (m : Normalization node k) (α : cohom ℤ D 1) :
    ∃ v : cohom ℤ X 1, (pull ℤ k).H 1 v = α ∧ (pull ℤ node).H 1 v = 0 ∧
      (pull ℤ (m.π.comp (m.inc false))).H 1 v = 0 := by
  obtain ⟨v, hv, hD, hJ⟩ := extend_component (Z := NormalComponent D m.J)
    (m.cart ℤ) (discrete_integral m.R (i := 1) (by decide)) m.inc m.split true α
  refine ⟨v, ?_, hv, ?_⟩
  · exact (congrArg (fun l : C(D, X) => (pull ℤ l).H 1 v) m.factor.symm).trans
      ((pullH_comp_apply ℤ m.π (m.inc true) v).trans hD)
  · exact (pullH_comp_apply ℤ m.π (m.inc false) v).trans (hJ false (by decide))

end Normalization
end SectionConjecture.LogBound.PlaneAnchor.Smoothing
