import Mathlib.Data.ZMod.Basic
import SectionConjecture.Standard.NodeEndpoints

/-!
# A circuit of split nodes in an affine chart

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). Work over the smaller field of definition of the
model. The closed points and the generic points of the components can
all be compared on one common affine open. Distinct contractions there
separate different half-open edges, while a node parameter separates
the points on a single edge.
-/

noncomputable section

namespace SectionConjecture.Standard.NodeExpansion

open scoped NNReal unitInterval

/-- One split node, with maps from a common affine ring `R` and into
the common function field `K`. The first parameter vanishes along the
terminal component and the second along the initial component. -/
structure SplitNode (R K : Type) [CommRing R] [Field K] [Algebra R K] where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [loc : IsLocalRing A]
  [noeth : IsNoetherianRing A]
  [alg : Algebra A K]
  [frac : IsFractionRing A K]
  u : A
  w : A
  params : Parameters u w
  maximal : IsLocalRing.maximalIdeal A = Ideal.span {u, w}
  chart : R →+* A
  coord : ∀ a, algebraMap A K (chart a) = algebraMap R K a

attribute [instance] SplitNode.ring SplitNode.dom SplitNode.loc SplitNode.noeth
  SplitNode.alg SplitNode.frac

namespace SplitNode

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    (N : SplitNode R K) {ρ : ℝ≥0} (hρ : 0 < ρ) (hρ' : ρ < 1)

/-- The normalized arc in the function field of the model. -/
def path (t : I) : Valuation K ℝ≥0 :=
  arc N.params N.maximal K hρ hρ' t

/-- A component valuation at the branch with parameter `r`. The value of
the smoothing parameter fixes the scale. -/
def Branch (r : N.A) (ρ : ℝ≥0) (v : Valuation K ℝ≥0) : Prop :=
  v (algebraMap N.A K (N.u * N.w)) = ρ ∧
    ∀ a : N.A, ¬ r ∣ a → v (algebraMap N.A K a) = 1

/-- The branch at the start of the oriented edge. -/
theorem start {v : Valuation K ℝ≥0} (hv : N.Branch N.w ρ v) :
    N.path hρ hρ' 0 = v :=
  arc_zero_eq_of_component N.params N.maximal hρ hρ' hv.1 hv.2

/-- The branch at the end of the oriented edge. -/
theorem finish {v : Valuation K ℝ≥0} (hv : N.Branch N.u ρ v) :
    N.path hρ hρ' 1 = v :=
  arc_one_eq_of_component N.params N.maximal hρ hρ' hv.1 hv.2

/-- The center of an interior valuation on the common affine open
is the contraction of the maximal ideal of the node. -/
theorem interior_center {t : I} (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) :
    {a : R | N.path hρ hρ' t (algebraMap R K a) < 1} =
      {a : R | N.chart a ∈ IsLocalRing.maximalIdeal N.A} := by
  ext a
  simp only [Set.mem_ofPred_eq, ← N.coord]
  exact arc_lt_one_iff N.params N.maximal K hρ hρ' ht ht' _

end SplitNode

/-- A cyclically ordered family of nodes with a common component
valuation at each junction. The centers of the initial components
and of the nodes are pairwise distinct on the common open. -/
structure NodeCircuit (R K : Type) [CommRing R] [Field K] [Algebra R K]
    (ρ : ℝ≥0) (n : ℕ) where
  node : ZMod n → SplitNode R K
  vertex : ZMod n → Valuation K ℝ≥0
  start : ∀ i, (node i).Branch (node i).w ρ (vertex i)
  finish : ∀ i, (node i).Branch (node i).u ρ (vertex (i + 1))
  separate : Function.Injective fun b : ZMod n × Bool =>
    if b.2 then {a : R | (node b.1).chart a ∈ IsLocalRing.maximalIdeal (node b.1).A}
    else {a : R | vertex b.1 (algebraMap R K a) < 1}

namespace NodeCircuit

variable {R K L : Type} [CommRing R] [Field K] [Algebra R K] {ρ : ℝ≥0} {n : ℕ}
    (C : NodeCircuit R K ρ n) (hρ : 0 < ρ) (hρ' : ρ < 1)

/-- Adjacent endpoints agree by comparison with the same component. -/
theorem glue (i : ZMod n) :
    (C.node i).path hρ hρ' 1 = (C.node (i + 1)).path hρ hρ' 0 :=
  ((C.node i).finish hρ hρ' (C.finish i)).trans
    ((C.node (i + 1)).start hρ hρ' (C.start (i + 1))).symm

/-- On half-open edges the affine center distinguishes the edge and
the value of the first parameter then recovers the time. -/
theorem separate_edges (b c : ZMod n × I) (hb : (b.2 : ℝ) < 1) (hc : (c.2 : ℝ) < 1)
    (he : (C.node b.1).path hρ hρ' b.2 = (C.node c.1).path hρ hρ' c.2) :
    b = c := by
  let label := fun b : ZMod n × I => (b.1, decide (0 < (b.2 : ℝ)))
  let center := fun b : ZMod n × Bool =>
    if b.2 then {a : R | (C.node b.1).chart a ∈ IsLocalRing.maximalIdeal (C.node b.1).A}
    else {a : R | C.vertex b.1 (algebraMap R K a) < 1}
  have read (b : ZMod n × I) (h : (b.2 : ℝ) < 1) :
      center (label b) = {a : R | (C.node b.1).path hρ hρ' b.2 (algebraMap R K a) < 1} := by
    by_cases ht : 0 < (b.2 : ℝ)
    · simp only [center, label, decide_eq_true ht, ite_true]
      exact ((C.node b.1).interior_center hρ hρ' ht h).symm
    · have hzero : b.2 = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht) b.2.property.1)
      simp only [center, label, decide_eq_false ht, Bool.false_eq_true, ite_false]
      rw [hzero, (C.node b.1).start hρ hρ' (C.start b.1)]
  have hl : center (label b) = center (label c) := by rw [read b hb, read c hc, he]
  have hl' : label b = label c := C.separate hl
  have hi := congrArg Prod.fst hl'
  change b.1 = c.1 at hi
  apply Prod.ext hi
  rw [hi] at he
  exact arc_injective (C.node c.1).params (C.node c.1).maximal K hρ hρ' he

variable [Field L] [Algebra K L] [IsGalois K L]
    {v : ZMod n × I → Valuation L ℝ≥0}
    (hv : ∀ b, ValuationInterpolation.InvariantLift ((C.node b.1).path hρ hρ' b.2) (v b))

include hv in
/-- These two conditions are preserved on passing to invariant lifts. -/
theorem lift_edges :
    (∀ i : ZMod n, v (i, 1) = v (i + 1, 0)) ∧
      ∀ b c : ZMod n × I, (b.2 : ℝ) < 1 → (c.2 : ℝ) < 1 → v b = v c → b = c := by
  refine ⟨fun i => (hv (i, 1)).eq_of_restrict_eq (hv (i + 1, 0)) (C.glue hρ hρ' i), ?_⟩
  intro b c hb hc he
  apply C.separate_edges hρ hρ' b c hb hc
  apply DFunLike.ext
  intro a
  rw [← (hv b).restrict, ← (hv c).restrict, he]

end NodeCircuit
end SectionConjecture.Standard.NodeExpansion
