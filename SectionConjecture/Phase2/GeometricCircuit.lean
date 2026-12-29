import SectionConjecture.Phase2.CircuitArcs
import SectionConjecture.Phase2.SplitNodeLift
import SectionConjecture.Standard.ValuationConjugate

/-!
# The geometric circuit through a marked node valuation

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). A circuit on a split model over smaller constants
gives a circuit on the geometric function field. To mark the point
one only needs to identify the restriction of its valuation ring to
the smaller field. Invariance and conjugacy give the required equality
on the entire geometric field.
-/

namespace SectionConjecture.Phase2

open Standard.NodeExpansion DeepLevels
open scoped NNReal unitInterval Pointwise

private theorem lift_ring {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0}
    (hw : Standard.ValuationInterpolation.InvariantLift v w)
    (U : ValuationSubring L) (hu : ∀ a, v a ≤ 1 ↔ algebraMap K L a ∈ U) :
    w.valuationSubring = U := by
  have h : w.valuationSubring.comap (algebraMap K L) = U.comap (algebraMap K L) := by
    ext a
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, hw.restrict,
      ValuationSubring.mem_comap]
    exact hu a
  obtain ⟨g, hg⟩ := Standard.exists_smul_eq_of_comap_eq h
  rw [← hg]
  ext a
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff,
    AlgEquiv.smul_def, hw.invariant]

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {k' K R : Type} [Field k'] [Field K] [CommRing R] [Algebra R K] [Algebra k' K]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The circuit condition from split charts with a common smoothing
parameter. The marked valuation and its normalization are specified
only on the field of definition of the charts. -/
theorem onCircuit_of_split_nodes {p n : ℕ} [NeZero n] {ρ : ℝ≥0}
    (D : IntermediateField K₀ (Ω F)) (U : ValuationSubring (Ω F))
    [Algebra k' (Kbar k F)] [Algebra.IsAlgebraic k' (Kbar k F)] [IsAlgClosed (Kbar k F)]
    [Algebra (Kbar k F) D] [IsScalarTower (Kbar k F) D (Ω F)]
    [Algebra k' D] [IsScalarTower k' (Kbar k F) D]
    [Algebra K D] [IsScalarTower k' K D] [IsGalois K D]
    (C : NodeCircuit R K ρ n) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {V : ValuationSubring k'} [HenselianLocalRing V] (hr : IsCoatom V)
    {δ : k'} (base : ∀ i, OverBase (C.node i) V δ)
    {O : ValuationSubring (Kbar k F)} (hO : O.comap (algebraMap k' (Kbar k F)) = V)
    (hT : HasTorsionValues O (algebraMap k' (Kbar k F) δ))
    (hδ : (algebraMap k' (Kbar k F) δ)⁻¹ ∉ O)
    (hspan : IntermediateField.adjoin (Kbar k F) (Set.range (algebraMap K D)) = ⊤)
    (a : ZMod n × I)
    (hp : (C.vertex a.1 (p : K) : ℝ) = (p : ℝ)⁻¹)
    (ha : ∀ y : K, (C.node a.1).path hρ hρ' a.2 y ≤ 1 ↔
      (algebraMap K D y : Ω F) ∈ U) : OnCircuit p D U := by
  choose w hw cont consts norm using fun i => (base i).lift hr hρ hρ' hO hT hδ hspan
  let v : ZMod n × I → Valuation D ℝ≥0 := fun b => w b.1 b.2
  have hv (b : ZMod n × I) :
      Standard.ValuationInterpolation.InvariantLift ((C.node b.1).path hρ hρ' b.2) (v b) :=
    hw b.1 b.2
  obtain ⟨glue, inj⟩ := C.lift_edges hρ hρ' hv
  have same (b d : ZMod n × I) (c : Kbar k F) :
      v b (algebraMap (Kbar k F) D c) = v d (algebraMap (Kbar k F) D c) :=
    consts_eq_of_normalization hT hδ (consts b.1 b.2) (consts d.1 d.2)
      ((norm b.1 b.2).trans (norm d.1 d.2).symm) c
  refine onCircuit_of_valuation_arcs v a glue inj cont ?_ ?_ ?_
  · intro b
    have h := same b (a.1, 0) p
    rw [map_natCast] at h
    have he := (hw a.1 0).restrict p
    rw [map_natCast, (C.node a.1).start hρ hρ' (C.start a.1)] at he
    rw [h]
    exact (congrArg ((↑) : ℝ≥0 → ℝ) he).trans hp
  · intro b y hy
    have he : algebraMap (Kbar k F) D ⟨y, hy⟩ = y := by
      apply D.subtype.injective
      exact (IsScalarTower.algebraMap_apply (Kbar k F) D (Ω F) ⟨y, hy⟩).symm
    rw [← he]
    exact same b a _
  · have h := lift_ring (hv a) (U.comap (algebraMap D (Ω F))) ha
    exact fun y => SetLike.ext_iff.mp h y

end SectionConjecture.Phase2
