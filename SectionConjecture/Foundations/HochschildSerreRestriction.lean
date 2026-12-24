import SectionConjecture.Foundations.HochschildSerreEdge

/-!
# Naturality of the Hochschild–Serre edge map under restriction

For a map of pairs `(H, P) → (G, N)`, the pullback of a cocycle normalized along `N` is
normalized along `P`. Its fiber cocycles are the pullbacks of the original fiber cocycles.
Thus the edge map commutes with restriction on the kernel of geometric restriction. This
is the change of group in draft §5, `splitglobal.tex` l.174–183.
-/

namespace SectionConjecture.Foundations.HochschildSerre

open TauCeti TauCeti.ContCohomology

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : Subgroup G} [N.Normal] {P : Subgroup H} [P.Normal]
  {C : EdgeCoefficients G N} {B : EdgeCoefficients H P}

variable {M M' : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
  [DistribMulAction H M'] [ContinuousSMul H M']

/-- Pullback on the cohomology of the normal subgroups intertwines conjugation. -/
theorem explicitMap1_conj (φ : H →ₜ* G) (φN : P →ₜ* N) (hφN : ∀ p : P, (φN p : G) = φ p)
    (f : M →+ M') (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hfN : ∀ (p : P) (m : M), f (φN p • m) = p • f m) (h : H) (v : H1 N M) :
    explicitMap1 N M P M' φN f continuous_of_discreteTopology hfN (explicitConj1 N (φ h) v) =
      explicitConj1 P h (explicitMap1 N M P M' φN f continuous_of_discreteTopology hfN v) := by
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitConj1_apply_eq_smul, explicitConj1_apply_eq_smul, smul_mk, explicitMap1_mk,
      explicitMap1_mk, smul_mk]
    congr 1
    refine Subtype.ext (funext fun p ↦ ?_)
    have he : Subgroup.inverseConjugationHom N (φ h) (φN p) =
        φN (Subgroup.inverseConjugationHom P h p) := by
      apply Subtype.ext
      rw [hφN, Subgroup.inverseConjugationHom_apply, Subgroup.inverseConjugationHom_apply]
      change (φ h)⁻¹ * (φN p : G) * φ h = φ (h⁻¹ * (p : H) * h)
      rw [hφN, map_mul, map_mul, map_inv]
    exact (hf h _).trans (congrArg (fun n ↦ h • f (c.val n)) he)

variable (φ : H →ₜ* G) (φN : P →ₜ* N) (φQ : (H ⧸ P) →ₜ* (G ⧸ N))
  (hφN : ∀ p : P, (φN p : G) = φ p)
  (hφQ : ∀ h : H, φQ (h : H ⧸ P) = (φ h : G ⧸ N))
  (f : C.M →+ B.M) (hf : ∀ (h : H) (m : C.M), f (φ h • m) = h • f m)
  (u : C.V →+ B.V) (hu : ∀ (q : H ⧸ P) (v : C.V), u (φQ q • v) = q • u v)

include hφN hf in
/-- A coefficient map that is equivariant along `φ : H → G` is equivariant along the map
`φN : P → N` that `φ` restricts to. -/
theorem map_smul_subgroup (p : P) (m : C.M) :
    f (φN p • m) = p • f m := by
  change f ((φN p : G) • m) = (p : H) • f m
  rw [hφN, hf]

include hφN in
/-- The pullback along `(φ, f)` of a cocycle normalized along `N` is normalized along `P`. -/
theorem isNormalized_cocyclesMap2 (c : Z2 G C.M)
    (h0 : IsNormalized N (c : G × G → C.M)) :
    IsNormalized P
      (cocyclesMap2 G C.M H B.M φ f continuous_of_discreteTopology hf c : H × H → B.M) := by
  intro h p
  rw [cocyclesMap2_apply, ← hφN p, h0 (φ h) (φN p), map_zero]

/-- The fiber cocycle at `h` of the pullback of a normalized cocycle is the pullback along
`(φN, f)` of the fiber cocycle at `φ h`. -/
theorem fiberCocycle_cocyclesMap2 (c : Z2 G C.M)
    (h0 : IsNormalized N (c : G × G → C.M)) (h : H) :
    fiberCocycle (cocyclesMap2 G C.M H B.M φ f continuous_of_discreteTopology hf c).2
        (isNormalized_cocyclesMap2 φ φN hφN f hf c h0) h =
      cocyclesMap1 N C.M P B.M φN f continuous_of_discreteTopology
        (map_smul_subgroup φ φN hφN f hf) (fiberCocycle c.2 h0 (φ h)) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [fiberCocycle_apply, cocyclesMap2_apply, cocyclesMap1_apply, fiberCocycle_apply, hφN]

variable (he : ∀ y : H1 N C.M, u (C.e (explicitH1AddEquivContinuousCohomology N C.M y)) =
  B.e (explicitH1AddEquivContinuousCohomology P B.M
    (explicitMap1 N C.M P B.M φN f continuous_of_discreteTopology
      (map_smul_subgroup φ φN hφN f hf) y)))

include he

/-- The edge value at `h` of the pullback of a normalized cocycle is the image under `u` of the
edge value at `φ h`. -/
theorem edgeValue_cocyclesMap2 (c : Z2 G C.M)
    (h0 : IsNormalized N (c : G × G → C.M)) (h : H) :
    edgeValue B (cocyclesMap2 G C.M H B.M φ f continuous_of_discreteTopology hf c).2
        (isNormalized_cocyclesMap2 φ φN hφN f hf c h0) h =
      u (edgeValue C c.2 h0 (φ h)) := by
  rw [edgeValue, edgeValue, he, explicitMap1_mk,
    fiberCocycle_cocyclesMap2 φ φN hφN f hf c h0 h]

variable [CompactSpace G] [CompactSpace H]

include hφQ

/-- The edge cocycle of the pullback of a normalized cocycle is the pullback along `(φQ, u)` of
its edge cocycle. -/
theorem edgeCocycle_cocyclesMap2 (c : Z2 G C.M)
    (h0 : IsNormalized N (c : G × G → C.M)) :
    edgeCocycle B (cocyclesMap2 G C.M H B.M φ f continuous_of_discreteTopology hf c).2
        (isNormalized_cocyclesMap2 φ φN hφN f hf c h0) =
      cocyclesMap1 (G ⧸ N) C.V (H ⧸ P) B.V φQ u continuous_of_discreteTopology hu
        (edgeCocycle C c.2 h0) := by
  refine Subtype.ext (funext fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [edgeCocycle_apply, cocyclesMap1_apply, hφQ, edgeCocycle_apply]
    exact edgeValue_cocyclesMap2 φ φN hφN f hf u he c h0 h

/-- **Naturality of the Hochschild–Serre map in the group.** Let `φ : H → G` be a continuous
homomorphism that restricts to `φN : P → N` and induces `φQ : H ⧸ P → G ⧸ N`. Let `f : C.M → B.M`
be equivariant along `φ`, and let `u : C.V → B.V` be equivariant along `φQ` and correspond,
through `C.e` and `B.e`, to the pullback `H¹(N, C.M) → H¹(P, B.M)` along `(φN, f)`. Then, on
classes whose restriction to `N` vanishes, `edge` commutes with the pullbacks along `(φ, f)` and
`(φQ, u)`. -/
theorem map_edge [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    (hx : x ∈ restrictionKernel G C.M N) :
    _root_.ContinuousCohomology.map φQ
        (ofDiscreteModulePair (φQ : (H ⧸ P) →* (G ⧸ N)) u.toIntLinearMap fun q v ↦ hu q v) 1
        (edge C x) =
      edge B (_root_.ContinuousCohomology.map φ
        (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap fun h m ↦ hf h m) 2 x) := by
  obtain ⟨c, h0, rfl⟩ := exists_isNormalized_of_mem hN hx
  rw [edge_apply c h0,
    explicitH1AddEquivContinuousCohomology_map (G ⧸ N) C.V (H ⧸ P) B.V φQ u hu, explicitMap1_mk,
    explicitH2AddEquivContinuousCohomology_map G C.M H B.M φ f hf, explicitMap2_mk,
    edge_apply _ (isNormalized_cocyclesMap2 φ φN hφN f hf c h0),
    edgeCocycle_cocyclesMap2 φ φN φQ hφN hφQ f hf u hu he c h0]

end SectionConjecture.Foundations.HochschildSerre
