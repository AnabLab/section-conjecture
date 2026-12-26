import SectionConjecture.Standard.IdeleClassFormation.ContinuousInvariant
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Continuous invariants for a quotient

Compute an invariant for M on a quotient H of G by pulling back to the
original coefficients on G. Each class comes from a finite quotient U/V,
where this pullback is inflation from the corresponding finite layer.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open CategoryTheory TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {q : G →ₜ* H} {F : Formation G}
  {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [ContinuousSMul G A]
  {M : Type} [AddCommGroup M] [DistribMulAction H M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M]

/-- The quotient map on the preimage of U as a continuous homomorphism. -/
def groundMap (q : G →ₜ* H) (U : Subgroup H) (hU : IsOpen (U : Set H)) :
    (ground q U hU).toSubgroup →ₜ* U :=
  ⟨groundHom q U hU, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩

namespace FixedCoefficients

variable (c : FixedCoefficients q F M) (hq : Function.Surjective q) (cf : ClassFormation F)
  (e : A ≃+ F.toRep.V) (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a))
  (U : Subgroup H) (hU : IsOpen (U : Set H)) (V : OpenNormalSubgroup U)

local notation "D" => layer q U hU V
local notation "P" => FixedPoints.addSubgroup V.toSubgroup M

/-- Pullback of a class to the original group and coefficients. -/
def pullback (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a)) :
    H2 U M →+ H2 (ground q U hU).toSubgroup A :=
  explicitMap2 U M (ground q U hU).toSubgroup A (groundMap q U hU)
    (e.symm.toAddMonoidHom.comp c.incl) continuous_of_discreteTopology (fun g m ↦ by
      change e.symm (c.incl (q g.val • m)) = g.val • e.symm (c.incl m)
      rw [AddEquiv.symm_apply_eq, c.smul, he, AddEquiv.apply_symm_apply])

private def levelMap (hq : Function.Surjective q) :
    Rep.res (galEquiv q U hU V hq).toMonoidHom
      (Rep.ofDistribMulAction ℤ (U ⧸ V.toSubgroup) P) ⟶ (D).rep F :=
  Rep.ofHom ⟨(c.levelEquiv U hU V hq).toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext (c.levelEquiv_smul hq U hU V g)⟩


omit [ContinuousSMul H M] in
private theorem h2Equiv_mk (z : Z2 (U ⧸ V.toSubgroup) P) :
    c.h2Equiv U hU V hq (z : H2 _ _) = groupCohomology.H2π _
      (groupCohomology.mapCocycles₂ (galEquiv q U hU V hq).toMonoidHom
        (c.levelMap U hU V hq) (Z2AddEquivCocycles₂ _ _ z)) :=
  groupCohomology.H2π_comp_map_apply (galEquiv q U hU V hq).toMonoidHom
    (c.levelMap U hU V hq) (Z2AddEquivCocycles₂ _ _ z)

/-- Inflation from U/V followed by pullback is inflation from the lifted layer. -/
theorem pullback_infl (x : H2 (U ⧸ V.toSubgroup) P) :
    c.pullback e U hU he (explicitInfl2 U M V.toSubgroup x) =
      (D).explicitInfl2 e he (c.h2Equiv U hU V hq x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [h2Equiv_mk, NormalLayer.explicitInfl2_H2π, explicitInfl2_mk, pullback, explicitMap2_mk]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    refine Eq.trans ?_ ((D).inflCocycle2_apply e he _ g h).symm
    rw [cocyclesMap2_apply, cocyclesMap2_apply, TauCeti.groupCohomology.mapCocycles₂_apply]
    rfl

/-- The invariant on the quotient, normalized by the invariant on the original group. -/
def inv (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a)) :
    H2 U M →+ AddCircle (1 : ℚ) :=
  (continuousInv cf e he (ground q U hU)).comp (c.pullback e U hU he)

/-- On a finite quotient, the invariant is the original finite-layer invariant. -/
theorem inv_infl (x : H2 (U ⧸ V.toSubgroup) P) :
    c.inv cf e U hU he (explicitInfl2 U M V.toSubgroup x) =
      cf.inv (D) (c.h2Equiv U hU V hq x) := by
  rw [inv, AddMonoidHom.comp_apply, pullback_infl c hq]
  exact continuousInv_infl cf e he (D) _

variable [CompactSpace H] [TotallyDisconnectedSpace H]

include hq in
/-- Injectivity follows by computing a class on a finite quotient. -/
theorem inv_injective : Function.Injective (c.inv cf e U hU he) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨V, y, rfl⟩ := exists_explicitInfl2_eq x
  rw [inv_infl c hq] at hx
  have hy : y = 0 := (c.h2Equiv U hU V hq).injective
    ((cf.inv_injective (layer q U hU V) (hx.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  rw [hy, map_zero]

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
include hq in
/-- The image contains every invariant killed by the order of a finite quotient. -/
theorem exists_inv_eq (a : AddCircle (1 : ℚ)) (ha : V.toSubgroup.index • a = 0) :
    ∃ x : H2 U M, c.inv cf e U hU he x = a := by
  have hd : (D).degree = V.toSubgroup.index :=
    (D).degree_eq_natCard_gal.trans (Nat.card_congr (galEquiv q U hU V hq).toEquiv)
  have h : a ∈ Set.range (cf.inv (D)) := by
    rw [cf.range_inv, hd]
    exact AddSubgroup.torsionBy.nsmul_iff.mpr ha
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := (c.h2Equiv U hU V hq).surjective x
  exact ⟨_, c.inv_infl hq cf e he U hU V y⟩

variable {B C : OpenSubgroup H}

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H] in
private theorem ground_le (q : G →ₜ* H) (h : B ≤ C) :
    ground q B.toSubgroup B.isOpen ≤ ground q C.toSubgroup C.isOpen :=
  fun _ hg ↦ h hg

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
private theorem pullback_restrict (h : B ≤ C) (x : H2 C.toSubgroup M) :
    c.pullback e B.toSubgroup B.isOpen he (restrictTwo M h x) =
      restrictTwo A (ground_le q h) (c.pullback e C.toSubgroup C.isOpen he x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [pullback, restrictTwo, explicitMap2_mk]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, k⟩ ↦ ?_))
    simp only [cocyclesMap2_apply]
    rfl

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
include hq in
/-- The invariant on the quotient satisfies the same restriction law. -/
theorem inv_restrict (h : B ≤ C) (x : H2 C.toSubgroup M) :
    c.inv cf e B.toSubgroup B.isOpen he (restrictTwo M h x) =
      B.toSubgroup.relIndex C.toSubgroup • c.inv cf e C.toSubgroup C.isOpen he x := by
  rw [inv, inv, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, pullback_restrict,
    continuousInv_restrict]
  have hi : (ground q B.toSubgroup B.isOpen).toSubgroup.relIndex
      (ground q C.toSubgroup C.isOpen).toSubgroup = B.toSubgroup.relIndex C.toSubgroup := by
    change (B.toSubgroup.comap q.toMonoidHom).relIndex
      (C.toSubgroup.comap q.toMonoidHom) = _
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hq]
  rw [hi]

end FixedCoefficients

end SectionConjecture.Standard.QuotientLayer
