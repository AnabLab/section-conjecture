import SectionConjecture.Standard.ClassFormation.Quotient
import SectionConjecture.Standard.IdeleClassFormation.QuotientInvariant

/-!
# Class formations on quotient groups in the Ext formulation

For a class formation on G and a quotient H, take coefficients fixed by the
kernel. If arbitrarily large powers of p divide the orders of finite quotients
of each open subgroup of H, the induced invariants satisfy Milne's axioms
for a p-class formation.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open CategoryTheory Abelian DiscreteMod TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]
  (M : Type) [AddCommGroup M] [DistribMulAction H M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M]

/-- A choice of Ext comparison for each open subgroup. -/
def comparison (U : OpenSubgroup H) : ExtComparison U.toSubgroup :=
  Classical.choice (nonempty_extComparison U.toSubgroup)

/-- Read a degree-two Ext class in continuous second cohomology. -/
def toExplicit (U : OpenSubgroup H) :
    cohSub U.toSubgroup (DiscreteMod.of H M) 2 ≃+ H2 U.toSubgroup M :=
  extToExplicitTwo M (comparison U)

/-- The comparison commutes with restriction between open subgroups. -/
theorem toExplicit_res {U V : OpenSubgroup H} (h : V ≤ U)
    (x : cohSub U.toSubgroup (DiscreteMod.of H M) 2) :
    toExplicit M V (resSub (OpenSubgroup.toSubgroup_le.2 h) (DiscreteMod.of H M) 2 x) =
      restrictTwo M h (toExplicit M U x) := by
  let φ := subgroupInclusion (OpenSubgroup.toSubgroup_le.2 h)
  have he := extToExplicitTwo_map M (comparison U) (comparison V) φ
    (AddMonoidHom.id M) (fun _ _ ↦ rfl) x
  exact (congrArg (extToExplicitTwo M (comparison V))
    (Ext.comp_mk₀_id (resExt φ (DiscreteMod.of U.toSubgroup M) 2 x))).symm.trans he

namespace FixedCoefficients

variable {M}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {q : G →ₜ* H} {F : Formation G}
  {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [ContinuousSMul G A]
  (c : FixedCoefficients q F M) (hq : Function.Surjective q) (cf : ClassFormation F)
  (e : A ≃+ F.toRep.V) (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a))

/-- The invariant in the Ext formulation, extended by zero on nonopen subgroups. -/
def extInv (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a)) (U : Subgroup H) :
    cohSub U (DiscreteMod.of H M) 2 →+ AddCircle (1 : ℚ) := by
  classical
  exact if hU : IsOpen (U : Set H) then
    (c.inv cf e U hU he).comp (toExplicit M ⟨U, hU⟩).toAddMonoidHom
  else 0

/-- Formula for the invariant at open subgroups. -/
theorem extInv_eq (U : Subgroup H) (hU : IsOpen (U : Set H))
    (x : cohSub U (DiscreteMod.of H M) 2) :
    c.extInv cf e he U x = c.inv cf e U hU he (toExplicit M ⟨U, hU⟩ x) := by
  rw [extInv, dite_eq_left hU]
  rfl

include hq in
/-- The invariant is injective at each open subgroup. -/
theorem extInv_injective (U : Subgroup H) (hU : IsOpen (U : Set H)) :
    Function.Injective (c.extInv cf e he U) := by
  intro x y h
  rw [extInv_eq c cf e he U hU, extInv_eq c cf e he U hU] at h
  exact (toExplicit M ⟨U, hU⟩).injective (c.inv_injective hq cf e he U hU h)

include hq in
/-- Restriction multiplies the Ext invariant by the relative index. -/
theorem extInv_res (U V : Subgroup H) (hV : IsOpen (V : Set H)) (h : V ≤ U)
    (x : cohSub U (DiscreteMod.of H M) 2) :
    c.extInv cf e he V (resSub h (DiscreteMod.of H M) 2 x) =
      V.relIndex U • c.extInv cf e he U x := by
  have hU := Subgroup.isOpen_mono h hV
  have h' : (⟨V, hV⟩ : OpenSubgroup H) ≤ ⟨U, hU⟩ := h
  rw [extInv_eq c cf e he V hV, extInv_eq c cf e he U hU, toExplicit_res M h']
  exact c.inv_restrict hq cf e he h' _

include hq in
/-- Every invariant killed by the order of a finite quotient occurs on Ext. -/
theorem exists_extInv_eq (U : Subgroup H) (hU : IsOpen (U : Set H))
    (V : OpenNormalSubgroup U) (a : AddCircle (1 : ℚ)) (ha : V.toSubgroup.index • a = 0) :
    ∃ x, c.extInv cf e he U x = a := by
  obtain ⟨x, hx⟩ := c.exists_inv_eq hq cf e he U hU V a ha
  obtain ⟨y, rfl⟩ := (toExplicit M ⟨U, hU⟩).surjective x
  exact ⟨y, (c.extInv_eq cf e he U hU y).trans hx⟩

include hq in
/-- The quotient of a class formation, with coefficients fixed by the kernel, gives
a p-class formation if the finite quotients have sufficiently large p-parts. -/
theorem isPClassFormation (p : ℕ)
    (hp : ∀ (U : Subgroup H), IsOpen (U : Set H) →
      ∀ k : ℕ, ∃ V : OpenNormalSubgroup U, p ^ k ∣ V.toSubgroup.index) :
    IsPClassFormation p (DiscreteMod.of H M) (c.extInv cf e he) where
  subsingleton_one U hU := by
    have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
    have := c.subsingleton_H1 hq U hU cf
    exact (((comparison ⟨U, hU⟩).iso 1 M).trans
      (explicitH1AddEquivContinuousCohomology U M).symm).injective.subsingleton
  inv_injective := c.extInv_injective hq cf e he
  inv_resSub := c.extInv_res hq cf e he
  inv_ker_resSub U V hV h hn a ha := by
    let W : OpenNormalSubgroup U :=
      { toSubgroup := V.subgroupOf U
        isOpen' := U.subgroupOf_isOpen V hV
        isNormal' := hn }
    obtain ⟨x, hx⟩ := c.exists_extInv_eq hq cf e he U (Subgroup.isOpen_mono h hV) W a ha
    refine ⟨x, c.extInv_injective hq cf e he V hV ?_, hx⟩
    rw [extInv_res c hq cf e he U V hV h, hx, ha, map_zero]
  inv_surjective_pPrimary U hU a ha := by
    obtain ⟨k, hk⟩ := ha
    obtain ⟨V, m, hm⟩ := hp U hU k
    refine c.exists_extInv_eq hq cf e he U hU V a ?_
    rw [hm, mul_comm, mul_smul, hk, smul_zero]

end FixedCoefficients

end SectionConjecture.Standard.QuotientLayer
