import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Layer.Inflation
import SectionConjecture.Standard.IdeleClassFormation.QuotientLayer
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso

/-!
# Reading a class formation at finite quotients of an open subgroup

Let G → H be a quotient of profinite groups. If M is the fixed part of the
coefficient module under the kernel, each finite quotient U/V of an open subgroup
of H acts on the V-fixed part of M through the corresponding layer in G. In
particular a class formation on G gives vanishing of the first cohomology of U.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open CategoryTheory TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H]

/-- The module M on a quotient H identifies with the part of the formation's
coefficients fixed by the kernel of q. -/
structure FixedCoefficients (q : G →ₜ* H) (F : Formation G) (M : Type)
    [AddCommGroup M] [DistribMulAction H M] where
  /-- Inclusion in the original module. -/
  incl : M →+ F.toRep.V
  /-- The inclusion is injective. -/
  injective : Function.Injective incl
  /-- The inclusion respects the quotient action. -/
  smul : ∀ (g : G) (m : M), incl (q g • m) = F.toRep.ρ g (incl m)
  /-- Every coefficient fixed by the kernel comes from M. -/
  of_fixed : ∀ a : F.toRep.V, (∀ g : G, q g = 1 → F.toRep.ρ g a = a) → a ∈ incl.range

namespace FixedCoefficients

variable {q : G →ₜ* H} {F : Formation G} {M : Type} [AddCommGroup M]
  [DistribMulAction H M] (c : FixedCoefficients q F M) (hq : Function.Surjective q)
  (U : Subgroup H) (hU : IsOpen (U : Set H)) (V : OpenNormalSubgroup U)

local notation "D" => layer q U hU V
local notation "P" => FixedPoints.addSubgroup V.toSubgroup M

private def toLevel : P →+ F.level (D).top :=
  (c.incl.comp (P).subtype).codRestrict _ fun x ↦ by
    apply (F.mem_level).mpr
    rintro g ⟨u, hu, he⟩
    change F.toRep.ρ g (c.incl x.val) = c.incl x.val
    rw [← c.smul, ← show u.val = q g from he]
    exact congrArg c.incl ((FixedPoints.mem_addSubgroup _ _ _).mp x.2 ⟨u, hu⟩)

include hq in
private theorem toLevel_surjective : Function.Surjective (c.toLevel U hU V) := by
  intro x
  obtain ⟨m, hm⟩ := c.of_fixed x.val fun g hg ↦
    (F.mem_level.mp x.2) g (ker_le_top q U hU V (MonoidHom.mem_ker.mpr hg))
  have hfix : m ∈ P := by
    apply (FixedPoints.mem_addSubgroup _ _ _).mpr
    intro v
    obtain ⟨g, hg⟩ := hq v.val.val
    apply c.injective
    change c.incl (v.val.val • m) = c.incl m
    rw [← hg, c.smul, hm]
    exact (F.mem_level.mp x.2) g ⟨v.val, v.2, hg.symm⟩
  exact ⟨⟨m, hfix⟩, Subtype.ext hm⟩

/-- V-fixed coefficients on H are the coefficients of the lifted layer on G. -/
def levelEquiv (hq : Function.Surjective q) : P ≃+ F.level (D).top :=
  AddEquiv.ofBijective (c.toLevel U hU V)
    ⟨fun _ _ h ↦ Subtype.ext (c.injective (congrArg Subtype.val h)),
      c.toLevel_surjective hq U hU V⟩

/-- The underlying map is the inclusion of M. -/
theorem levelEquiv_apply (m : P) :
    (c.levelEquiv U hU V hq m : F.toRep.V) = c.incl m := rfl

/-- Equivariance for the Galois group of the lifted layer. -/
theorem levelEquiv_smul (σ : (D).Gal) (m : P) :
    c.levelEquiv U hU V hq (galEquiv q U hU V hq σ • m) =
      ((D).rep F).ρ σ (c.levelEquiv U hU V hq m) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  exact Subtype.ext (c.smul g.val m.val)

/-- Cohomology over U/V agrees with cohomology of the lifted layer. -/
def cohomologyIso (hq : Function.Surjective q) (n : ℕ) :
    groupCohomology (Rep.ofDistribMulAction ℤ (U ⧸ V.toSubgroup) P) n ≅ (D).H F n :=
  groupCohomology.mapIso (galEquiv q U hU V hq).symm
    (c.levelEquiv U hU V hq).toIntLinearEquiv (fun σ ↦ by
      obtain ⟨g, rfl⟩ := (galEquiv q U hU V hq).surjective σ
      rw [MulEquiv.symm_apply_apply]
      exact LinearMap.ext (c.levelEquiv_smul hq U hU V g)) n

variable [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul H M]

include c hq hU in
/-- The first continuous cohomology vanishes at all open subgroups of the quotient. -/
theorem subsingleton_H1 (cf : ClassFormation F) : Subsingleton (H1 U M) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  apply subsingleton_H1_of_forall_openNormalSubgroup
  intro V
  have := cf.subsingleton_h1 (layer q U hU V)
  exact ((explicitH1IsoGroupCohomology _ _).trans
    (c.cohomologyIso U hU V hq 1).toLinearEquiv.toAddEquiv).injective.subsingleton

/-- The explicit second cohomology at a finite quotient as layer cohomology. -/
def h2Equiv (hq : Function.Surjective q) :
    H2 (U ⧸ V.toSubgroup) P ≃+ (D).H F 2 :=
  (explicitH2IsoGroupCohomology _ _).trans
    (c.cohomologyIso U hU V hq 2).toLinearEquiv.toAddEquiv

end FixedCoefficients

variable {F : Formation G} {A : Type} [AddCommGroup A] [DistribMulAction G A]
  (e : A ≃+ F.toRep.V) (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a))

/-- The identity quotient retains all coefficients. -/
def identityCoefficients : FixedCoefficients (ContinuousMonoidHom.id G) F A where
  incl := e.toAddMonoidHom
  injective := e.injective
  smul := he
  of_fixed a _ := e.surjective a

variable [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul G A]

include he in
/-- In a class formation, inflating a layer class into the continuous second
cohomology of its ground subgroup is injective. -/
theorem injective_layerInflation (cf : ClassFormation F) (L : NormalLayer G) :
    Function.Injective (L.explicitInfl2 e he) := by
  have : Subsingleton (H1 L.top.toSubgroup A) :=
    (identityCoefficients e he).subsingleton_H1 Function.surjective_id
      L.top.toSubgroup L.top.isOpen cf
  have : ContinuousSMul L.relativeTop A :=
    inferInstanceAs (ContinuousSMul (L.top.toSubgroup.subgroupOf L.ground.toSubgroup) A)
  have : Subsingleton (H1 L.relativeTop A) :=
    (explicitMap1Equiv L.top.toSubgroup A L.relativeTop A
      (Subgroup.subgroupOfContinuousMulEquivOfLe (OpenSubgroup.toSubgroup_le.2 L.top_le_ground))
      (AddEquiv.refl A) continuous_id continuous_id (fun _ _ ↦ rfl)).symm.injective.subsingleton
  exact L.explicitInfl2_injective_of_subsingleton e he

end SectionConjecture.Standard.QuotientLayer
