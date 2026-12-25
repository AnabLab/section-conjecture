import Mathlib.Data.Nat.Prime.Basic
import SectionConjecture.Standard.ClassFormation.Quotient
import SectionConjecture.Standard.ClassFormation.Scalar
import SectionConjecture.Standard.ClassFormation.ScalarCup
import SectionConjecture.Standard.ClassFormation.TateInputs
import TauCeti.RepresentationTheory.Homological.ContCohomology.Annihilation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Higher cohomology and the finite quotient limit

In Milne, ADT I, Lemma 1.9, a positive-degree class on a finite quotient can be
written as a cup product with the fundamental class. On a sufficiently deep level
the first factor is killed by the class formation prime, while the second factor
becomes divisible after inflation.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

universe u

private theorem nsmul_bijective_of_torsion {A : Type u} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (ht : IsAddTorsion A) (hker : ∀ a : A, p • a = 0 → a = 0) :
    Function.Bijective (fun a : A => p • a) := by
  have hi := (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := A) p)).2 hker
  refine ⟨hi, fun a => ?_⟩
  have ha := (ht a).addOrderOf_pos
  have hc : p.Coprime (addOrderOf a) := by
    refine (hp.coprime_iff_not_dvd).2 fun hd => ?_
    have hdiv : 0 < addOrderOf a / p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have hz : (addOrderOf a / p) • a = 0 := hker _ (by
      rw [← mul_smul, mul_comm, Nat.div_mul_cancel hd, addOrderOf_nsmul_eq_zero])
    exact (not_le_of_gt (Nat.div_lt_self ha hp.one_lt)) (addOrderOf_le_of_nsmul_eq_zero hdiv hz)
  obtain ⟨b, hb⟩ := exists_nsmul_eq_self_of_coprime hc
  exact ⟨b • a, (smul_comm p b a).trans hb⟩

section FiniteQuotient

open TauCeti.ContCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The `p`-torsion can be checked at finite levels: every `p`-torsion class in the
colimit descends to one killed by `p` at a sufficiently deep level. In positive
degrees the resulting injectivity implies bijectivity because cohomology is torsion. -/
theorem nsmul_bijective_of_finiteQuotient {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hfinite : ∀ (U : OpenNormalSubgroup G) (y : continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M))),
      p • y = 0 → (continuousFiniteQuotientComparisonApp G M U (n + 1)).hom y = 0) :
    Function.Bijective (fun x : continuousCohomology (n + 1) (ofDiscreteModule ℤ G M) => p • x) := by
  apply nsmul_bijective_of_torsion hp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology n)
  intro x hx
  obtain ⟨U, y, hy⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  have hy₀ : (continuousFiniteQuotientComparisonApp G M U (n + 1)).hom (p • y) = 0 := by
    rw [map_nsmul, hy, hx]
  obtain ⟨V, hVU, hV⟩ := exists_continuousFiniteQuotientTransition_eq_zero U (p • y) hy₀
  let z := (continuousFiniteQuotientTransition G M hVU (n + 1)).hom y
  have hz : p • z = 0 := by rw [← map_nsmul]; exact hV
  have hz' : (continuousFiniteQuotientComparisonApp G M V (n + 1)).hom z = x := by
    change ((continuousFiniteQuotientTransition G M hVU (n + 1) ≫
      continuousFiniteQuotientComparisonApp G M V (n + 1)).hom y) = x
    rw [continuousFiniteQuotientTransition_comp_comparisonApp, hy]
  exact hz'.symm.trans (hfinite V z hz)

end FiniteQuotient

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M N : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N]

local instance liftScalarComm {A D : Type u} [Group A] [AddCommGroup D] [DistribMulAction A D] :
    SMulCommClass A (ULift.{u} ℤ) D :=
  ⟨fun g z x ↦ smul_comm g z.down x⟩

variable (G M) in
private noncomputable def liftIntCohomology (m : ℕ) :
    continuousCohomology m (ofDiscreteModule ℤ G M) ≃+
      continuousCohomology m (ofDiscreteModule (ULift.{u} ℤ) G M) :=
  restrictScalarsIntEquiv (ofDiscreteModule (ULift.{u} ℤ) G M) m

private noncomputable def liftIntLinear (f : M →+ N) : M →ₗ[(ULift.{u} ℤ)] N where
  toFun := f
  map_add' := map_add f
  map_smul' z x := map_zsmul f z.down x

private theorem liftIntCohomology_map (φ : H →ₜ* G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G M)) :
    liftIntCohomology H N m ((_root_.ContinuousCohomology.map φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) m).hom x) =
    (_root_.ContinuousCohomology.map φ
      (ofDiscreteModulePair (φ : H →* G) (liftIntLinear f) hf) m).hom
        (liftIntCohomology G M m x) :=
  ConcreteCategory.congr_hom (map_comp_restrictScalarsIntIso_hom_of_hom φ
    (ofDiscreteModulePair (φ : H →* G) (liftIntLinear f) hf) m) x

open DiscreteMod

variable [CompactSpace G] [TotallyDisconnectedSpace G] [ContinuousSMul G M]
    {p : ℕ} {inv : ∀ U : Subgroup G, cohSub U (of G M) 2 →+ AddCircle (1 : ℚ)}

private theorem lifted_quotient_inputs (h : IsPClassFormation p (of G M) inv)
    (U : OpenNormalSubgroup G) (S : Subgroup (G ⧸ U.toSubgroup)) :
    Subsingleton (continuousCohomology 1 (TopRep.res S.subtype (ofDiscreteModule (ULift.{u} ℤ)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)))) ∧
    Nonempty (ZMod (Nat.card S) ≃+ continuousCohomology 2
      (TopRep.res S.subtype (ofDiscreteModule (ULift.{u} ℤ)
        (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)))) := by
  let B := FixedPoints.addSubgroup U.toSubgroup M
  have : Finite (G ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  have : CompactSpace S := inferInstance
  obtain ⟨h₁, ⟨e⟩⟩ := subgroup_quotient_cohomology_of_open M U S (open_finite_layer_axioms M h)
  let e₁ := (explicitH1AddEquivContinuousCohomology S B).trans (liftIntCohomology S B 1)
  let e₂ := (explicitH2AddEquivContinuousCohomology S B).trans (liftIntCohomology S B 2)
  exact ⟨e₁.symm.injective.subsingleton, ⟨e.trans e₂⟩⟩

private theorem lifted_p_divisible (h : IsPClassFormation p (of G M) inv) (hp : p.Prime) :
    Function.Surjective (fun y : continuousCohomology 2
      (ofDiscreteModule (ULift.{u} ℤ) G M) ↦ p • y) := by
  obtain ⟨cG⟩ := nonempty_extComparison G
  let e := (cG.iso 2 M).trans (liftIntCohomology G M 2)
  intro x
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := h.divisible_second hp a
  exact ⟨e b, (map_nsmul e _ _).symm⟩

private theorem quotient_vanish_of_cup (h : IsPClassFormation p (of G M) inv)
    (hp : p.Prime) (U : OpenNormalSubgroup G) (m : ℕ)
    (hb : ∃ b : continuousCohomology 2 (ofDiscreteModule (ULift.{u} ℤ)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)),
        Function.Bijective (fun a ↦ (scalarPairing _).cup m 2 a b))
    (x : continuousCohomology (m + 2)
      (ofDiscreteModule ℤ (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)))
    (hx : p • x = 0) : (continuousFiniteQuotientComparisonApp G M U (m + 2)).hom x = 0 := by
  obtain ⟨b, hb⟩ := hb
  apply (liftIntCohomology G M (m + 2)).injective
  rw [map_zero, continuousFiniteQuotientComparisonApp_eq_map, liftIntCohomology_map]
  apply map_eq_zero_of_scalarCup _ _ m p b hb (lifted_p_divisible h hp)
  rw [← map_nsmul, hx, map_zero]

private theorem bijective_high_continuous
    (h : IsPClassFormation p (of G M) inv) (hp : p.Prime) (m : ℕ) (hm : 0 < m) :
    Function.Bijective (fun x : continuousCohomology (m + 2) (ofDiscreteModule ℤ G M) ↦
      p • x) := by
  apply nsmul_bijective_of_finiteQuotient hp (m + 1)
  intro U x hx
  have : Finite (G ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  let Y := ofDiscreteModule (ULift.{u} ℤ)
    (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology (FixedPoints.addSubgroup
    U.toSubgroup M))
  obtain ⟨t, ht⟩ := exists_tateCup_bijective_of_subgroup_cohomology Y
    (lifted_quotient_inputs h U)
  exact quotient_vanish_of_cup h hp U m
    (FiniteComparison.exists_bijective_scalarCup_two Y m hm t (ht m)) x hx

private theorem bijective_high_of
    (h : IsPClassFormation p (of G M) inv) (hp : p.Prime) (r : ℕ) (hr : 3 ≤ r) :
    Function.Bijective (fun x : Ext (trivialZ G) (of G M) r ↦ p • x) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ r = m + 2 := ⟨r - 2, by omega, by omega⟩
  obtain ⟨c⟩ := nonempty_extComparison G
  let e := c.iso (m + 2) M
  have hh := bijective_high_continuous h hp m hm
  constructor
  · intro x y he
    apply e.injective
    apply hh.1
    exact (map_nsmul e _ _).symm.trans ((congrArg e he).trans (map_nsmul e _ _))
  · intro x
    obtain ⟨y, hy⟩ := hh.2 (e x)
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, e.injective ((map_nsmul e _ _).trans hy)⟩

private theorem bijective_high
    {C : DiscreteMod G} {ι : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}
    (h : IsPClassFormation p C ι) (hp : p.Prime) (r : ℕ) (hr : 3 ≤ r) :
    Function.Bijective (fun x : Ext (trivialZ G) C r ↦ p • x) := by
  rcases C with ⟨@⟨A, hA, hM, ρ⟩, hopen⟩
  have he : hM = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  subst hM
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : DistribMulAction G A :=
    { smul := fun g x ↦ ρ g x
      one_smul := fun x ↦ by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun g j x ↦ by change ρ (g * j) x = ρ g (ρ j x); rw [map_mul]; rfl
      smul_zero := fun g ↦ map_zero (ρ g)
      smul_add := fun g ↦ map_add (ρ g) }
  let : ContinuousSMul G A := continuousSMul_iff_stabilizer_isOpen.mpr hopen
  exact bijective_high_of (M := A) h hp r hr

/-- Unique `p`-divisibility of positive-degree cohomology above degree two,
the untwisted case of Milne I, Lemma 1.9 and Theorem 1.13(a). -/
theorem DiscreteMod.IsPClassFormation.bijective_high_open
    {C : DiscreteMod G} {ι : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}
    (h : IsPClassFormation p C ι) (hp : p.Prime) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (r : ℕ) (hr : 3 ≤ r) : Function.Bijective (fun x : cohSub U C r ↦ p • x) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  exact bijective_high (h.res_open U hU) hp r hr

end SectionConjecture.Standard
