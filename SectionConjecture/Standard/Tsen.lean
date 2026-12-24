import SectionConjecture.Standard.FiniteCurveField
import SectionConjecture.Standard.FiniteLayerCohomology
import SectionConjecture.Standard.TsenCurve
import SectionConjecture.Ported.TauCeti.Brauer.Splitting
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import Mathlib.GroupTheory.Nilpotent
import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.GroupTheory.Solvable

/-!
# Degree-two cohomology of units from surjectivity of norms

For the unramified Kummer calculation in draft §5 (`splitglobal.tex`,
equation `eq:metrogeo`), surjective norms on finite extensions of a curve
function field give vanishing of units cohomology on any Galois extension.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open CategoryTheory IntermediateField Module
open scoped IntermediateField

private theorem subsingleton_cyclic_units_two_of_norm {E L : Type}
    [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    [IsCyclic Gal(L/E)] (hnorm : Function.Surjective (Algebra.norm E : L → E)) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) 2) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Gal(L/E))
  let hgen := (Subgroup.eq_top_iff' _).mp hg
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, rfl⟩ := cyclicClass_surjective hgen x
  obtain ⟨b, hb⟩ := hnorm (a.toMul : E)
  have hb₀ : b ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hb
    exact a.toMul.ne_zero hb.symm
  exact (cyclicClass_eq_zero_iff hgen (a := a.toMul)).mpr
    (mem_normGroup_iff.mpr ⟨Units.mk0 b hb₀, hb⟩)

section Norm

variable {k : Type} [Field k] [IsAlgClosed k]
variable (hnorm : ∀ (A B : Type) [Field A] [Algebra k A] [Field B] [Algebra A B]
  [FiniteDimensional A B], IsCurveFunctionField k A → Function.Surjective (Algebra.norm A : B → A))

include hnorm in
/-- If all finite extensions of curve function fields over the constants have
surjective norms, the units cohomology in degree two vanishes for a finite
Galois extension with solvable Galois group. -/
private theorem subsingleton_solvable_units_two_of_norm {E L : Type}
    [Field E] [Algebra k E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    [Group.IsSolvable Gal(L/E)] (hE : IsCurveFunctionField k E) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) 2) := by
  suffices hh : ∀ n : ℕ, ∀ (A B : Type) [Field A] [Algebra k A] [Field B] [Algebra A B]
      [FiniteDimensional A B] [IsGalois A B] [Group.IsSolvable Gal(B/A)],
      IsCurveFunctionField k A → finrank A B = n →
        Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(B/A) Bˣ) 2) from
    hh _ E L hE rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B _ _ _ _ _ _ _ hA hdim
    rcases subsingleton_or_nontrivial Gal(B/A) with hG | hG
    · exact ModuleCat.subsingleton_of_isZero
        (isZero_groupCohomology_succ_of_subsingleton
          (Rep.ofMulDistribMulAction Gal(B/A) Bˣ) 1)
    obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime Gal(B/A)
    let M := fixedField N
    let : Algebra k M := ((algebraMap A M).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsGalois A M := inferInstance
    have : IsGalois M B := IsGalois.tower_top_of_isGalois A M B
    have : FiniteDimensional M B := FiniteDimensional.right A M B
    have : Group.IsSolvable Gal(B/M) :=
      Group.isSolvable_of_isSolvable_injective (AlgEquiv.restrictScalarsHom_injective A)
    have hM : IsCurveFunctionField k M := curve_of_finite_extension_of_isAlgClosed hA
    have hcard : Nat.card Gal(M/A) = N.index := by
      exact Nat.card_congr (IsGalois.normalAutEquivQuotient N).symm.toEquiv
    have : Fact (Nat.card Gal(M/A)).Prime := ⟨hcard.symm ▸ hp⟩
    have : IsCyclic Gal(M/A) := isCyclic_of_prime_card rfl
    have hlt : finrank M B < n := by
      have hmul := finrank_mul_finrank A M B
      have hMprime : (finrank A M).Prime := by
        rw [← IsGalois.card_aut_eq_finrank, hcard]
        exact hp
      have hBpos : 0 < finrank M B := finrank_pos
      nlinarith [hMprime.two_le]
    have := ih (finrank M B) hlt M B hM rfl
    have : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(M/A) Mˣ) 2) :=
      subsingleton_cyclic_units_two_of_norm (hnorm A M hA)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := (mem_range_map_unitsInflationHom_two_iff A M B x).mpr (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hy.symm

include hnorm in
/-- Surjectivity of finite norms over curve function fields implies degree-two
vanishing of units for every finite Galois extension. Restriction to Sylow
subgroups reduces to the solvable case. -/
theorem subsingleton_groupCohomology_two_units_of_norm {E L : Type}
    [Field E] [Algebra k E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
    (hE : IsCurveFunctionField k E) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) 2) := by
  let G := Gal(L/E)
  let A := Rep.ofMulDistribMulAction G Lˣ
  refine subsingleton_of_forall_eq (0 : groupCohomology A 2) fun x => ?_
  by_contra hx
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h))
  let : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Classical.choice inferInstance
  let N := (S : Subgroup G)
  let M := fixedField N.subtype.range
  let : Algebra k M := ((algebraMap E M).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional M L := FiniteDimensional.right E M L
  have : IsGalois M L := IsGalois.tower_top_of_isGalois E M L
  have hM : IsCurveFunctionField k M := curve_of_finite_extension_of_isAlgClosed hE
  have : Group.IsNilpotent Gal(L/M) :=
    (S.isPGroup'.of_equiv (galEquivOfInjective (f := N.subtype) Subtype.val_injective)).isNilpotent
  have := subsingleton_solvable_units_two_of_norm (L := L) hnorm hM
  have : Subsingleton (groupCohomology (Rep.res N.subtype A) 2) :=
    (groupCohomologyResUnitsIso (f := N.subtype) Subtype.val_injective 2).toLinearEquiv.injective.subsingleton
  have hkill : N.index • x = 0 :=
    TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero N (Subsingleton.elim _ _)
  exact S.not_dvd_index (hpdvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill))

include hnorm in
/-- Every finite Galois layer of an algebraic Galois extension has vanishing
degree-two cohomology of units if finite norms on the curve function fields are surjective. -/
theorem subsingleton_groupCohomology_two_units_finiteLayer_of_norm {E L : Type}
    [Field E] [Algebra k E] [Field L] [Algebra E L] [IsGalois E L]
    (hE : IsCurveFunctionField k E) (U : OpenNormalSubgroup Gal(L/E)) :
    Subsingleton (groupCohomology
      (Rep.ofMulDistribMulAction Gal((fixedField U.toSubgroup)/E) (fixedField U.toSubgroup)ˣ) 2) := by
  let M := fixedField U.toSubgroup
  have heq : M.fixingSubgroup = U.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩
  have hM : FiniteDimensional E M ∧ IsGalois E M :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M).mp (by
      rw [heq]
      exact ⟨U.isOpen, U.isNormal'⟩)
  let := hM.1
  let := hM.2
  exact subsingleton_groupCohomology_two_units_of_norm hnorm hE

include hnorm in
/-- Surjectivity of finite norms gives vanishing of degree-two continuous
cohomology with units coefficients for any Galois extension of a curve function field. -/
theorem subsingleton_units_cohomology_two_of_norm {E L : Type}
    [Field E] [Algebra k E] [Field L] [Algebra E L] [IsGalois E L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    (hE : IsCurveFunctionField k E) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ Gal(L/E) (Additive Lˣ))) :=
  subsingleton_units_cohomology_two_of_finite_layers
    (subsingleton_groupCohomology_two_units_finiteLayer_of_norm hnorm hE)

end Norm

/-- The relative Brauer group of a Galois extension of a geometric function field
is trivial. The extension may be infinite. -/
theorem subsingleton_units_cohomology_two_of_curve {k E L : Type}
    [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [Field L] [Algebra E L] [IsGalois E L]
    [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]
    (hE : IsCurveFunctionField k E) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ Gal(L/E) (Additive Lˣ))) :=
  subsingleton_units_cohomology_two_of_norm
    (fun _ B _ _ _ _ _ hA ↦ norm_surjective_of_curve (L := B) hA) hE

/-- Tsen's theorem in its cohomological Brauer group form. Finite norms are
surjective by the `C₁` property, and continuous classes descend to finite Galois
extensions. See Stacks Project, Lemma 59.67.11 (Tag 03RF) and Theorem 59.61.6 (Tag 03R7). -/
theorem subsingleton_brauer_of_curve {k E : Type} [Field k] [IsAlgClosed k]
    [Field E] [Algebra k E] (hE : IsCurveFunctionField k E) :
    Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup E) (UnitsCoeff E))) :=
  subsingleton_units_cohomology_two_of_curve (L := SeparableClosure E) hE

end SectionConjecture.Standard
