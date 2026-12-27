import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RepresentationTheory.FiniteIndex
import SectionConjecture.Standard.ClassFormation.Basic

/-!
# Coinduction for an open subgroup

The left and right adjunctions with restriction descend from representations to discrete
modules. Their unit and counit give the trace formula for transfer.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory CategoryTheory.Limits Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

set_option maxHeartbeats 400000 in
private theorem coind_smooth (U : OpenSubgroup G) (A : DiscreteMod U.toSubgroup) :
    smooth G (Rep.coind U.toSubgroup.subtype A.obj) := by
  intro f
  let Q := Quotient (QuotientGroup.rightRel U.toSubgroup)
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let : Finite Q := Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  let V (q : Q) : Subgroup G :=
    ((stab A.obj (f.val q.out)).map U.toSubgroup.subtype).comap (MulAut.conj q.out).toMonoidHom
  have hV (q : Q) : IsOpen (V q : Set G) :=
    (U.isOpen.isOpenMap_subtype_val _ (A.property _)).preimage
      (IsTopologicalGroup.continuous_conj q.out)
  let W := ⨅ q, V q
  have hW : IsOpen (W : Set G) := by
    rw [show (W : Set G) = ⋂ q, (V q : Set G) from Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hV
  refine Subgroup.isOpen_mono (H₁ := W) (fun g hg ↦ ?_) hW
  rw [mem_stab]
  apply Subtype.ext
  funext x
  let q : Q := Quotient.mk _ x
  obtain ⟨n, hn, hnconj⟩ := Subgroup.mem_map.mp (Subgroup.mem_iInf.mp hg q)
  have hnfix : A.obj.ρ n (f.val q.out) = f.val q.out := hn
  have hq : QuotientGroup.rightRel U.toSubgroup q.out x := Quotient.exact (Quotient.out_eq q)
  obtain ⟨a, ha⟩ := (QuotientGroup.rightRel U.toSubgroup).symm hq
  change (a : G) * q.out = x at ha
  have he : x * g = (a : G) * ((n : G) * q.out) := by
    change (n : G) = q.out * g * q.out⁻¹ at hnconj
    rw [← ha, hnconj, mul_assoc (a : G), mul_assoc, inv_mul_cancel, mul_one]
  change f.val (x * g) = f.val x
  rw [he, ← ha]
  calc
    f.val ((a : G) * ((n : G) * q.out)) =
        A.obj.ρ a (f.val ((n : G) * q.out)) := f.prop a _
    _ = A.obj.ρ a (f.val q.out) :=
      congrArg (fun y ↦ A.obj.ρ a y) ((f.prop n q.out).trans hnfix)
    _ = f.val ((a : G) * q.out) := (f.prop a _).symm

/-- Coinduction along an open subgroup, as a functor on discrete modules.
Each coinduced function has open stabilizer since there are finitely many right cosets. -/
noncomputable def coind (U : OpenSubgroup G) :
    DiscreteMod U.toSubgroup ⥤ DiscreteMod G :=
  (smooth G).lift ((smooth U.toSubgroup).ι ⋙ Rep.coindFunctor ℤ U.toSubgroup.subtype)
    (coind_smooth U)

private def inclResIso (U : OpenSubgroup G) :
    (smooth G).ι ⋙ Rep.resFunctor (k := ℤ) U.toSubgroup.subtype ≅
      res (subgroupIncl U.toSubgroup) ⋙ (smooth U.toSubgroup).ι := Iso.refl _

private noncomputable def inclCoindIso (U : OpenSubgroup G) :
    (smooth U.toSubgroup).ι ⋙ Rep.coindFunctor ℤ U.toSubgroup.subtype ≅
      coind U ⋙ (smooth G).ι := Iso.refl _

/-- The restriction–coinduction adjunction on discrete modules. Its counit evaluates a
coinduced function at the group identity. -/
noncomputable def resCoindAdjunction (U : OpenSubgroup G) :
    res (subgroupIncl U.toSubgroup) ⊣ coind U :=
  (Rep.resCoindAdjunction ℤ U.toSubgroup.subtype).restrictFullyFaithful
    (smooth G).fullyFaithfulι (smooth U.toSubgroup).fullyFaithfulι (inclResIso U) (inclCoindIso U)

/-- Finite-index coinduction is also left adjoint to restriction. This adjunction uses
the finite-index identification of induction with coinduction. -/
noncomputable def coindResAdjunction (U : OpenSubgroup G) :
    coind U ⊣ res (subgroupIncl U.toSubgroup) := by
  letI : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (Rep.coindResAdjunction ℤ U.toSubgroup).restrictFullyFaithful
    (smooth U.toSubgroup).fullyFaithfulι (smooth G).fullyFaithfulι (inclCoindIso U) (inclResIso U)

noncomputable instance (U : OpenSubgroup G) : (coind U).IsRightAdjoint :=
  (resCoindAdjunction U).isRightAdjoint

noncomputable instance (U : OpenSubgroup G) : (coind U).IsLeftAdjoint :=
  (coindResAdjunction U).isLeftAdjoint

instance (U : OpenSubgroup G) : PreservesFiniteLimits (coind U) := inferInstance

instance (U : OpenSubgroup G) : PreservesFiniteColimits (coind U) := inferInstance

instance (U : OpenSubgroup G) : (coind U).Additive :=
  Functor.additive_of_preserves_binary_products (coind U)

/-- The unit of restriction left adjoint to coinduction agrees with the ambient unit. -/
theorem resCoindAdjunction_unit_hom (U : OpenSubgroup G) (B : DiscreteMod G) :
    ((resCoindAdjunction U).unit.app B).hom =
      (Rep.resCoindAdjunction ℤ U.toSubgroup.subtype).unit.app B.obj := by
  change (smooth G).ι.map ((resCoindAdjunction U).unit.app B) = _
  rw [resCoindAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [inclResIso, inclCoindIso, Iso.refl_hom, NatTrans.id_app]
  let R := Rep.resFunctor (k := ℤ) U.toSubgroup.subtype
  let C := Rep.coindFunctor ℤ U.toSubgroup.subtype
  let η := (Rep.resCoindAdjunction ℤ U.toSubgroup.subtype).unit.app B.obj
  change η ≫ C.map (𝟙 (R.obj B.obj)) ≫ 𝟙 (C.obj (R.obj B.obj)) = η
  rw [← Category.assoc, C.map_id, Category.comp_id]
  exact Category.comp_id η

/-- The counit of restriction left adjoint to coinduction agrees with the ambient counit. -/
theorem resCoindAdjunction_counit_hom (U : OpenSubgroup G) (A : DiscreteMod U.toSubgroup) :
    ((resCoindAdjunction U).counit.app A).hom =
      (Rep.resCoindAdjunction ℤ U.toSubgroup.subtype).counit.app A.obj := by
  change (smooth U.toSubgroup).ι.map ((resCoindAdjunction U).counit.app A) = _
  rw [resCoindAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp only [inclResIso, inclCoindIso, Iso.refl_inv, NatTrans.id_app]
  let R := Rep.resFunctor (k := ℤ) U.toSubgroup.subtype
  let C := Rep.coindFunctor ℤ U.toSubgroup.subtype
  let ε := (Rep.resCoindAdjunction ℤ U.toSubgroup.subtype).counit.app A.obj
  change 𝟙 (R.obj (C.obj A.obj)) ≫ R.map (𝟙 (C.obj A.obj)) ≫ ε = ε
  rw [R.map_id, Category.id_comp, Category.id_comp]

/-- The unit of coinduction left adjoint to restriction agrees with the ambient unit. -/
theorem coindResAdjunction_unit_hom (U : OpenSubgroup G) (A : DiscreteMod U.toSubgroup) :
    letI : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
    letI : Finite (G ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    ((coindResAdjunction U).unit.app A).hom =
      (Rep.coindResAdjunction ℤ U.toSubgroup).unit.app A.obj := by
  change (smooth U.toSubgroup).ι.map ((coindResAdjunction U).unit.app A) = _
  rw [coindResAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [inclResIso, inclCoindIso, Iso.refl_hom, NatTrans.id_app]
  let R := Rep.resFunctor (k := ℤ) U.toSubgroup.subtype
  let C := Rep.coindFunctor ℤ U.toSubgroup.subtype
  let : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let η := (Rep.coindResAdjunction ℤ U.toSubgroup).unit.app A.obj
  change η ≫ R.map (𝟙 (C.obj A.obj)) ≫ 𝟙 (R.obj (C.obj A.obj)) = η
  rw [← Category.assoc, R.map_id, Category.comp_id]
  exact Category.comp_id η

/-- The counit of coinduction left adjoint to restriction agrees with the ambient counit. -/
theorem coindResAdjunction_counit_hom (U : OpenSubgroup G) (B : DiscreteMod G) :
    letI : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
    letI : Finite (G ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    ((coindResAdjunction U).counit.app B).hom =
      (Rep.coindResAdjunction ℤ U.toSubgroup).counit.app B.obj := by
  change (smooth G).ι.map ((coindResAdjunction U).counit.app B) = _
  rw [coindResAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp only [inclResIso, inclCoindIso, Iso.refl_inv, NatTrans.id_app]
  let R := Rep.resFunctor (k := ℤ) U.toSubgroup.subtype
  let C := Rep.coindFunctor ℤ U.toSubgroup.subtype
  let : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let ε := (Rep.coindResAdjunction ℤ U.toSubgroup).counit.app B.obj
  change 𝟙 (C.obj (R.obj B.obj)) ≫ C.map (𝟙 (R.obj B.obj)) ≫ ε = ε
  rw [C.map_id, Category.id_comp, Category.id_comp]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

set_option maxHeartbeats 400000 in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem rep_coind_unit_counit (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (Z : Rep.{u} ℤ G) :
    (Rep.resCoindAdjunction ℤ S.subtype).unit.app Z ≫
      (Rep.coindResAdjunction ℤ S).counit.app Z = S.index • 𝟙 Z := by
  let R := Rep.res S.subtype Z
  let : Module ℤ Z.V := Z.hV2
  let : Module ℤ R.V := R.hV2
  let η := (Rep.resCoindAdjunction ℤ S.subtype).unit.app Z
  let ε : Rep.ind S.subtype R ⟶ Z := (Rep.indResAdjunction ℤ S.subtype).counit.app Z
  have heval (a : R.V) : ε.hom (Representation.IndV.mk S.subtype R.ρ 1 a) = a := by
    let e := Rep.indResHomEquiv S.subtype R Z
    have h := e.apply_symm_apply (𝟙 R)
    exact congrArg (fun f : R ⟶ R ↦ f.hom a) h
  have hterm (r : G) (z : Z.V) :
      ε.hom (Representation.IndV.mk S.subtype R.ρ r ((η.hom z).val r)) = z := by
    change ε.hom (Representation.IndV.mk S.subtype R.ρ r (Z.ρ r z)) = z
    have hr : Representation.IndV.mk S.subtype R.ρ r (Z.ρ r z) =
        (Rep.ind S.subtype R).ρ r⁻¹ (Representation.IndV.mk S.subtype R.ρ 1 (Z.ρ r z)) := by
      rw [Representation.ind_mk, inv_inv, one_mul]
    rw [hr]
    refine (Rep.hom_comm_apply ε r⁻¹ _).trans ?_
    rw [heval]
    exact congrArg (fun f : Module.End ℤ Z.V ↦ f z)
      (by rw [← map_mul, inv_mul_cancel, map_one] : Z.ρ r⁻¹ * Z.ρ r = 1)
  rw [Rep.coindResAdjunction_counit_app, ← Category.assoc]
  apply Rep.hom_ext
  apply DFunLike.ext _ _
  intro z
  change ε.hom (Rep.coindToInd R (η.hom z)) = S.index • z
  rw [Rep.coindToInd_apply, map_sum]
  trans ∑ _ : Quotient (QuotientGroup.rightRel S), z
  · apply Finset.sum_congr rfl
    intro q _
    exact Quotient.inductionOn q (fun r ↦ hterm r z)
  · rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel,
      S.index_eq_card, Nat.card_eq_fintype_card]

/-- For an open subgroup of finite index, the unit of restriction–coinduction
followed by the counit of coinduction–restriction is multiplication by the index.
This is the trace identity for the transfer in Milne, *Arithmetic Duality Theorems*, I.1.8. -/
theorem coind_unit_counit (U : OpenSubgroup G) (Z : DiscreteMod G) :
    (resCoindAdjunction U).unit.app Z ≫ (coindResAdjunction U).counit.app Z =
      U.toSubgroup.index • 𝟙 Z := by
  let : DecidableRel (QuotientGroup.rightRel U.toSubgroup) := Classical.decRel _
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  apply (smooth G).ι.map_injective
  rw [Functor.map_comp, Functor.map_nsmul]
  change ((resCoindAdjunction U).unit.app Z).hom ≫ ((coindResAdjunction U).counit.app Z).hom =
    U.toSubgroup.index • 𝟙 Z.obj
  rw [resCoindAdjunction_unit_hom, coindResAdjunction_counit_hom]
  exact rep_coind_unit_counit U.toSubgroup Z.obj

end SectionConjecture.Standard.DiscreteMod
