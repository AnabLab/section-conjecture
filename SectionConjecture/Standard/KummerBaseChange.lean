import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Standard.LocalKummer

/-!
# The Kummer map commutes with base change of the ground field

Let `A` be an abelian variety over a field `K`, let `K → k → L` be field extensions and `p` a
prime. Base change of points `AV.toBaseChange : A(L̄) → A_k(L̄)` (`Foundations/AbVarBaseChange.lean`)
is natural in the field (`AV.map_toBaseChange`), so it commutes with the action of `G_L`
(`toBaseChange_act`) and with the inclusion `A(L) → A(L̄)` (`toGeom_toBaseChange`). It therefore
induces a morphism `T_pA → T_p(A_k)` of topological `G_L`-representations (`tateRepBaseChange`),
levelwise `AV.toBaseChange` itself (`proj_tateRepBaseChange`).

**The Kummer map commutes with base change** (`kummer_toBaseChange`): for `P ∈ A(L)`,
`κ_{A_k}(P_k) = H¹(T_p(base change))(κ_A P)` in `H¹(G_L, T_p(A_k))`. This is definition-level:
the Galois group `G_L` is the same on both sides, if `(Q_n)` is a division tower of `P` then
`(Q_n)_k` is one of `P_k` (`mapTower`), and the Kummer cocycle of the latter is the image of that
of the former (`kummerCocycle_mapTower`). The map on cohomology classes of cocycles is
`map_cocycleClass` (`Standard/ContinuousCocycles.lean`). The argument is that of
`Standard/KummerNaturality.lean`, with `AV.toBaseChange` in place of a homomorphism of abelian
varieties.

This is issue #1121, used in the final assembly of Theorem 5.1 (#719) to carry the local Kummer
class through `globalToLocalPoint`.
-/

open TauCeti SAV

namespace SectionConjecture.Standard.KummerBaseChange

noncomputable section

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] (A : AbVar K)
  (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]
  (p : ℕ) [Fact p.Prime]

/-- Viewing `L → L̄` as a `k`-algebra map and then as a `K`-algebra map gives the `K`-algebra map
`L → L̄`. -/
theorem restrictScalars_toAlgHom :
    (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).restrictScalars K =
      IsScalarTower.toAlgHom K L (AlgebraicClosure L) :=
  rfl

/-- Base change of points `A(L̄) → A_k(L̄)` commutes with the action of `σ ∈ G_L`. -/
theorem toBaseChange_act (σ : Field.absoluteGaloisGroup L) (P : A.Point (AlgebraicClosure L)) :
    AV.toBaseChange (k := k) A (A.act (K := L) σ P) =
      (A.baseChange k).act (K := L) σ (AV.toBaseChange A P) :=
  (AV.map_toBaseChange A (galHom k σ) P).symm

/-- Base change of points commutes with the inclusion `A(L) → A(L̄)`. -/
theorem toGeom_toBaseChange (P : A.Point L) :
    (A.baseChange k).toGeom L (AV.toBaseChange A P) = AV.toBaseChange A (A.toGeom L P) := by
  rw [AbVar.toGeom, AbVar.toGeom, AV.map_toBaseChange, restrictScalars_toAlgHom]

/-- **The morphism `T_pA → T_p(A_k)` of `G_L`-representations** induced by base change of the
ground field from `K` to `k`: `T_p` of `AV.toBaseChange : A(L̄) → A_k(L̄)`. -/
def tateRepBaseChange : tateRep A L p ⟶ tateRep (A.baseChange k) L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (AV.toBaseChange (k := k) (L := AlgebraicClosure L) A)
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (toBaseChange_act A L σ _) }

variable {A L p}

/-- `tateRepBaseChange` is levelwise `AV.toBaseChange`. -/
theorem proj_tateRepBaseChange (x : tateRep A L p) (n : ℕ) :
    (TateModule.proj n ((tateRepBaseChange (k := k) A L p).hom x) :
        (A.baseChange k).Point (AlgebraicClosure L)) =
      AV.toBaseChange A (TateModule.proj n (x : TateMod A L p)) :=
  rfl

/-- The base change of a division tower of `G_L`-fixed points. -/
def mapTower (Q : kummerTowers A L p) : kummerTowers (A.baseChange k) L p :=
  ⟨fun n ↦ AV.toBaseChange A ((Q : ℕ → A.Point (AlgebraicClosure L)) n),
    fun n ↦ by rw [← map_nsmul, Q.2.1 n],
    fun σ ↦ by rw [← toBaseChange_act, Q.2.2 σ]⟩

/-- The Kummer cocycle of the base change of a division tower is the image under
`tateRepBaseChange` of the Kummer cocycle of the tower. -/
theorem kummerCocycle_mapTower (Q : kummerTowers A L p) :
    kummerCocycle (mapTower (k := k) Q) =
      ⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id _) (tateRepBaseChange A L p)
        (kummerCocycle Q)⟩ := by
  have h (σ : Field.absoluteGaloisGroup L) (n : ℕ) :
      (A.baseChange k).act (K := L) σ
          (AV.toBaseChange A ((Q : ℕ → A.Point (AlgebraicClosure L)) n)) -
        AV.toBaseChange A ((Q : ℕ → A.Point (AlgebraicClosure L)) n) =
      AV.toBaseChange A (A.act (K := L) σ ((Q : ℕ → A.Point (AlgebraicClosure L)) n) -
        (Q : ℕ → A.Point (AlgebraicClosure L)) n) := by
    rw [map_sub, toBaseChange_act]
  exact Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext (h σ n))

variable [CharZero K] [CharZero k]

/-- **The Kummer map commutes with base change of the ground field**: for `P ∈ A(L)`,
`κ_{A_k}(P_k) = H¹(T_p(base change))(κ_A P)` in `H¹(G_L, T_p(A_k))`. -/
theorem kummer_toBaseChange (P : A.Point L) :
    kummer (A.baseChange k) L p (AV.toBaseChange A P) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepBaseChange A L p) 1
        (kummer A L p P) := by
  let Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  rw [kummer_eq P Q rfl, kummer_eq (AV.toBaseChange A P) (mapTower Q)
      (toGeom_toBaseChange A L P).symm, kummerTowerClass, kummerTowerClass,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, kummerCocycle_mapTower]
  exact (map_cocycleClass (ContinuousMonoidHom.id _) (tateRepBaseChange A L p)
    (continuous_tateRep _ L p) (continuous_tateRep _ L p) (kummerCocycle Q)).symm

/-- The Kummer map commutes with base change of the ground field, as an equality of homomorphisms
`A(L) → H¹(G_L, T_p(A_k))`. -/
theorem kummer_comp_toBaseChange :
    (kummer (A.baseChange k) L p).comp (AV.toBaseChange A) =
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepBaseChange A L p)
        1).hom.toLinearMap |>.toAddMonoidHom).comp (kummer A L p) :=
  AddMonoidHom.ext (kummer_toBaseChange (k := k))

end

end SectionConjecture.Standard.KummerBaseChange
