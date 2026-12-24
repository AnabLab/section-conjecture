import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Standard.LocalKummer

/-!
# The Kummer map commutes with base change of the ground field

Let `A` be an abelian variety over `K`, `K → k → L` field extensions and `p` a prime. Points of
`A` over a `k`-field go to points of the base change `A_k` (`AV.toBaseChange`), compatibly with
the action of `G_L` on `L̄`-points (`toBaseChange_act`). So `AV.toBaseChange` induces a morphism
`T_pA → T_pA_k` of topological `G_L`-representations (`tateRepBaseChange`), levelwise
`AV.toBaseChange` itself (`proj_tateRepBaseChange`). It maps division towers of `P` to division
towers of its image (`mapTower`), and so (`kummer_toBaseChange`), for `P ∈ A(L)`,
`κ_{A_k}(P) = H¹(toBaseChange)(κ_A P)` in `H¹(G_L, T_pA_k)`.

This is used in the final assembly of Theorem 5.1 (#719), to carry `loc_v c_{n,x} = κ(P)` through
`globalToLocalPoint` (`PartI/MetroComparisonCompat.lean`), together with the naturality of the
Kummer map in the abelian variety (`KummerNaturality.kummer_pointHom`).
-/

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard.KummerBaseChange

noncomputable section

variable {K k : Type} [Field K] [Field k] [Algebra K k] (A : AbVar K) (L : Type) [Field L]
  [Algebra K L] [Algebra k L] [IsScalarTower K k L] (p : ℕ) [Fact p.Prime]

/-- `AV.toBaseChange` commutes with the action of `σ ∈ G_L` on `L̄`-points. -/
theorem toBaseChange_act (σ : Field.absoluteGaloisGroup L) (P : A.Point (AlgebraicClosure L)) :
    AV.toBaseChange (k := k) A (A.act (K := L) σ P) =
      (A.baseChange k).act (K := L) σ (AV.toBaseChange A P) := by
  change _ = (A.baseChange k).map (galHom k σ) _
  rw [AV.map_toBaseChange]
  rfl

/-- `AV.toBaseChange` commutes with the inclusion of `L`-points into `L̄`-points. -/
theorem toBaseChange_toGeom (P : A.Point L) :
    AV.toBaseChange (k := k) A (A.toGeom L P) =
      (A.baseChange k).toGeom L (AV.toBaseChange A P) := by
  change _ = (A.baseChange k).map (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) _
  rw [AV.map_toBaseChange]
  rfl

/-- **The morphism `T_pA → T_pA_k` of `G_L`-representations** induced by base change of points:
`T_p` of `AV.toBaseChange : A(L̄) → A_k(L̄)`. -/
def tateRepBaseChange : tateRep A L p ⟶ tateRep (A.baseChange k) L p :=
  TopRep.ofHom
    { toLinearMap :=
        TateModule.mapLinearMap (AV.toBaseChange (k := k) (L := AlgebraicClosure L) A)
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (toBaseChange_act A L σ _) }

variable {A L p}

/-- `tateRepBaseChange` is levelwise `AV.toBaseChange`. -/
theorem proj_tateRepBaseChange (x : tateRep A L p) (n : ℕ) :
    (TateModule.proj n ((tateRepBaseChange (k := k) A L p).hom x) :
        (A.baseChange k).Point (AlgebraicClosure L)) =
      AV.toBaseChange A (TateModule.proj n (x : TateMod A L p) : A.Point (AlgebraicClosure L)) :=
  rfl

/-- The image `(toBaseChange Q_n)_n` of a division tower of `G_L`-fixed points. -/
def mapTower (Q : kummerTowers A L p) : kummerTowers (A.baseChange k) L p :=
  ⟨fun n ↦ AV.toBaseChange A ((Q : ℕ → A.Point (AlgebraicClosure L)) n),
    fun n ↦ by rw [← map_nsmul, Q.2.1 n],
    fun σ ↦ by rw [← toBaseChange_act, Q.2.2 σ]⟩

/-- The Kummer cocycle of `(toBaseChange Q_n)_n` is the image of that of `(Q_n)_n`. -/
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
`κ_{A_k}(P) = H¹(toBaseChange)(κ_A P)` in `H¹(G_L, T_pA_k)`. -/
theorem kummer_toBaseChange (P : A.Point L) :
    kummer (A.baseChange k) L p (AV.toBaseChange A P) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepBaseChange A L p) 1
        (kummer A L p P) := by
  let Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  rw [kummer_eq P Q rfl, kummer_eq (AV.toBaseChange A P) (mapTower Q)
      (toBaseChange_toGeom A L P), kummerTowerClass, kummerTowerClass, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, kummerCocycle_mapTower]
  exact (map_cocycleClass (ContinuousMonoidHom.id _) (tateRepBaseChange A L p)
    (continuous_tateRep _ L p) (continuous_tateRep _ L p) (kummerCocycle Q)).symm

/-- `kummer_toBaseChange` as an equality of homomorphisms `A(L) → H¹(G_L, T_pA_k)`. -/
theorem kummer_comp_toBaseChange :
    (kummer (A.baseChange k) L p).comp (AV.toBaseChange A) =
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepBaseChange A L p)
        1).hom.toLinearMap.toAddMonoidHom).comp (kummer A L p) :=
  AddMonoidHom.ext kummer_toBaseChange

end

end SectionConjecture.Standard.KummerBaseChange

