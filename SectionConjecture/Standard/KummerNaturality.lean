import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.Standard.LocalKummer

/-!
# Naturality of the Kummer map in the abelian variety

Let `f : A → B` be a homomorphism of abelian varieties over a field `k`, `L` a field extension of
`k` and `p` a prime. The map `f : A(L̄) → B(L̄)` commutes with the action of `G_L`, so it induces a
morphism `T_pA → T_pB` of topological `G_L`-representations (`tateRepHom`), levelwise `f` itself
(`proj_tateRepHom`).

**Naturality of the Kummer map** (`kummer_pointHom`): for `P ∈ A(L)`,
`κ_B(f P) = H¹(f)(κ_A P)` in `H¹(G_L, T_pB)`. If `(Q_n)` is a division tower of `P`, then
`(f Q_n)` is one of `f P`, and the Kummer cocycle `σ ↦ (σ(f Q_n) - f Q_n)_n` of the latter is the
image under `f` of the Kummer cocycle of the former. The map on cohomology classes of cocycles is
`map_cocycleClass` (`Standard/ContinuousCocycles.lean`).

This is item 5 of the sketch of the final assembly of Theorem 5.1 (#719), where it is applied to
the homomorphisms `π_{n,*}`, `i_n` and `a_n` of Jacobians (#1025).
-/

open TauCeti SAV CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture.Standard.KummerNaturality

open SectionConjecture.AbelianVariety

noncomputable section

variable {k : Type} [Field k] {A B : AbelianVariety k} (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

/-- `f : A(L̄) → B(L̄)` commutes with the action of `σ ∈ G_L`. -/
theorem pointHom_act (f : A ⟶ B) (σ : Field.absoluteGaloisGroup L)
    (P : (ofTC A).Point (AlgebraicClosure L)) :
    pointHom f (AlgebraicClosure L) ((ofTC A).act (K := L) σ P) =
      (ofTC B).act (K := L) σ (pointHom f (AlgebraicClosure L) P) :=
  pointHom_map f (galHom k σ) P

/-- **The morphism `T_pA → T_pB` of `G_L`-representations** induced by a homomorphism
`f : A → B` of abelian varieties: `T_p` of `f : A(L̄) → B(L̄)`. -/
def tateRepHom (f : A ⟶ B) : tateRep (ofTC A) L p ⟶ tateRep (ofTC B) L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (pointHom f (AlgebraicClosure L))
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (pointHom_act L f σ _) }

variable {L p}

/-- `tateRepHom f` is levelwise `f`. -/
theorem proj_tateRepHom (f : A ⟶ B) (x : tateRep (ofTC A) L p) (n : ℕ) :
    (TateModule.proj n ((tateRepHom L p f).hom x) : (ofTC B).Point (AlgebraicClosure L)) =
      pointHom f (AlgebraicClosure L) (TateModule.proj n (x : TateMod (ofTC A) L p)) :=
  rfl

/-- The image under `f` of a division tower of `G_L`-fixed points. -/
def mapTower (f : A ⟶ B) (Q : kummerTowers (ofTC A) L p) : kummerTowers (ofTC B) L p :=
  ⟨fun n ↦ pointHom f (AlgebraicClosure L) ((Q : ℕ → (ofTC A).Point (AlgebraicClosure L)) n),
    fun n ↦ by rw [← map_nsmul, Q.2.1 n],
    fun σ ↦ by rw [← pointHom_act, Q.2.2 σ]⟩

/-- The Kummer cocycle of `(f Q_n)_n` is the image under `f` of that of `(Q_n)_n`. -/
theorem kummerCocycle_mapTower (f : A ⟶ B) (Q : kummerTowers (ofTC A) L p) :
    kummerCocycle (mapTower f Q) =
      ⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id _) (tateRepHom L p f) (kummerCocycle Q)⟩ := by
  have h (σ : Field.absoluteGaloisGroup L) (n : ℕ) :
      (ofTC B).act (K := L) σ
          (pointHom f _ ((Q : ℕ → (ofTC A).Point (AlgebraicClosure L)) n)) -
        pointHom f _ ((Q : ℕ → (ofTC A).Point (AlgebraicClosure L)) n) =
      pointHom f _ ((ofTC A).act (K := L) σ ((Q : ℕ → (ofTC A).Point (AlgebraicClosure L)) n) -
        (Q : ℕ → (ofTC A).Point (AlgebraicClosure L)) n) := by
    rw [map_sub, pointHom_act]
  exact Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext (h σ n))

variable [CharZero k]

/-- **Naturality of the Kummer map** in the abelian variety: for a homomorphism `f : A → B` and
`P ∈ A(L)`, `κ_B(f P) = H¹(f)(κ_A P)` in `H¹(G_L, T_pB)`. -/
theorem kummer_pointHom (f : A ⟶ B) (P : (ofTC A).Point L) :
    kummer (ofTC B) L p (pointHom f L P) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepHom L p f) 1
        (kummer (ofTC A) L p P) := by
  let Q : kummerTowers (ofTC A) L p := ⟨_, divTower_mem P⟩
  rw [kummer_eq P Q rfl, kummer_eq (pointHom f L P) (mapTower f Q)
      ((pointHom_map f _ P).symm), kummerTowerClass, kummerTowerClass, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, kummerCocycle_mapTower]
  exact (map_cocycleClass (ContinuousMonoidHom.id _) (tateRepHom L p f)
    (continuous_tateRep _ L p) (continuous_tateRep _ L p) (kummerCocycle Q)).symm

/-- Naturality of the Kummer map, as an equality of homomorphisms
`A(L) → H¹(G_L, T_pB)`. -/
theorem kummer_comp_pointHom (f : A ⟶ B) :
    (kummer (ofTC B) L p).comp (pointHom f L) =
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (tateRepHom L p f) 1).hom.toLinearMap
        |>.toAddMonoidHom).comp (kummer (ofTC A) L p) :=
  AddMonoidHom.ext (kummer_pointHom f)

end

end SectionConjecture.Standard.KummerNaturality
