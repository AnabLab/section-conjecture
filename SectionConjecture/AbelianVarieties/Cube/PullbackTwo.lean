import SectionConjecture.AbelianVarieties.Cube.Bridge
import SectionConjecture.AbelianVarieties.Cube.Descent

/-!
# `[2]^* L ≅ L^3 ⊗ [-1]^* L`

Over an algebraic closure `k̄` of `k`, the theorem of the cube (`AV.CubeAlgebra.value_two`
on `bc A`) gives the identity of Picard classes. The bridge `AV.Bridge.toPic` carries it
back to `X.Line` on `A_k̄`, and the descent `AV.Descent.isomorphic_one_of_pullback` brings
it down to `A`.

Mumford, *Abelian Varieties*, §6, Corollary 3; Milne, *Abelian Varieties*, Corollary 5.4.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.AV.PullbackTwo

open SectionConjecture.AV.AbVarBC OAI.AlgebraicGeometry.Quotients.FiniteDescent

variable {k : Type} [Field k] (A : AbVar k)

/-- The projection `A_k̄ → A`. -/
noncomputable abbrev π : (bc A).left ⟶ A.sch.left := pullback.fst A.sch.hom (bcMap k)

variable {A} {B : AbVar k}

/-- Base change of a morphism `B → A` to `k̄`. -/
noncomputable abbrev bcHom (φ : B.sch ⟶ A.sch) : bc B ⟶ bc A :=
  (Over.pullback (bcMap k)).map φ

theorem bcHom_left_π (φ : B.sch ⟶ A.sch) : (bcHom φ).left ≫ π A = π B ≫ φ.left := by
  change ((Over.pullback (bcMap k)).map φ).left ≫ pullback.fst A.sch.hom (bcMap k) = _
  exact pullback.lift_fst _ _ _

/-- The Picard value of the bridged pullback of `L` along a base-changed endomorphism. -/
theorem value_bcHom (L : A.sch.left.Line) (φ : B.sch ⟶ A.sch) :
    CubePicardValue.Construction.CubePicardClass.value (bc A)
        (Bridge.toLineBundle ((π A).lineMap L)) (bcHom φ) =
      Bridge.toPic _ ((π B).lineMap (φ.left.lineMap L)) := by
  unfold CubePicardValue.Construction.CubePicardClass.value
  rw [← Bridge.toPic_apply, ← Bridge.toPic_lineMap]
  congr 1
  rw [← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap, bcHom_left_π, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]

variable (A) in
theorem bcHom_id : bcHom (𝟙 A.sch) = 𝟙 (bc A) :=
  (Over.pullback (bcMap k)).map_id A.sch

theorem bcHom_mul (φ ψ : B.sch ⟶ A.sch) : bcHom (φ * ψ) = bcHom φ * bcHom ψ :=
  Functor.map_mul (Over.pullback (bcMap k)) φ ψ

theorem bcHom_inv (φ : B.sch ⟶ A.sch) : bcHom φ⁻¹ = (bcHom φ)⁻¹ :=
  Functor.map_inv' (Over.pullback (bcMap k)) φ

theorem isomorphic_iff_mul_inv {X : Scheme.{0}} {L M : X.Line} :
    L.Isomorphic M ↔ (L * M⁻¹).Isomorphic 1 := by
  constructor
  · intro h
    have := h.mul (LineBundle.Isomorphic.refl M⁻¹)
    rwa [mul_inv_cancel] at this
  · intro h
    have := h.mul (LineBundle.Isomorphic.refl M)
    rwa [inv_mul_cancel_right, one_mul] at this

variable (A) in
/-- `[2]^* L ≅ L^3 ⊗ [-1]^* L` (Mumford, *Abelian Varieties*, §6, Corollary 3). -/
theorem pullback_two (L : A.sch.left.Line) :
    (Scheme.Hom.lineMap (𝟙 A.sch * 𝟙 A.sch).left L).Isomorphic
      (L ^ 3 * Scheme.Hom.lineMap (GrpObj.inv : A.sch ⟶ A.sch).left L) := by
  have h := CubeAlgebra.value_two (bc A) (Bridge.toLineBundle ((π A).lineMap L)) (𝟙 (bc A))
  rw [← bcHom_id A, ← bcHom_mul, ← bcHom_inv, ← GrpObj.inv_eq_inv, value_bcHom, value_bcHom,
    value_bcHom, Over.id_left, Scheme.Hom.id_lineMap, MonoidHom.id_apply, ← map_pow,
    ← map_mul, ← map_pow, ← map_mul, Bridge.toPic_eq_iff] at h
  rw [isomorphic_iff_mul_inv]
  refine Descent.isomorphic_one_of_pullback (K := AlgebraicClosure k) A.sch.hom _ ?_
  rw [map_mul, map_inv, ← isomorphic_iff_mul_inv]
  exact h

end SectionConjecture.AV.PullbackTwo
