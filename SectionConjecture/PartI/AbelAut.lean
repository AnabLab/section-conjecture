import SectionConjecture.PartI.CoordEndo
import SectionConjecture.PartI.GenericAbel
import SectionConjecture.Foundations.DeckAction

/-!
# Abel values under an automorphism of the curve

Draft §7, layerfinite.tex l.101–110: a deck transformation `τ` of a cover acts on the Abel
values of its points through the pushforward `τ_*` on the Jacobian, up to a constant. For a curve
`Y` over `E` with a coherent Abel–Jacobi system, a field `k` over `E`, a base point `q ∈ Y(k)` and
an automorphism `τ` of `Y_k`: if two points `y`, `y'` over a field `L ⊇ k` satisfy `y' = τ ∘ y`,
then `AJ_q(y') = τ_*(AJ_q(y)) + c` for a constant `c ∈ J(k)`
(`SmoothProjCurve.AbelJacobiSystem.exists_abelValue_aut`).
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve.AbelJacobiSystem

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry SAV
open CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {E k L : Type} [Field E] [Field k] [Algebra E k] [Field L] [Algebra E L]
  {Y : SmoothProjCurve E} (𝒥 : Y.AbelJacobiSystem)

/-- **Abel values under an automorphism of the curve** (layerfinite.tex l.101–110, where the deck
transformations act on the Abel values through the Jacobian). Let `τ` be an automorphism of `Y_k`,
and `y`, `y'` two points of `Y` over a field `L`, made a field over `k` by `κ`, with `y' = τ ∘ y` as
points of `Y_k`. Then the Abel value of `y'` based at `q ∈ Y(k)` is `τ_*` of that of `y`, plus the
image of a point of `J(k)`; here `τ_* = autAction τ` acts on `J(L)` through `κ` (`endPointVia`).

Proof. `AJ_q ≫ τ_* = τ ≫ AJ_{τ(q)}` (`abelJacobi_pushforwardAt`, `autAction_apply`), and
`AJ_{τ(q)} = AJ_q - AJ_q(τ(q))` (`abelJacobi_translate`). Evaluating at `y` through `κ`:
`AJ_q(y') = AJ_q(τ(y)) = τ_*(AJ_q(y)) + AJ_q(τ(q))`, and `c = AJ_q(τ(q))` is defined over `k`. -/
theorem exists_abelValue_aut (q : Y.Point k) (τ : Aut (Y.baseChange k)) (κ : k →ₐ[E] L)
    (y y' : SAV.spec E L ⟶ Y.toOver)
    (h : baseChangePoint κ y' = baseChangePoint κ y ≫ τ.hom.left) :
    ∃ c : (ofTC 𝒥.J).Point k,
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k q) κ y' =
        AbelianVariety.endPointVia (𝒥.autAction k q τ) κ
          (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k q) κ y) + (ofTC 𝒥.J).map κ c := by
  let := κ.toRingHom.toAlgebra
  have : IsScalarTower E k L := IsScalarTower.of_algebraMap_eq fun x ↦ (κ.commutes x).symm
  -- The points of `Y_k` over `L` given by `y`, `y'`.
  let w (z : SAV.spec E L ⟶ Y.toOver) : SAV.spec k L ⟶ Y.baseChange k :=
    Over.homMk (baseChangePoint κ z) (pullback.lift_snd _ _ _)
  have hw : w y' = w y ≫ τ.hom := by
    ext1
    exact h
  -- Abel values are the images of points of `J_k` over `L`.
  have hval (z : SAV.spec E L ⟶ Y.toOver) : abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k q) κ z =
      AV.baseChangePointEquiv (ofTC 𝒥.J) L
        (Additive.ofMul (w z ≫ 𝒥.abelJacobi k q) : ((ofTC 𝒥.J).baseChange k).Point L) := by
    have e := AV.baseChangePointEquiv_left (ofTC 𝒥.J) L
      (Additive.ofMul (w z ≫ 𝒥.abelJacobi k q) : ((ofTC 𝒥.J).baseChange k).Point L)
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ e.symm
    exact (Category.assoc _ _ _).symm
  -- `τ` acts on the Abel–Jacobi map through `autAction`, up to the constant `[τ(q) - q]`.
  have hτ : τ.hom ≫ 𝒥.abelJacobi k q =
      (𝒥.abelJacobi k q ≫
        AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom (𝒥.autAction k q τ))) *
        (toUnit _ ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) := by
    rw [autAction_apply, abelJacobi_pushforwardAt, 𝒥.abelJacobi_translate k q (q ≫ τ.hom),
      GrpObj.comp_div, comp_toUnit_assoc, div_mul_cancel]
  -- The constant: `c = AJ_q(τ(q))`, a point of `J_k` over `k`, hence of `J` over `k`.
  refine ⟨AV.baseChangePointEquiv (ofTC 𝒥.J) k
    (Additive.ofMul (toUnit (SAV.spec k k) ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) :
      ((ofTC 𝒥.J).baseChange k).Point k), ?_⟩
  have hκ : (Algebra.ofId k L).restrictScalars E = κ := AlgHom.ext fun _ ↦ rfl
  have hc : (ofTC 𝒥.J).map κ (AV.baseChangePointEquiv (ofTC 𝒥.J) k
      (Additive.ofMul (toUnit (SAV.spec k k) ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) :
        ((ofTC 𝒥.J).baseChange k).Point k)) =
      AV.baseChangePointEquiv (ofTC 𝒥.J) L
        (Additive.ofMul (toUnit (SAV.spec k L) ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) :
          ((ofTC 𝒥.J).baseChange k).Point L) := by
    have e := AV.baseChangePointEquiv_map (ofTC 𝒥.J) k (Algebra.ofId k L)
      (Additive.ofMul (toUnit (SAV.spec k k) ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) :
        ((ofTC 𝒥.J).baseChange k).Point k)
    rw [hκ] at e
    refine e.symm.trans (congrArg _ ?_)
    exact congrArg Additive.ofMul (comp_toUnit_assoc _ _)
  -- `τ_*` acts on `J(L)` through the point map of `J_k`.
  have hE : AbelianVariety.endPointVia (𝒥.autAction k q τ) κ
      (AV.baseChangePointEquiv (ofTC 𝒥.J) L
        (Additive.ofMul (w y ≫ 𝒥.abelJacobi k q) : ((ofTC 𝒥.J).baseChange k).Point L)) =
      AV.baseChangePointEquiv (ofTC 𝒥.J) L
        (Additive.ofMul ((w y ≫ 𝒥.abelJacobi k q) ≫
          AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom (𝒥.autAction k q τ))) :
          ((ofTC 𝒥.J).baseChange k).Point L) := by
    change AbelianVariety.endPointAux (k := k) (𝒥.autAction k q τ) _ = _
    rw [AbelianVariety.endPointAux_apply]
    refine congrArg _ ((congrArg _ (AddEquiv.symm_apply_apply _ _)).trans ?_)
    rfl
  have key : w y' ≫ 𝒥.abelJacobi k q = ((w y ≫ 𝒥.abelJacobi k q) ≫
      AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom (𝒥.autAction k q τ))) *
      (toUnit (SAV.spec k L) ≫ (q ≫ τ.hom) ≫ 𝒥.abelJacobi k q) := by
    rw [hw, Category.assoc (w y) τ.hom, hτ, MonObj.comp_mul, comp_toUnit_assoc]
    simp only [Category.assoc]
  rw [hval, hval, hE, hc]
  exact (congrArg _ (congrArg Additive.ofMul key)).trans
    (map_add (AV.baseChangePointEquiv (ofTC 𝒥.J) L) _ _)

end SectionConjecture.SmoothProjCurve.AbelJacobiSystem
