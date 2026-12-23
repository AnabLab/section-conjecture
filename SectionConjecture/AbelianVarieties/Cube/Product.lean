import SectionConjecture.Standard.WeilHeight
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The product `A ×_k A` of an abelian variety

* `AV.AbVarProd.prod A`: the product `A ×_k A` (the cartesian square `A.sch ⊗ A.sch` in
  schemes over `k`) as an abelian variety. Geometric integrality: for a field `K` over `k`,
  `(A × A)_K ≅ A ×_A (A_K)` is integral as a pullback of the flat, universally open,
  geometrically integral `A × A → A` along the integral noetherian `A_K → A`.
* `AV.AbVarProd.pt y z`: the point `(y, z)`, and the projections, sum and difference.
* `AV.weilHeight_pull'`: pulling back sections along a map of abelian varieties.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open scoped MonObj MonoidalCategory

noncomputable section

namespace SectionConjecture.AV

section Pull

variable {k : Type} [Field k] {A B : AbVar k} {σ : Type}

/-- Pulling back sections along a morphism `f : B → A` evaluates them at `f(y)`. -/
theorem weilHeight_pull' {K : Type} [Field K] [Algebra k K] [CharZero K]
    (s : σ → A.sch.left.Raw) (f : B.sch ⟶ A.sch) (y : B.Point K) :
    AV.weilHeight (fun i => f.left.rawMap (s i)) y =
      AV.weilHeight s (Additive.ofMul (Additive.toMul y ≫ f) : A.Point K) := by
  simp only [AV.weilHeight, AV.schemePt]
  congr 1
  funext i
  rw [← Scheme.pt.eval_pt]
  rfl

end Pull

namespace AbVarProd

variable {k : Type} [Field k] (A : AbVar k)

instance universallyOpen : UniversallyOpen A.sch.hom := inferInstance

/-- Integrality is invariant under isomorphism. -/
theorem isIntegral_of_iso {X Y : Scheme} [IsIntegral X] (e : X ≅ Y) : IsIntegral Y := by
  have : Nonempty Y := ⟨e.hom (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.inv

/-- `A × A` is geometrically integral over `k`. -/
theorem geometricallyIntegral_prod : GeometricallyIntegral (A.sch ⊗ A.sch).hom := by
  change GeometricallyIntegral (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)
  set f := A.sch.hom
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : IsIntegral (pullback f y) :=
    GeometricallyIntegral.geometrically_isIntegral (f := f) y (pullback.fst _ _)
      (pullback.snd _ _) (.of_hasPullback _ _)
  have : IsIntegral (pullback (pullback.fst f f) (pullback.fst f y)) := inferInstance
  have := isIntegral_of_iso (pullbackRightPullbackFstIso f y (pullback.fst f f))
  exact isIntegral_of_iso h.isoPullback.symm

/-- The abelian variety `A ×_k A`. -/
noncomputable abbrev prod : AbVar k where
  sch := A.sch ⊗ A.sch
  proper := by
    change IsProper (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)
    infer_instance
  integral := geometricallyIntegral_prod A
  group := inferInstance

instance : IsProper (prod A).sch.hom := (prod A).proper

instance : GeometricallyIntegral (prod A).sch.hom := (prod A).integral

variable {A} {R : Type} [CommRing R] [Algebra k R]

/-- The point `(y, z)` of `A × A`. -/
def pt (y z : A.Point R) : (prod A).Point R :=
  Additive.ofMul (CartesianMonoidalCategory.lift (Additive.toMul y) (Additive.toMul z))

/-- The first projection `A × A → A`. -/
abbrev p₁ : (prod A).sch ⟶ A.sch := CartesianMonoidalCategory.fst A.sch A.sch

/-- The second projection `A × A → A`. -/
abbrev p₂ : (prod A).sch ⟶ A.sch := CartesianMonoidalCategory.snd A.sch A.sch

theorem toMul_pt_p₁ (y z : A.Point R) :
    Additive.toMul (pt y z) ≫ p₁ = Additive.toMul y :=
  CartesianMonoidalCategory.lift_fst (Additive.toMul y) (Additive.toMul z)

theorem toMul_pt_p₂ (y z : A.Point R) :
    Additive.toMul (pt y z) ≫ p₂ = Additive.toMul z :=
  CartesianMonoidalCategory.lift_snd (Additive.toMul y) (Additive.toMul z)

theorem pt_p₁ (y z : A.Point R) :
    (Additive.ofMul (Additive.toMul (pt y z) ≫ p₁) : A.Point R) = y :=
  CartesianMonoidalCategory.lift_fst (Additive.toMul y) (Additive.toMul z)

theorem pt_p₂ (y z : A.Point R) :
    (Additive.ofMul (Additive.toMul (pt y z) ≫ p₂) : A.Point R) = z :=
  CartesianMonoidalCategory.lift_snd (Additive.toMul y) (Additive.toMul z)

theorem pt_add (y z : A.Point R) :
    (Additive.ofMul (Additive.toMul (pt y z) ≫ (p₁ * p₂)) : A.Point R) = y + z := by
  change Additive.ofMul (Additive.toMul (pt y z) ≫ (p₁ * p₂)) =
    Additive.ofMul (Additive.toMul y * Additive.toMul z)
  rw [MonObj.comp_mul, toMul_pt_p₁, toMul_pt_p₂]

theorem pt_sub (y z : A.Point R) :
    (Additive.ofMul (Additive.toMul (pt y z) ≫ (p₁ * p₂⁻¹)) : A.Point R) = y - z := by
  change Additive.ofMul (Additive.toMul (pt y z) ≫ (p₁ * p₂⁻¹)) =
    Additive.ofMul (Additive.toMul y * (Additive.toMul z)⁻¹)
  rw [MonObj.comp_mul, GrpObj.comp_inv, toMul_pt_p₁, toMul_pt_p₂]

theorem map_pt {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (y z : A.Point R) :
    (prod A).map φ (pt y z) = pt (A.map φ y) (A.map φ z) :=
  CartesianMonoidalCategory.comp_lift (specMap φ) (Additive.toMul y) (Additive.toMul z)

end AbVarProd

end SectionConjecture.AV
