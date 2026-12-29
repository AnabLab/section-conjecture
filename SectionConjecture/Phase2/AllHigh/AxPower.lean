import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.AbelianVarieties.Represented

/-!
# Projections and coordinate inclusions for finite powers

For the power of an abelian variety used in §3, `lem:ax-product`, both maps are natural on
points with values in arbitrary algebras. Thus they are represented by scheme morphisms.
-/

set_option autoImplicit false
noncomputable section

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2.AllHigh

open AV

variable {k : Type} [Field k] {A B : AbVar k}

private theorem represented_of_natural
    (f : ∀ (R : Type) [CommRing R] [Algebra k R], A.Point R →+ B.Point R)
    (h : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (φ : R →ₐ[k] S) (x : A.Point R), f S (A.map φ x) = B.map φ (f R x)) :
    Represented (f k) := by
  let F : ∀ (R : Type) [CommRing R] [Algebra k R],
      (spec k R ⟶ A.sch) → (spec k R ⟶ B.sch) :=
    fun R _ _ p => Additive.toMul (f R (Additive.ofMul p))
  have hF : AffinePoints.IsNat F := by
    apply AffinePoints.isNat_of_specMap
    intro R S _ _ _ _ φ p
    exact congrArg Additive.toMul (h R S φ (Additive.ofMul p))
  exact ⟨AffinePoints.glue F hF, fun x =>
    (AffinePoints.comp_glue F hF k (Additive.toMul x)).symm⟩

/-- The ambient power of the abelian variety for a product of `s` subvarieties. -/
abbrev ambientPower (A : AbVar k) (s : ℕ) := piFin s fun _ => A

variable (A) {s : ℕ} (R : Type) [CommRing R] [Algebra k R]

/-- Projection from the ambient power to one coordinate. -/
def powerProjection (i : Fin s) : (ambientPower A s).Point R →+ A.Point R :=
  (Pi.evalAddMonoidHom (fun _ : Fin s => A.Point R) i).comp
    (piFinPointEquiv R s fun _ => A).toAddMonoidHom

/-- Inclusion into one coordinate of the ambient power. -/
def powerInclusion (i : Fin s) : A.Point R →+ (ambientPower A s).Point R where
  toFun x := (piFinPointEquiv R s fun _ => A).symm (Pi.single i x)
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add, map_add]

variable {R}

/-- The coordinate projections are algebraic. -/
theorem represented_powerProjection (i : Fin s) :
    Represented (powerProjection A k i) := by
  refine represented_of_natural (A := ambientPower A s) (B := A)
    (fun R _ _ => powerProjection A R i) ?_
  intro R S _ _ _ _ φ x
  exact congrFun (piFinPointEquiv_map φ s (fun _ => A) x) i

/-- The coordinate inclusions are algebraic. -/
theorem represented_powerInclusion (i : Fin s) :
    Represented (powerInclusion A k i) := by
  refine represented_of_natural (A := A) (B := ambientPower A s)
    (fun R _ _ => powerInclusion A R i) ?_
  intro R S _ _ _ _ φ x
  apply (piFinPointEquiv S s fun _ => A).injective
  change _ = piFinPointEquiv S s (fun _ => A)
    ((piFin s fun _ => A).map φ (powerInclusion A R i x))
  rw [piFinPointEquiv_map]
  simp only [powerInclusion, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  funext j
  by_cases h : i = j <;> simp [h]

/-- Every point is the sum of its components in the coordinate subgroups. -/
theorem sum_powerInclusion_projection (x : (ambientPower A s).Point R) :
    ∑ i : Fin s, powerInclusion A R i (powerProjection A R i x) = x := by
  apply (piFinPointEquiv R s fun _ => A).injective
  rw [map_sum]
  funext i
  simp [powerInclusion, powerProjection, Finset.sum_apply, Pi.single_apply]

end SectionConjecture.Phase2.AllHigh
