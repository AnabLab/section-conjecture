import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.Defect
import SectionConjecture.Foundations.AffinePoints
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# First jets and their functoriality

Draft §2, `intnorms.tex` l.237–249. These definitions are shared by the construction
of jets from affine charts and the proofs of their geometric properties.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The ring map `W₂(R) → W₂(R')` induced by a ring map `R → R'`. -/
def truncatedWittMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    TruncatedWittVector p 2 R →+* TruncatedWittVector p 2 R' :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨(WittVector.truncate 2).comp (WittVector.map φ), fun x hx ↦ by
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

theorem truncatedWittMap_truncate {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (x : WittVector p R) :
    truncatedWittMap p φ (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.map φ x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x

variable {O : Type} [CommRing O]

/-- The structure map `O → W(F̄_p) → W(R) → W₂(R)` of `W₂(R)`-points, for an `F̄_p`-algebra `R` and
a ring map `θ : O → W(F̄_p)`. -/
def wittBase (θ : O →+* WittVector p F̄) (R : Type) [CommRing R] [Algebra F̄ R] :
    O →+* TruncatedWittVector p 2 R :=
  (WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ R)).comp θ)

theorem truncatedWittMap_comp_wittBase (θ : O →+* WittVector p F̄) {R R' : Type} [CommRing R]
    [Algebra F̄ R] [CommRing R'] [Algebra F̄ R'] (φ : R →ₐ[F̄] R') :
    (truncatedWittMap p φ.toRingHom).comp (wittBase p θ R) = wittBase p θ R' := by
  ext c
  simp only [wittBase, RingHom.comp_apply, truncatedWittMap_truncate]
  congr 1
  ext n
  simp [WittVector.map_coeff]

/-- **The first-jet scheme** of `𝒵` over `O` (draft §2 l.237–249): an `F̄_p`-scheme `jet(𝒵)`
with bijections `jet(𝒵)(R) ≃ 𝒵(W₂(R))` for `F̄_p`-algebras `R`, natural in `R`. Here `W₂(R)` is
an `O`-algebra through `θ : O → W(F̄_p)`. -/
structure JetScheme (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) where
  /-- The scheme `jet(𝒵)` over `F̄_p`. -/
  sch : Over (Spec (.of F̄))
  /-- `jet(𝒵)(R) ≃ 𝒵(W₂(R))`. -/
  equiv (R : Type) [CommRing R] [Algebra F̄ R] :
    (specOver (algebraMap F̄ R) ⟶ sch) ≃ (specOver (wittBase p θ R) ⟶ 𝒵)
  /-- The bijections are natural in the `F̄_p`-algebra `R`. -/
  equiv_naturality {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
    (φ : R →ₐ[F̄] R') (ξ : specOver (algebraMap F̄ R) ⟶ sch) :
    equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) =
      specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ) ≫
        equiv R ξ

variable {p}

/-- `g : jet(𝒵) → jet(𝒵')` is the jet of `f : 𝒵 → 𝒵'`: on `R`-points it is `f` on
`W₂(R)`-points. -/
def JetScheme.IsHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') (g : J.sch ⟶ J'.sch) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra F̄ R] (ξ : specOver (algebraMap F̄ R) ⟶ J.sch),
    J'.equiv R (ξ ≫ g) = J.equiv R ξ ≫ f

/-- **Jets of morphisms** (draft §2 l.237–249: `jet` is a functor). Every morphism `f : 𝒵 → 𝒵'`
over `O` has a jet `jet(𝒵) → jet(𝒵')` over `F̄_p`. It is the morphism that the natural map
`𝒵(W₂(R)) → 𝒵'(W₂(R))` defines by the Yoneda lemma, as a scheme is determined by its points
with values in rings. -/
theorem JetScheme.exists_isHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') :
    ∃ g : J.sch ⟶ J'.sch, J.IsHom J' f g := by
  let Φ (R : Type) [CommRing R] [Algebra F̄ R] (ξ : SAV.spec F̄ R ⟶ J.sch) :
      SAV.spec F̄ R ⟶ J'.sch :=
    (J'.equiv R).symm (J.equiv R ξ ≫ f)
  have hΦ : AffinePoints.IsNat Φ := by
    apply AffinePoints.isNat_of_specMap
    intro R R' _ _ _ _ φ ξ
    apply (J'.equiv R').injective
    change J'.equiv R' ((J'.equiv R').symm
        (J.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) ≫ f)) =
      J'.equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫
        (J'.equiv R).symm (J.equiv R ξ ≫ f))
    rw [Equiv.apply_symm_apply, J.equiv_naturality, J'.equiv_naturality,
      Equiv.apply_symm_apply, Category.assoc]
  refine ⟨AffinePoints.glue Φ hΦ, ?_⟩
  intro R _ _ ξ
  rw [show ξ ≫ AffinePoints.glue Φ hΦ = Φ R ξ from AffinePoints.comp_glue Φ hΦ R ξ]
  exact (J'.equiv R).apply_symm_apply _

end SectionConjecture.LocalCover
