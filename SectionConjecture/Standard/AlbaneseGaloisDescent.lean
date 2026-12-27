import SectionConjecture.Foundations.GaloisConjugate
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.Standard.GaloisDescentInfinite

/-!
# Galois descent of the Albanese property

Let `L / K` be a Galois extension, possibly infinite, `Y` a quasi-compact quasi-separated scheme
over `K` with a rational point `y`, and `a : Y → J` a morphism to an abelian variety. If the base
change `a_L : Y_L → J_L` is an Albanese map at `y_L`, then `a` is an Albanese map at `y`
(`isAlbanese_of_baseChange`).

For a pointed `g : Y → A`, the homomorphism `φ_L : J_L → A_L` with `a_L ≫ φ_L = g_L` is unique,
so it is fixed by the conjugation `galoisConjHomAV σ` for every `σ ∈ Gal(L/K)`. It descends to a
morphism `J → A` (`Standard.exists_galoisDescent_hom_of_isGalois`), which fixes the identity, so
is a homomorphism by rigidity. Base change to `L` is faithful (`epi_baseChangeFst`), which gives
the factorisation over `K` and its uniqueness.

Used for the Abel map of good models on the special fibre (`LocalCover.exists_closedFibre_abel`):
the Albanese property is first obtained over the residue field of the inertia field, an algebraic
closure of the residue field.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open Standard (galoisConj baseChangeField)
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- Base change to a field is faithful: `Y_L → Y` is an epimorphism. -/
theorem baseChangeField_map_injective {Y Z : Over (Spec (.of K))} {g₁ g₂ : Y ⟶ Z}
    (h : (Over.pullback sL).map g₁ = (Over.pullback sL).map g₂) : g₁ = g₂ := by
  ext1
  rw [← cancel_epi (pullback.fst Y.hom sL)]
  have h' := congrArg (fun g ↦ g.left ≫ pullback.fst Z.hom sL) h
  simpa only [Over.pullback_map_left, pullback.lift_fst] using h'

/-- Base change to a field is faithful on rational points. -/
theorem baseChangeField_point_injective {Z : Over (Spec (.of K))} {y₁ y₂ : 𝟙_ _ ⟶ Z}
    (h : Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y₁ =
      Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y₂) : y₁ = y₂ :=
  baseChangeField_map_injective ((cancel_epi _).mp h)

/-- A morphism that is the base change of a morphism over `K` is fixed by Galois conjugation. -/
theorem galoisConjHom_map (σ : L ≃ₐ[K] L) {Y Z : Over (Spec (.of K))} (g : Y ⟶ Z) :
    galoisConjHom σ ((Over.pullback sL).map g) = (Over.pullback sL).map g := by
  rw [galoisConjHom_eq_self_iff]
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      Standard.galoisConj_fst, Standard.galoisConj_fst_assoc]
  · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      Standard.galoisConj_snd]
    rw [pullback.lift_snd_assoc]

/-- **The Albanese property descends along a Galois extension.** Let `L / K` be Galois, `Y` a
quasi-compact quasi-separated scheme over `K` with a rational point `y`, and `a : Y → J` a
morphism to an abelian variety. If the base change `a_L` is an Albanese map at `y_L`, then `a`
is an Albanese map at `y`. -/
theorem isAlbanese_of_baseChange [IsGalois K L] {Y : Over (Spec (.of K))}
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    {J : AbelianVariety K} {a : Y ⟶ J.toOver}
    (h : IsAlbanese (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y)
      (J := J.baseChange L) ((Over.pullback sL).map a)) :
    IsAlbanese y a := by
  refine ⟨baseChangeField_point_injective (L := L) ?_, fun A g hg ↦ ?_⟩
  · rw [Functor.map_comp, ← Category.assoc]
    exact h.comp_eq_one.trans (unitBC_eq J)
  -- the factorisation over `L`
  have hgL : (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y) ≫
      (Over.pullback sL).map g = η[(A.baseChange L).toOver] := by
    rw [Category.assoc, ← Functor.map_comp, hg]
    exact (unitBC_eq A).symm
  obtain ⟨φL, hφL, huniq⟩ := h.existsUnique_fac (A.baseChange L) ((Over.pullback sL).map g) hgL
  -- it commutes with the Galois action
  have hfix (σ : L ≃ₐ[K] L) : galoisConjHom σ (toBCHom φL) = toBCHom φL := by
    have := huniq (galoisConjHomAV σ φL) (by
      change (Over.pullback sL).map a ≫ toBCHom (galoisConjHomAV σ φL) = (Over.pullback sL).map g
      rw [toBCHom_galoisConjHomAV, ← galoisConjHom_map σ a, ← galoisConjHom_comp]
      change galoisConjHom σ ((Over.pullback sL).map a ≫ toBCHom φL) = (Over.pullback sL).map g
      rw [show (Over.pullback sL).map a ≫ toBCHom φL = (Over.pullback sL).map g from hφL,
        galoisConjHom_map])
    rw [← toBCHom_galoisConjHomAV, this]
  obtain ⟨φ₀, hφ₀⟩ := Standard.exists_galoisDescent_hom_of_isGalois J.toOver A.toOver
    (toBCHom φL) fun σ ↦ (galoisConjHom_eq_self_iff σ _).mp (hfix σ)
  have hone : η[J.toOver] ≫ φ₀ = η[A.toOver] := by
    apply baseChangeField_point_injective (L := L)
    rw [Functor.map_comp, hφ₀, ← Category.assoc, ← unitBC_eq, ← unitBC_eq]
    exact unitBC_toBCHom φL
  have hfac : a ≫ φ₀ = g := by
    apply baseChangeField_map_injective (L := L)
    rw [Functor.map_comp, hφ₀]
    exact hφL
  refine ⟨(Hom.equivPointed J A).symm ⟨φ₀, hone⟩, ?_, fun ψ hψ ↦ ?_⟩
  · change a ≫ Hom.toOverHom ((Hom.equivPointed J A).symm ⟨φ₀, hone⟩) = g
    rw [Hom.toOverHom_equivPointed_symm_apply]
    exact hfac
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_equivPointed_symm_apply]
    apply baseChangeField_map_injective (L := L)
    rw [hφ₀]
    have hψ' : (Over.pullback sL).map a ≫ toBCHom (Hom.baseChange ψ L) =
        (Over.pullback sL).map g := by
      rw [toBCHom_baseChange, ← Functor.map_comp]
      exact congrArg _ hψ
    rw [← huniq (Hom.baseChange ψ L) hψ', toBCHom_baseChange]

end SectionConjecture
