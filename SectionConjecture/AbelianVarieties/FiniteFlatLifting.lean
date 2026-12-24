import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Deep.Integral.Roots
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Lifting residue points of finite flat schemes

Over a valuation subring of an algebraically closed field, every residue point of a
finite flat scheme lifts to a section. Applied to the torsion kernels of a good model,
this gives the finite-level lifting step in draft §4 (`splitlocal.tex`, lines 15–23).
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.AV

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

open OAI.NumberTheory.Transcendence.Deep in
private theorem exists_lift_residue_hom {B : Type} [CommRing B] (i : W →+* B)
    (hfin : i.Finite) (hflat : i.Flat) (φ : B →+* IsLocalRing.ResidueField W)
    (hφ : φ.comp i = IsLocalRing.residue W) :
    ∃ ψ : B →+* W, ψ.comp i = RingHom.id W ∧ (IsLocalRing.residue W).comp ψ = φ := by
  let : Algebra W B := i.toAlgebra
  have : Module.Finite W B := hfin
  have : Module.Flat W B := hflat
  -- Choose a prime over the generic point specializing to the given residue point.
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P, hP, hprime, hover⟩ := Ideal.exists_ideal_le_liesOver_of_le (RingHom.ker φ)
    (show (⊥ : Ideal W) ≤ (RingHom.ker φ).under W from bot_le)
  -- The structure map identifies W with the finite domain B/P.
  have hinj : Function.Injective (algebraMap W (B ⧸ P)) := by
    rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.Quotient.mk_comp_algebraMap,
      ← RingHom.comap_ker, Ideal.mk_ker]
    exact hover.over.symm
  have hsurj : Function.Surjective (algebraMap W (B ⧸ P)) :=
    fun b => (aic_val W).range_integral (Algebra.IsIntegral.isIntegral b)
  let e := RingEquiv.ofBijective (algebraMap W (B ⧸ P)) ⟨hinj, hsurj⟩
  let ψ := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  refine ⟨ψ, RingHom.ext fun w => e.symm_apply_apply w, RingHom.ext fun b => ?_⟩
  rw [← hφ]
  change φ (i (ψ b)) = φ b
  apply (RingHom.sub_mem_ker_iff φ).mp
  apply hP
  apply Ideal.Quotient.eq.mp
  exact e.apply_symm_apply (Ideal.Quotient.mk P b)

/-- Every residue point of a finite flat scheme over a valuation subring of an
algebraically closed field lifts to a section through that point. -/
theorem exists_section_of_finite_flat {X : Scheme.{0}} (f : X ⟶ Spec (.of W))
    [IsFinite f] [Flat f] (x : Spec (.of (IsLocalRing.ResidueField W)) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue W))) :
    ∃ s : Spec (.of W) ⟶ X, s ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) ≫ s = x := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let e := X.isoSpec
  let i := Spec.preimage (e.inv ≫ f)
  let φ := Spec.preimage (x ≫ e.hom)
  have hi : Spec.map i = e.inv ≫ f := Spec.map_preimage _
  have hφ : Spec.map φ = x ≫ e.hom := Spec.map_preimage _
  have hfin : i.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hi]
    infer_instance
  have hflat : i.hom.Flat := by
    rw [← Flat.SpecMap_iff, hi]
    infer_instance
  have hcomp : φ.hom.comp i.hom = IsLocalRing.residue W := by
    have h : Spec.map (i ≫ φ) = Spec.map (CommRingCat.ofHom (IsLocalRing.residue W)) := by
      rw [Spec.map_comp, hφ, hi, Category.assoc, e.hom_inv_id_assoc, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  obtain ⟨ψ, hψ, hres⟩ := exists_lift_residue_hom W i.hom hfin hflat φ.hom hcomp
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ e.inv, ?_, ?_⟩
  · have hs : i ≫ CommRingCat.ofHom ψ = 𝟙 _ := CommRingCat.hom_ext hψ
    rw [Category.assoc, ← hi, ← Spec.map_comp, hs, Spec.map_id]
  · have hr : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (IsLocalRing.residue W) = φ :=
      CommRingCat.hom_ext hres
    rw [← Category.assoc, ← Spec.map_comp, hr, hφ, Category.assoc, e.hom_inv_id, Category.comp_id]

end SectionConjecture.AV
