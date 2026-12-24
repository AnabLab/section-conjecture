import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import SectionConjecture.Foundations.AbVarBridge
import OAI.NumberTheory.ShaAV.Pow.Etale

/-!
# Homomorphism groups of abelian varieties are torsion-free

If a positive multiple `m f` of a homomorphism of abelian varieties `f : A → B` over a field of
characteristic zero is zero, then `f` is zero. In the multiplicative notation of `TauCeti` for
the group `A ⟶ B`, `f ^ m = 1` implies `f = 1`. Used by the reduction of
`SplitLocal.exists_split_factors` (#1302).

Neither Mathlib, TauCeti nor openai/math states this. It follows from openai/math's étaleness
and surjectivity of `[m]` in characteristic zero (`SAV.AbVar.times_etale`,
`SAV.AbVar.times_surj`): a flat surjective morphism is an epimorphism
(`AlgebraicGeometry.Flat.epi_of_flat_of_surjective`).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

/-- The group `Hom(A, B)` of homomorphisms of abelian varieties over a field of characteristic
zero is torsion-free: if `m f = 0` with `m > 0`, then `f = 0`, because `m f = f ∘ [m]_A` and
`[m]_A` is an epimorphism (D. Mumford, *Abelian Varieties*, 2nd ed., 1974, §4, Application 2,
and §19, Theorem 3). The group law on `A ⟶ B` is written multiplicatively, so `m f = 0` reads
`f ^ m = 1`. -/
theorem hom_eq_one_of_pow_eq_one {K : Type} [Field K] [CharZero K] {A B : AbelianVariety K}
    {f : A ⟶ B} {m : ℕ} (hm : 0 < m) (h : f ^ m = 1) : f = 1 := by
  have hpow (n : ℕ) : AbelianVariety.Hom.toOverHom (f ^ n) =
      AbelianVariety.Hom.toOverHom f ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, AbelianVariety.Hom.toOverHom_one]
    | succ n ih => rw [pow_succ, AbelianVariety.Hom.toOverHom_mul, ih, pow_succ]
  have : Etale (𝟙 A.toOver ^ m).left := (ofTC A).times_etale hm
  have : Surjective (𝟙 A.toOver ^ m).left := (ofTC A).times_surj hm
  have : Epi (𝟙 A.toOver ^ m).left := Flat.epi_of_flat_of_surjective _
  have : Epi (𝟙 A.toOver ^ m) := Over.epi_of_epi_left _
  apply AbelianVariety.Hom.toOverHom_injective
  rw [← cancel_epi (𝟙 A.toOver ^ m), AbelianVariety.Hom.toOverHom_one, MonObj.comp_one,
    MonObj.pow_comp, Category.id_comp, ← hpow, h, AbelianVariety.Hom.toOverHom_one]

end SectionConjecture.Standard
