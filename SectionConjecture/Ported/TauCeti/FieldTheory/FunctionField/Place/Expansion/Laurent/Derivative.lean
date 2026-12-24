/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/FieldTheory/FunctionField/Place/Expansion/Laurent/Derivative.lean
-/
module

public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.Helpers
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import SectionConjecture.Ported.TauCeti.RingTheory.LaurentSeries.Derivative
public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.ChangeOfUniformizer

/-!
# Laurent expansions and derivatives

Expansion in a separating uniformizer intertwines the function field derivative and
formal Laurent differentiation. This identifies the factor in the change of uniformizer
formula with the derivative in the function field.
-/

public section

open scoped LaurentSeries IntermediateField


namespace TauCeti

/-- **Laurent expansions of derivatives.** Let `t` be a separating element of `F / k` and let
`e : F → A((X))` be a `k`-algebra map into Laurent series over a `k`-algebra `A` with `e t = X`.
Then `e` carries `dz/dt` to the formal derivative of `e z`. -/
theorem algHom_derivativeOfSeparating {k F A : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing A] [Algebra k A] {t : F} (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {e : F →ₐ[k] LaurentSeries A} (he : e t = HahnSeries.single 1 1) (z : F) :
    e (derivativeOfSeparating htr z) = LaurentSeries.derivative A (e z) := by
  -- Give `A((X))` the `F`-algebra structure induced by the expansion map.
  let _ : Algebra F (LaurentSeries A) := e.toRingHom.toAlgebra
  -- The `k`-module structure on `A((X))` found by instance search is the coefficientwise one.
  have hek (c : k) (z : F) : e (c • z) = c • e z := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurentSeries_algebraMap_mul_eq_smul]
  have _ : IsScalarTower k F (LaurentSeries A) := ⟨fun c z f ↦ by
    -- The induced algebra acts by multiplication with the expansion of the scalar.
    change e (c • z) * f = c • (e z * f)
    rw [hek, ← laurentSeries_algebraMap_mul_eq_smul, ← laurentSeries_algebraMap_mul_eq_smul,
      mul_assoc]⟩
  -- The source of the Laurent derivation uses algebra scalars, while its target uses
  -- coefficientwise scalars. Both actions factor through `A`, giving scalar compatibility.
  have _ : @IsScalarTower k A (LaurentSeries A)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun c ↦ by
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  have _ : IsScalarTower k A (LaurentSeries A) := ⟨fun c a f ↦ by
    ext n
    simp only [HahnSeries.coeff_smul, Algebra.smul_def, Algebra.algebraMap_self,
      RingHom.id_apply, mul_assoc]⟩
  let D : Derivation k F (LaurentSeries A) :=
    ((laurentSeriesDerivation A).restrictScalars k).compAlgebraMap F
  -- By the chain rule `D z = (dz/dt) • D t`, and `D t = (X)' = 1`. Unfolding `D` and the
  -- induced algebra's scalar action turns the chain rule into an identity of Laurent series.
  have h := D.apply_eq_derivativeOfSeparating_smul htr z
  simp only [D, Derivation.compAlgebraMap_apply, Derivation.restrictScalars_apply,
    laurentSeriesDerivation_apply, Algebra.smul_def] at h
  change LaurentSeries.derivative A (e z) =
    e (derivativeOfSeparating htr z) * LaurentSeries.derivative A (e t) at h
  rw [h, he]
  simp

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (P : Place k F) {s t : F} (hP : P.degree = 1) (ht : P.ord t = 1)

section Expansion

variable (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]

/-- **The Laurent expansion of a derivative.** At a rational place `P` at which the separating
element `t` has order one, the Laurent expansion in `t` of `dz/dt` is the formal derivative of the
Laurent expansion of `z`. -/
theorem laurentSeriesExpansion_derivativeOfSeparating (z : F) :
    P.laurentSeriesExpansion hP ht (derivativeOfSeparating htr z) =
      LaurentSeries.derivative k (P.laurentSeriesExpansion hP ht z) :=
  algHom_derivativeOfSeparating htr (P.laurentSeriesExpansion_uniformizer hP ht) z

/-- **Stichtenoth's transformation formula** `res_{P,s}(z) = res_{P,t}(z · ds/dt)` for two
uniformizers `s` and `t` at a rational place, with `t` separating (Proposition 4.2.9). -/
theorem residue_eq_residue_mul_derivativeOfSeparating (hs : P.ord s = 1) (z : F) :
    P.residue hP hs z = P.residue hP ht (z * derivativeOfSeparating htr s) :=
  P.residue_eq_residue_mul hP ht hs (P.laurentSeriesExpansion_derivativeOfSeparating hP ht htr s) z

end Expansion

end Place

end TauCeti
