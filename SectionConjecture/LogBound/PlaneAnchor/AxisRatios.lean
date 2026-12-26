/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.AxisChart
import SectionConjecture.LogBound.PlaneAnchor.PlaneMorphism
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial

/-! # The two affine coordinates on the source of the pencil

Both projective maps use the denominator s₁. On the same open of the
source, the plane ratios in the stored order pull back to y, 1, x.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {C : SchFT K}

private theorem germ_pull_ratio {ι : Type} {s : ι → C.X.Raw} {f : C.X ⟶ PSpace ι}
    (hf : PSpace.HasCoords f s) (i j : ι) {U : C.X.Opens}
    (hU : U ≤ prod.lift C.π f ⁻¹ᵁ PSpace.relChart (Sp K) i) (z : C.X) (hz : z ∈ U) :
    C.X.germOs U z hz ((prod.lift C.π f).appLE _ _ hU (PSpace.relRatio (Sp K) i j)) =
      s j z * C.X.rinv (s i) z := by
  have e : U ≤ f ⁻¹ᵁ PSpace.chart i := by
    change U ≤ (prod.lift C.π f ≫ prod.snd) ⁻¹ᵁ PSpace.chart i at hU
    rwa [prod.lift_snd] at hU
  have hu := (hf.mem_chart i z).mp (e hz)
  erw [PSpace.appLE_relRatio, Scheme.Hom.appLE_congr_hom (prod.lift_snd ..)]
  refine hu.isRegular.left ((hf.mul_appLE_ratio i j e z hz).trans ?_)
  change s j z = s i z * (s j z * C.X.rinv (s i) z)
  rw [mul_left_comm, Scheme.mul_rinv hu, mul_one]

private theorem pull_chartPoly_C {ι : Type} (f : C.X ⟶ PSpace ι) (i : ι) {U : C.X.Opens}
    (hU : U ≤ prod.lift C.π f ⁻¹ᵁ PSpace.relChart (Sp K) i) (a : K) :
    (prod.lift C.π f).appLE _ _ hU (PSpace.chartPoly i (MvPolynomial.C a)) =
      C.π.appLE ⊤ U le_top (Sp.global a) := by
  rw [PSpace.chartPoly_C]
  exact (ConcreteCategory.congr_hom
    ((prod.lift C.π f).appLE_comp_appLE prod.fst ⊤ _ U le_top hU) (Sp.global a)).trans
      (Scheme.Hom.appLE_congr_hom_apply (prod.lift_fst ..) _ _)

theorem axisChartEquiv_C (a : K) :
    axisChartEquiv K (Polynomial.C a) =
      PSpace.chartPoly (1 : Fin 2) (MvPolynomial.C a) := by
  let i : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
  change PSpace.relChartSpecEquiv (CommRingCat.of K) (1 : Fin 2)
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) (Polynomial.C a)) = _
  rw [Polynomial.eval₂_C, PSpace.chartPoly_C]
  exact PSpace.relChartSpecEquiv_C (CommRingCat.of K) (1 : Fin 2) a

variable {P Q : C.ratPt} {n : ℕ} {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))

theorem preimage_planeAxisChart :
    (planeMap hP).hom ⁻¹ᵁ PSpace.relChart (Sp K) (1 : Fin 3) = J.axisOpen c :=
  hP.preimage_relChart C.π 1

/-- Pull back functions from the standard plane chart to the axis algebra. -/
def planeAxisPull :
    Γ(Sp K ⨯ PSpace (Fin 3), PSpace.relChart (Sp K) (1 : Fin 3)) →+* J.axisRing c :=
  ((planeMap hP).hom.appLE _ _ (preimage_planeAxisChart hP).ge).hom

/-- The ordinate s₀/s₁ as a regular function on the moving chart over K. -/
def axisOrdinate : J.axisRing c :=
  planeAxisPull hP (PSpace.relRatio (Sp K) (1 : Fin 3) 0)

theorem planeAxisPull_y :
    planeAxisPull hP (PSpace.relRatio (Sp K) (1 : Fin 3) 0) = axisOrdinate hP := rfl

theorem germ_axisOrdinate (z : C.X) (hz : z ∈ J.axisOpen c) :
    C.X.germOs _ z hz (axisOrdinate hP) =
      J.coord z * C.X.rinv (J.planeSection c) z :=
  germ_pull_ratio (C := C) hP.hasCoords 1 0 (preimage_planeAxisChart hP).ge z hz

theorem germ_axisAlgebraMap_X (z : C.X) (hz : z ∈ J.axisOpen c) :
    C.X.germOs _ z hz (axisAlgebraMap hX Polynomial.X) =
      J.planeSection d z * C.X.rinv (J.planeSection c) z := by
  rw [axisAlgebraMap_X]
  exact germ_pull_ratio (C := C) hX.hasCoords 1 0 (preimage_axisChart hX).ge z hz

/-- The third stored plane coordinate is the abscissa. -/
theorem planeAxisPull_x :
    planeAxisPull hP (PSpace.relRatio (Sp K) (1 : Fin 3) 2) =
      axisAlgebraMap hX Polynomial.X := by
  apply C.X.germOs_ext
  intro z hz
  rw [germ_axisAlgebraMap_X]
  exact germ_pull_ratio (C := C) hP.hasCoords 1 2 (preimage_planeAxisChart hP).ge z hz

theorem axisAlgebraMap_C (a : K) :
    axisAlgebraMap hX (Polynomial.C a) =
      C.π.appLE ⊤ (J.axisOpen c) le_top (Sp.global a) := by
  refine (congrArg ((axisMap hX).hom.appLE _ _ (preimage_axisChart hX).ge)
    (axisChartEquiv_C a)).trans ?_
  exact pull_chartPoly_C (C := C) hX.hom 1 (preimage_axisChart hX).ge a

/-- Both chart maps pull constants back along the structural morphism. -/
theorem planeAxisPull_C (a : K) :
    planeAxisPull hP (PSpace.chartPoly (1 : Fin 3) (MvPolynomial.C a)) =
      axisAlgebraMap hX (Polynomial.C a) := by
  rw [axisAlgebraMap_C]
  exact pull_chartPoly_C (C := C) hP.hom 1 (preimage_planeAxisChart hP).ge a

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
