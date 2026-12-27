/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.AxisRatios

/-! # The two finite charts of one pencil

The chart at infinity uses the last two rows in the opposite order.
On their common principal open the coordinates satisfy xu = 1 and y = xz.
These are identities of sections, including at ramified fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))

include hX in
/-- Changing charts requires no new incidence condition. -/
theorem reverse_axis : (J.L ^ n).Generates (J.axisPair d c) := by
  refine ⟨fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact J.planeSection_regular c
    · exact J.planeSection_regular d
  · obtain ⟨i, hi⟩ := hX.exists_isUnit x
    fin_cases i
    · exact ⟨1, hi⟩
    · exact ⟨0, hi⟩

include hX in
theorem plane_of_axis : (J.L ^ n).Generates (J.planeTriple c d) := by
  refine ⟨J.planeTriple_regular c d, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hX.exists_isUnit x
  fin_cases i
  · exact ⟨2, hi⟩
  · exact ⟨1, hi⟩

/-- Invert x on the first chart to obtain the intersection. -/
theorem axis_basicOpen :
    C.X.basicOpen (axisAlgebraMap hX Polynomial.X) = J.axisOpen c ⊓ J.axisOpen d := by
  ext z
  have key (hz : z ∈ J.axisOpen c) :
      z ∈ C.X.basicOpen (axisAlgebraMap hX Polynomial.X) ↔ z ∈ J.axisOpen d := by
    rw [C.X.mem_basicOpen _ z hz]
    change IsUnit (C.X.germOs _ z hz (axisAlgebraMap hX Polynomial.X)) ↔ _
    rw [germ_axisAlgebraMap_X, (J.planeSection_regular d).mem_unitOpen]
    have hu := (J.planeSection_regular c).mem_unitOpen.mp hz
    have hv : IsUnit (C.X.rinv (J.planeSection c) z) :=
      isUnit_of_mul_isUnit_right ((Scheme.mul_rinv hu).symm ▸ isUnit_one)
    exact ⟨isUnit_of_mul_isUnit_left, fun hd => hd.mul hv⟩
  constructor
  · intro hz
    have e := C.X.basicOpen_le _ hz
    exact ⟨e, (key e).mp hz⟩
  · exact fun hz => (key hz.1).mpr hz.2

/-- Restriction from the finite chart to any smaller open. -/
def axisRes {W : C.X.Opens} (e : W ≤ J.axisOpen c) : J.axisRing c →+* Γ(C.X, W) :=
  (C.X.presheaf.map (homOfLE e).op).hom

private theorem germ_axisRes {W : C.X.Opens} (e : W ≤ J.axisOpen c) (z : C.X)
    (hz : z ∈ W) (s : J.axisRing c) :
    C.X.germOs W z hz (axisRes e s) = C.X.germOs (J.axisOpen c) z (e hz) s :=
  C.X.germOs_res (homOfLE e) z hz s

variable (hU : (J.L ^ n).Generates (J.axisPair d c))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))
  (hQ : (J.L ^ n).Generates (J.planeTriple d c))
  {W : C.X.Opens} (e : W ≤ J.axisOpen c) (e' : W ≤ J.axisOpen d)

theorem axis_xu :
    axisRes e (axisAlgebraMap hX Polynomial.X) *
      axisRes e' (axisAlgebraMap hU Polynomial.X) = 1 := by
  apply C.X.germOs_ext
  intro z hz
  rw [map_mul, map_one]
  rw [germ_axisRes e z hz, germ_axisRes e' z hz, germ_axisAlgebraMap_X hX,
    germ_axisAlgebraMap_X hU]
  have hc := (J.planeSection_regular c).mem_unitOpen.mp (e hz)
  have hd := (J.planeSection_regular d).mem_unitOpen.mp (e' hz)
  calc
    _ = J.planeSection c z * C.X.rinv (J.planeSection c) z *
        (J.planeSection d z * C.X.rinv (J.planeSection d) z) := by ac_rfl
    _ = _ := by rw [Scheme.mul_rinv hc, Scheme.mul_rinv hd, one_mul]

theorem axis_yxz :
    axisRes e (axisOrdinate hP) =
      axisRes e (axisAlgebraMap hX Polynomial.X) * axisRes e' (axisOrdinate hQ) := by
  apply C.X.germOs_ext
  intro z hz
  rw [map_mul]
  rw [germ_axisRes e z hz (axisOrdinate hP), germ_axisRes e z hz (axisAlgebraMap hX _),
    germ_axisRes e' z hz, germ_axisOrdinate hP, germ_axisAlgebraMap_X hX, germ_axisOrdinate hQ]
  have hd := (J.planeSection_regular d).mem_unitOpen.mp (e' hz)
  symm
  calc
    _ = J.coord z * C.X.rinv (J.planeSection c) z *
        (J.planeSection d z * C.X.rinv (J.planeSection d) z) := by ac_rfl
    _ = _ := by rw [Scheme.mul_rinv hd, mul_one]

/-- Both polynomial rings induce the same map on constants. -/
theorem axis_constants (t : K) :
    axisRes e (axisAlgebraMap hX (Polynomial.C t)) =
      axisRes e' (axisAlgebraMap hU (Polynomial.C t)) := by
  rw [axisAlgebraMap_C, axisAlgebraMap_C]
  exact (ConcreteCategory.congr_hom (C.π.appLE_map (U := ⊤) le_top (homOfLE e).op)
    (Sp.global t)).trans
      (ConcreteCategory.congr_hom (C.π.appLE_map (U := ⊤) le_top (homOfLE e').op)
        (Sp.global t)).symm

/-- Each chart gives the actual localization on the same intersection. -/
theorem axis_localization (aff : IsAffineOpen (J.axisOpen c))
    (le : W ≤ J.axisOpen c) (hW : W = J.axisOpen c ⊓ J.axisOpen d) :
    letI := (axisRes le).toAlgebra
    IsLocalization.Away (axisAlgebraMap hX Polynomial.X) Γ(C.X, W) := by
  rw [← axis_basicOpen hX] at hW
  subst W
  exact aff.isLocalization_basicOpen (axisAlgebraMap hX Polynomial.X)

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
