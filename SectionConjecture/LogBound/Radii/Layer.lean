import SectionConjecture.LogBound.Radii.UnitSquare
import SectionConjecture.LogBound.Radii.Extension
import SectionConjecture.LogBound.Radii.Factor
import SectionConjecture.LogBound.Radii.Product
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# One shrinkage for an entire elementary abelian layer

Lemma C.1 (`lem:onedisk`), after gluing the marked torsor at zero
and rescaling a closed disk to radius one. The loss is independent of
the number of binary characters in this layer. The descent to a closed
disk and the induction along the tower are separate steps.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

open PowerSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
  {s : ℝ} [Fact (0 < s)] {B : Type} [CommRing B] [Algebra (Tate K 1) B]

/-- Evaluation at the marked centre of a disk. -/
def centre (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) : Tate K s →+* K :=
  constantCoeff.comp Tate.forget.toRingHom

omit [CompleteSpace K] in
private theorem two_unit : IsUnit (2 : Tate K 1) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
    (algebraMap K (Tate K 1))

omit [CompleteSpace K] [CharZero K] [Fact (0 < s)] in
private theorem centre_apply (x : Tate K s) :
    centre K s x = constantCoeff (Tate.forget x) := rfl

omit [CompleteSpace K] [CharZero K] in
private theorem centre_restrict (hs : s ≤ 1) :
    (centre K s).comp (Tate.restrict (K := K) hs).toRingHom = centre K 1 := by
  ext f
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, centre_apply,
    Tate.forget_restrict, centre_apply]

/-- The square-root estimate on the disk gives all marked sections
of one coordinate cover, with the radius of Lemma C.1. -/
theorem Double.extends (h : Double (Tate K 1) B)
    (hs : s ≤ 1) (hfour : s ≤ ‖(4 : K)‖) :
    Extends B (Tate.restrict hs).toRingHom (centre K s) := by
  obtain ⟨hf, hfree, he, hdim⟩ := h
  obtain ⟨f, hu, y, hy⟩ := double_cover (A := Tate K 1) (B := B) two_unit hdim
  apply hy.extends
  intro z hz
  rw [← RingHom.comp_apply, centre_restrict, centre_apply] at hz
  simpa only [centre_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    unitSquare hs hfour f hu z hz

/-- Lemma C.1 (`lem:onedisk`), the closed disk step. At a place
with `‖4‖ = 1` one can take `s = 1` for every layer. A prescribed
point at zero selects exactly one section on the smaller disk. -/
theorem binary_layer [Nontrivial B] [Module.Finite (Tate K 1) B] [Algebra.Etale (Tate K 1) B]
    {n : ℕ} (σ : Binary n →* (B ≃ₐ[Tate K 1] B)) (hσ : Torsor σ)
    (hs : s ≤ 1) (hfour : s ≤ ‖(4 : K)‖) :
    ∀ x : B →+* K, Over (centre K 1) x →
      ∃! g : B →+* Tate K s, Over (Tate.restrict hs).toRingHom g ∧ (centre K s).comp g = x := by
  have hq := factor_double (A := Tate K 1) (B := B) two_unit σ hσ
  have hp := factor_product (A := Tate K 1) (B := B) two_unit σ hσ hq
  intro x hx
  rw [← centre_restrict hs] at hx
  exact hp.extends (fun i => (hq i).extends hs hfour) x hx

end
end SectionConjecture.LogBound.Radii
