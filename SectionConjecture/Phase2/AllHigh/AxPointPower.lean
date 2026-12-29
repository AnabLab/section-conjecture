import SectionConjecture.Phase2.AllHigh.AxDisk
import SectionConjecture.LogBound.Extension.Models
import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic

/-! # Holomorphic maps into finite powers of abelian varieties -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter SAV
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace SectionConjecture.Phase2.AllHigh

open AV
open LogBound.Vertical (points)

/-- A represented homomorphism sends a holomorphic map of complex points to a holomorphic map. -/
theorem holAt_represented_point {A B : AbVar ℂ} {X : Type*} [TopologicalSpace X] [Plots X]
    {f : A.Point ℂ →+ B.Point ℂ} (hf : Represented f) {q : X → A.Point ℂ} {x : X}
    (hq : HolAt (fun t ↦ points A ℂ (q t)) x) :
    HolAt (fun t ↦ points B ℂ (f (q t))) x := by
  apply AGp.regAt_pt_iff.mpr
  have hq' := AGp.regAt_pt_iff.mp hq
  have h := RegAt.comp (f := fun t : X ↦ (points A ℂ (q t)).val) (x := x)
    (hf.choose.left.regAt_pt (points A ℂ (q x)).val) hq'
  refine h.congr (.of_forall fun t ↦ ?_)
  exact Scheme.pt.ext ((congrArg Over.Hom.left (hf.choose_spec (q t))).symm)

/-- A tuple of translated holomorphic maps gives a holomorphic map to the ambient power,
as used in §3, `lem:ax-product`. -/
theorem holAt_piFinPointEquiv_symm {A : AbVar ℂ} {s : ℕ} {X : Type*}
    [TopologicalSpace X] [Plots X] (q : Fin s → X → A.Point ℂ) (w : Fin s → A.Point ℂ) {x : X}
    (h : ∀ i, HolAt (fun t ↦ points A ℂ (q i t)) x) :
    HolAt (fun t ↦ points (ambientPower A s) ℂ
      ((piFinPointEquiv ℂ s (fun _ ↦ A)).symm (fun i ↦ q i t - w i))) x := by
  let P := ambientPower A s
  let g (i : Fin s) (t : X) := points P ℂ (powerInclusion A ℂ i (q i t - w i))
  have hg (i : Fin s) : HolAt (g i) x := by
    apply holAt_represented_point (represented_powerInclusion A i)
    simpa only [map_sub] using (h i).sub
      (regAt_const : HolAt (fun _ : X ↦ points A ℂ (w i)) x)
  have hs : HolAt (fun t ↦ ∑ i, g i t) x := RegAt.sum fun i _ ↦ hg i
  refine hs.congr (.of_forall fun t ↦ ?_)
  simp only [g, ← map_sum]
  apply congrArg (points P ℂ)
  let a := (piFinPointEquiv ℂ s (fun _ ↦ A)).symm (fun i ↦ q i t - w i)
  have hp (i : Fin s) : powerProjection A ℂ i a = q i t - w i := by
    change (piFinPointEquiv ℂ s (fun _ ↦ A) a) i = _
    rw [AddEquiv.apply_symm_apply]
  simpa only [hp] using sum_powerInclusion_projection A a

end SectionConjecture.Phase2.AllHigh
