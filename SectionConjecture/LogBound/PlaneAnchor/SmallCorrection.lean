import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Basic

/-!
# A continuous correction which vanishes on the locus of solutions

This is for moving points of the projective Fermat pencil to a nearby
fibre. When a point is already on the fibre the correction must fix it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology

/-- Near a regular zero, solve in one variable. The solution is
continuous throughout some neighbourhood and is zero wherever zero
was already a solution. -/
theorem small_correction {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : E × ℂ → ℂ) (x : E) (h : F (x, 0) = 0)
    (hf : ContDiffAt ℂ 1 F (x, 0))
    (hd : deriv (fun z => F (x, z)) 0 ≠ 0) :
    ∃ c : E → ℂ, ∀ᶠ y in 𝓝 x, ContinuousAt c y ∧ F (y, c y) = 0 ∧
      (F (y, 0) = 0 → c y = 0) := by
  -- strict differentiability at the regular zero
  have dfu : HasStrictFDerivAt F (fderiv ℂ F (x, 0)) (x, 0) := hf.hasStrictFDerivAt (by simp)
  -- the derivative along the second factor is the indicated derivative
  have hpartial :
      (fderiv ℂ F (x, 0) ∘L ContinuousLinearMap.inr ℂ E ℂ) 1 = deriv (fun z => F (x, z)) 0 := by
    have hline : HasDerivAt (fun z : ℂ => ((x, z) : E × ℂ)) ((0, 1) : E × ℂ) 0 :=
      (hasDerivAt_const (0 : ℂ) x).prodMk (hasDerivAt_id' 0)
    have hcomp : HasDerivAt (fun z => F (x, z)) (fderiv ℂ F (x, 0) ((0, 1) : E × ℂ)) 0 :=
      dfu.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
    rw [hcomp.deriv]
    rfl
  -- so it is invertible
  have inv : (fderiv ℂ F (x, 0) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    have heq : fderiv ℂ F (x, 0) ∘L ContinuousLinearMap.inr ℂ E ℂ =
        (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd) : ℂ →L[ℂ] ℂ) := by
      ext1
      rw [hpartial]
      simp [ContinuousLinearEquiv.unitsEquivAut_apply]
    rw [heq]
    exact ContinuousLinearMap.isInvertible_equiv
  -- the local homeomorphism `(y, z) ↦ (F (y, z), y)` of the implicit function theorem
  let φ := dfu.implicitFunctionDataOfProdDomain inv
  let e := φ.toOpenPartialHomeomorph
  have hsrc : ((x, 0) : E × ℂ) ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have htgt : ((0 : ℂ), x) ∈ e.target := by
    have hmem := φ.map_pt_mem_toOpenPartialHomeomorph_target
    rw [show φ.leftFun φ.pt = 0 from h] at hmem
    exact hmem
  have hE1 : ∀ᶠ y in 𝓝 x, ((0 : ℂ), y) ∈ e.target :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htgt)
  have hE2 : ∀ᶠ y in 𝓝 x, ((y, (0 : ℂ)) : E × ℂ) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hsrc)
  refine ⟨fun y => (e.symm (0, y)).2, ?_⟩
  filter_upwards [hE1, hE2] with y hy1 hy2
  refine ⟨?_, ?_, fun hy0 => ?_⟩
  · exact ((e.continuousAt_symm hy1).comp
      (continuous_const.prodMk continuous_id).continuousAt).snd
  · -- the inverse at `(0, y)` lies over `y` and solves the equation
    have hw := e.right_inv hy1
    have h1 : F (e.symm (0, y)) = 0 := congrArg Prod.fst hw
    have h2 : (e.symm (0, y)).1 = y := congrArg Prod.snd hw
    have hpt : ((y, (e.symm (0, y)).2) : E × ℂ) = e.symm (0, y) := Prod.ext h2.symm rfl
    rw [hpt]
    exact h1
  · -- an existing solution at `(y, 0)` is the inverse at `(0, y)`
    have he : e (y, 0) = (0, y) := Prod.ext hy0 rfl
    change (e.symm (0, y)).2 = 0
    rw [← he, e.left_inv hy2]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
