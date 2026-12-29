import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local triviality at a fixed fibre

C2 step 5. A map in product coordinates which preserves the base and fixes the
central fibre has a shear as its derivative. Strict differentiability at the
chosen point therefore suffices for a local homeomorphism.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Filter Topology

variable {B Z : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {z₀ : Z} {f : B × Z → B × Z} {A : B × Z →L[ℝ] B × Z}

/-- The derivative fixes the vertical subspace and induces the identity on
the base. Hence `A - id` has square zero, even in infinite dimension. -/
theorem derivative_equiv (hf : HasFDerivAt f A (0, z₀))
    (h₀ : ∀ᶠ z in 𝓝 z₀, f (0, z) = (0, z))
    (hb : ∀ᶠ x in 𝓝 ((0 : B), z₀), (f x).1 = x.1) :
    ∃ L : (B × Z) ≃L[ℝ] (B × Z), L.toContinuousLinearMap = A := by
  have hfst (x : B × Z) : (A x).1 = x.1 := by
    have h : HasFDerivAt (fun x => (f x).1) (ContinuousLinearMap.fst ℝ B Z) (0, z₀) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : B), z₀))).congr_of_eventuallyEq hb
    exact DFunLike.congr_fun (hf.fst.unique h) x
  have hvert (z : Z) : A (0, z) = (0, z) := by
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : B) z₀
    have h : HasFDerivAt (f ∘ fun z => ((0 : B), z)) (ContinuousLinearMap.inr ℝ B Z) z₀ :=
      hi.congr_of_eventuallyEq h₀
    have ha := hf.comp (f := fun z : Z => ((0 : B), z)) z₀ hi
    exact DFunLike.congr_fun (ha.unique h) z
  have hfix (x : B × Z) : A (x - A x) = x - A x := by
    have he : x - A x = (0, (x - A x).2) :=
      Prod.ext (by change x.1 - (A x).1 = 0; rw [hfst, sub_self]) rfl
    exact (congrArg A he).trans ((hvert _).trans he.symm)
  let I := ContinuousLinearMap.id ℝ (B × Z)
  let R := I + (I - A)
  have hl : Function.LeftInverse R A := by
    intro x
    change A x + (A x - A (A x)) = x
    rw [← map_sub, hfix, add_comm, sub_add_cancel]
  have hr : Function.RightInverse R A := by
    intro x
    change A (x + (x - A x)) = x
    rw [map_add, hfix, add_comm, sub_add_cancel]
  exact ⟨ContinuousLinearEquiv.equivOfInverse A R hl hr, rfl⟩

variable [CompleteSpace B] [CompleteSpace Z]

/-- A chart for the exterior map near the given point of the central
fibre. The forward function is exactly the original map. -/
theorem local_chart (hf : HasStrictFDerivAt f A (0, z₀))
    (h₀ : ∀ᶠ z in 𝓝 z₀, f (0, z) = (0, z))
    (hb : ∀ᶠ x in 𝓝 ((0 : B), z₀), (f x).1 = x.1) :
    ∃ e : OpenPartialHomeomorph (B × Z) (B × Z),
      (0, z₀) ∈ e.source ∧ (e : B × Z → B × Z) = f := by
  obtain ⟨L, hL⟩ := derivative_equiv hf.hasFDerivAt h₀ hb
  have h : HasStrictFDerivAt f L.toContinuousLinearMap (0, z₀) := hL.symm ▸ hf
  exact ⟨h.toOpenPartialHomeomorph f, h.mem_toOpenPartialHomeomorph_source, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
