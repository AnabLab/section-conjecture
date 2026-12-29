import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian
import Mathlib.Analysis.Complex.Basic

/-!
# Fibre derivatives and formal polynomial partials

The two vertical entries of a total complex derivative agree with the formal partials of a
polynomial defining the same fibre germ. This is C2.6 of the plan on issue #2721, as specified
in issue #3456.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open Filter Topology MvPolynomial

/-- The two vertical entries of the total analytic derivative are the
evaluations of the two formal partials on this fibre. The agreement of
the affine equation with the polynomial is needed only on a fibre germ. -/
theorem plane_partials {R : Type} [CommRing R] (σ : R →+* ℂ)
    (P : MvPolynomial (Fin 2) R)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B × ℂ × ℂ → ℂ} {s : B} {z : ℂ × ℂ}
    (hd : DifferentiableAt ℂ F (s, z))
    (he : ∀ᶠ u in 𝓝 z, F (s, u) = eval₂ σ ![u.1, u.2] P) :
    fderiv ℂ F (s, z) (0, 1, 0) = eval₂ σ ![z.1, z.2] (pderiv 0 P) ∧
    fderiv ℂ F (s, z) (0, 0, 1) = eval₂ σ ![z.1, z.2] (pderiv 1 P) := by
  let : Algebra R ℂ := σ.toAlgebra
  have hp (i : Fin 2) :=
    OAI.NumberTheory.Transcendence.PolyImplicit.hasDerivAt_aeval_update P ![z.1, z.2] i
  have hu₀ (t : ℂ) : Function.update ![z.1, z.2] 0 t = ![t, z.2] := by
    ext i
    fin_cases i <;> simp
  have hu₁ (t : ℂ) : Function.update ![z.1, z.2] 1 t = ![z.1, t] := by
    ext i
    fin_cases i <;> simp
  have hp₀ : HasDerivAt (fun t : ℂ ↦ eval₂ σ ![t, z.2] P)
      (eval₂ σ ![z.1, z.2] (pderiv 0 P)) z.1 := by
    simpa only [hu₀, aeval_def, RingHom.algebraMap_toAlgebra, Matrix.cons_val_zero]
      using hp 0
  have hp₁ : HasDerivAt (fun t : ℂ ↦ eval₂ σ ![z.1, t] P)
      (eval₂ σ ![z.1, z.2] (pderiv 1 P)) z.2 := by
    simpa only [hu₁, aeval_def, RingHom.algebraMap_toAlgebra, Matrix.cons_val_one,
      Matrix.cons_val_zero] using hp 1
  have hl₀ : HasDerivAt (fun t : ℂ ↦ (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hl₁ : HasDerivAt (fun t : ℂ ↦ (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hf₀ : HasDerivAt (fun t : ℂ ↦ F (s, t, z.2))
      (fderiv ℂ F (s, z) (0, 1, 0)) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_const z.1 s).prodMk hl₀)
  have hf₁ : HasDerivAt (fun t : ℂ ↦ F (s, z.1, t))
      (fderiv ℂ F (s, z) (0, 0, 1)) z.2 :=
    hd.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 s).prodMk hl₁)
  exact ⟨hf₀.unique (hp₀.congr_of_eventuallyEq (hl₀.continuousAt.tendsto.eventually he)),
    hf₁.unique (hp₁.congr_of_eventuallyEq (hl₁.continuousAt.tendsto.eventually he))⟩

end SectionConjecture.LogBound.PlaneTest
