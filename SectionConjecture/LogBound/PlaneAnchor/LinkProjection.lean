import SectionConjecture.LogBound.PlaneAnchor.LinkFrame
import SectionConjecture.LogBound.PlaneAnchor.LimitComparison

/-!
# The de Rham projection of a marked limit

Intertwining both positive turn logarithms with the residues identifies
the quotient comparison in every marking. In the original grade order
this same algebraic projection preserves the Hodge filtration.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix LimitFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation

variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall}

/-- The projection over the full face realizes the regular value and
the filtration condition of the boundary link in the same frame. -/
theorem project_link (Y : Panel 2 H n) (F : H.Mark → LinkFrame n)
    (R : Matrix n n H.A) (b : H.A) (d : n → ℤ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hf : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    (hp : ∀ s, (Y.P s).val = (F s).value * put ℂ n 1)
    {t : ℂ} (ht : t ≠ 0)
    (hU : ∀ s, ((F s).D.val - 1).map (algebraMap ℚ ℂ) * (F s).U.val =
      t • ((F s).U.val * R.map (H.eval s)))
    (hV : ∀ s, ((F s).L.val - 1).map (algebraMap ℚ ℂ) * (F s).V.val =
      t • ((F s).V.val * leg (H.eval s b))) :
    (∀ s, (F s).value = (Y.P s).val * (project R b).map (H.eval s)) ∧
    ∀ s p, (IteratedPeriods.standardFiltration (grades d) p).map
      ((Y.P s).val * (project R b).map (H.eval s)).mulVecLin ≤ (Y.fiber s).F p := by
  constructor
  · intro s
    rw [hp s, map_project]
    exact (factor _ _ _ (kills _ _ ht (F s).kill_complex
      (LimitComparison.intertwine _ _ _ _ (F s).V _ _ (hU s) (hV s)))).symm
  · intro s p
    change push ((Y.P s).val * (project R b).map (H.eval s)) (std (grades d)) p ≤ _
    rw [map_project, push_mul, project_std _ _ d hd, hf s]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
