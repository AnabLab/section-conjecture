import SectionConjecture.LogBound.PlaneAnchor.SectionFace
import SectionConjecture.LogBound.PlaneAnchor.ProjectionInMarking
import SectionConjecture.LogBound.PlaneAnchor.FaceGrowth
import SectionConjecture.LogBound.PlaneAnchor.Rechart

/-!
# Growth of the descended panel in the continued marking

The Legendre comparison on the section is constant. Descend the growth
of the continued plane periods and their inverses by the same residue
projection as in the face link.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame.SectionPanel

open Matrix
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open LimitFrame LimitColumns

local notation "φ" => algebraMap ℚ ℂ

variable {S D : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {F : D.Mark → LinkFrame n} {C : Continuation F}
    {ι : Pass S D} {T : ArithmeticSystem 2 S n} {d : n → ℤ}
    {M : ∀ s, PlaneFiber C (ι.lift s) d}

/-- Regularity of the de Rham residues along the section supplies a
global splitting, independently of the local analytic frames. -/
theorem growth (Z : SectionPanel C ι T M)
    (R : Matrix n n S.A) (b : S.A) (t : ℂ)
    (res : ∀ s, (F (ι.lift s)).Residues (R.map (S.eval s)) (S.eval s b) t)
    (U : S.Mark → GL n ℂ) (modU : Moderate U)
    (val : ∀ s, (U s).val = (F (ι.lift s)).continued) :
    Moderate Z.Y.P := by
  have modV : Moderate (H := S) (fun _ => C.V) := by
    intro X _ _ _ x hx ha g hg
    exact ⟨g.mat_const C.V.val, g.mat_const C.V.inv⟩
  intro X _ _ _ x hx ha g hg
  refine PlaneAnchor.Face.moderate_hom_quotient (S := asAffine S)
    (U := U) (B := fun _ => C.V) modU modV Z.Y.P
    (projection (C.N.map φ) (fun i => (C.j i : ℂ)) (fun i => (C.k i : ℂ)) C.a)
    (project R b) (put S.A n 1) (project_put_one R b) ?_ x hx ha g hg
  intro s
  obtain ⟨P, hp, he⟩ := (res s).period
  rw [val, ← C.value projection_in_marking, map_project, Z.period, ← hp]
  exact he

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame.SectionPanel
