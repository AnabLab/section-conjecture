import SectionConjecture.LogBound.PlaneAnchor.CutAxes
import SectionConjecture.LogBound.PlaneAnchor.PencilTotal

/-!
# Reindex the actual singular locus by the cut labels

For trperiod, Lemma `lem:gen`, C2.12–16. Adjoining the tree label for P
recovers every node, so removing their representatives leaves a smooth
exterior. Use the same order for the two marked parameter charts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {B : Type} (e : B → J.A →+* ℂ) (p : B)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- The hypothesis of `local_exterior` on the restriction of the original spread. -/
theorem ordered_nodal :
    NodalForm (e p ∘ r.p.ψ ∘ W.a) (fun i => triple false (cutCentre r e i p)) := by
  let h := r.nodal (e p)
  have eq (i : Option G) :
      triple false (cutCentre r e i p) = (e p).comp r.p.ψ ∘ W.ν (treeIndex G i) := by
    funext j
    fin_cases j
    · rfl
    · exact (h.affine _).symm
    · rfl
  refine ⟨h.monic, h.infinity, fun _ => rfl, fun i => ?_, ?_⟩
  · rw [eq]
    exact h.node _
  · intro x y hz hy hx
    obtain ⟨j, hj⟩ := h.off x y hz hy hx
    obtain ⟨i, rfl⟩ := (treeIndex G).surjective j
    exact ⟨i, (eq i).trans hj⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
