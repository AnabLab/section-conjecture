import SectionConjecture.LogBound.Taps.Fixed

/-!
# Coding a presentation by its solutions on numbered ports

Sections 15–16 and [S, cloud-templates]. The tap registers are
small, but their lattice presentations allow arbitrary finite
types for the equations and ports. Record the port partitions
and the solution relation. The labels of the equations are irrelevant.
-/

namespace SectionConjecture.LogBound.SmallSpaces

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan

variable {X : Type}

/-- All descriptions of a positive primitive presentation on
a numbered set of ports. This type of data lives in universe zero. -/
def records (p : PP X) (n : ℕ) (r : ℝ → Fin n → Fin n → Prop)
    (sol : (Fin n → ℂ) → (X → ℂ) → Prop) : Prop :=
  ∃ e : p.portLayout.port ≃ Fin n,
    (∀ u i j, p.portLayout.net.rel u (e.symm i) (e.symm j) ↔ r u i j) ∧
    ∀ v x, p.Sol (v ∘ e) x ↔ sol v x

/-- Equal records give a cost-zero transport, even with
different numbers and names of equations. -/
theorem arrow [HasFullValueGroup] [Fintype X] [DecidableEq X]
    {p q : PP X} (h : records p = records q) (t : ℝ) :
    ∃ E, ValuedColumnCost t p.portLayout q.portLayout E 0 ∧ p.Action q 1 E := by
  let e := Fintype.equivFin p.portLayout.port
  have he : records p _ (fun u i j => p.portLayout.net.rel u (e.symm i) (e.symm j))
      (fun v x => p.Sol (v ∘ e) x) :=
    ⟨e, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [h] at he
  obtain ⟨f,hr,hs⟩ := he
  have hl : q.portLayout.net.Local p.portLayout.net (e.symm ∘ f) := by
    intro u i j hij
    exact (hr u (f i) (f j)).mp (by simpa using hij)
  refine ⟨_, ValuedColumnCost.probe t hl, ?_⟩
  intro v x hx
  rw [one_mulVec, probe_mulVec]
  exact (hs (v ∘ e.symm) x).mpr (by simpa [Function.comp_def] using hx)

end
end SectionConjecture.LogBound.SmallSpaces
