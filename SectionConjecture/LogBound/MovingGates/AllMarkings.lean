import SectionConjecture.LogBound.MovingGates.SeedMarkings

/-!
# The full list of algebraic markings of a route

For any fitted route, the reference marking can be translated at
each occurrence of a vertex. The resulting list is exhaustive and
has no repetitions by the torsor law on the level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison
open MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} {Y : Type} {r : Route S Y}

theorem IsVertex.push {c : S.A} {u : Polynomial qbar} {χ : M.F.A →+* Puiseux U.Var qbar}
    (h : IsVertex M U c u χ) (g : M.G) : IsVertex M U c u (M.F.push g χ) := by
  constructor
  · intro x
    rw [Torsor.push_apply, (M.F.act g⁻¹).commutes, h.base]
  · rw [Torsor.push_apply, (M.F.act g⁻¹).commutes, h.line]

/-- Translate one algebraic marking at each occurrence of a vertex. -/
def Route.Markings.translate (γ : r.Markings M U) (g : Fin (r.n+1) → M.G) :
    r.Markings M U := fun i => ⟨_, (γ i).2.push (g i)⟩

theorem Route.Markings.unique_translate (γ δ : r.Markings M U) :
    ∃! g, γ.translate g = δ := by
  have := CompositeHeights.coreDomain U.Var qbar
  have := CompositeHeights.countable_cage S.C
  have hu (i : Fin (r.n + 1)) : ∃! g, M.F.push g (γ i).val = (δ i).val := by
    apply M.F.unique_push
    apply S.C.hom_ext
    · intro x
      exact ((γ i).2.base x).trans ((δ i).2.base x).symm
    · exact (γ i).2.line.trans (δ i).2.line.symm
  choose g hg using fun i => (hu i).exists
  refine ⟨g, funext fun i => Subtype.ext (hg i), fun h he => funext fun i => ?_⟩
  exact (hu i).unique (congrArg Subtype.val (congrFun he i)) (hg i)

/-- The list ranges over precisely all route markings, before
restricting their variables or applying any permutation of the labels. -/
def Route.Fit.allMarkings (hr : r.Fit M) (U : Coords S) :
    (Fin (r.n+1) → M.G) ≃ r.Markings M U :=
  Equiv.ofBijective (hr.markings U).translate
    ⟨fun _ _ e => (Route.Markings.unique_translate _ _).unique e rfl,
      fun δ => ((hr.markings U).unique_translate δ).exists⟩

theorem Route.Fit.allMarkings_apply (hr : r.Fit M) (U : Coords S)
    (g : Fin (r.n + 1) → M.G) (i : Fin (r.n + 1)) :
    (hr.allMarkings U g i).1 = M.F.push (g i) (hr.markings U i).1 := rfl

end SectionConjecture.LogBound.MovingGates
