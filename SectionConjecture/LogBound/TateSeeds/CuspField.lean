import SectionConjecture.LogBound.MovingGates.VertexField
import SectionConjecture.LogBound.TateSeeds.Gate

/-!
# A finite field test for all the elementary steps on a Tate path

Trchoice §23.1, lines 22–28. Start with one number field for all
vertices of the route. Only a finite list of generators has to be
put in the common coefficient pool. Neither the truncation lengths
nor the choice of labels enter this list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds VolumeComparison Puiseux MarkedCharts MovingGates

namespace MovingGates

variable {S : Bottom} {X : Type} (M : MarkedChart S) (U : Coords S) (r : Route S X)

/-- The field input to the common pool may be chosen before the
vertex markings and the labels. -/
theorem Route.field_test :
    ∃ t : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑t ⊆ Set.range φ → ∀ (γ : r.Markings M U) i y j, ((γ i).1 y).coeff j ∈ Set.range φ := by
  classical
  obtain ⟨L, hL, h⟩ := exists_field_route (M := M) (U := U) r
  let b := Module.finBasis ℚ L
  refine ⟨Finset.univ.image (fun i => (b i : qbar)), ?_⟩
  intro K _ _ φ cover γ i y j
  have hb (i) : (b i : qbar) ∈ Set.range φ :=
    cover (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose f hf using hb
  let x : L := ⟨_, h γ i y j⟩
  refine ⟨∑ i, b.repr x i • f i, ?_⟩
  change φ.toRatAlgHom (∑ i, b.repr x i • f i) = L.val x
  have e (i) : φ.toRatAlgHom (f i) = L.val (b i) := hf i
  simpa only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, e] using congrArg L.val (b.sum_repr x)

end MovingGates

namespace TateSeeds

variable {S : Bottom} {X : Type} (M : MarkedChart S) (U : Coords S) (r : Route S X)

/-- The same finite test works for every pair of vertices,
both orientations and every action. This is the field component
of the elementary step bounds in the two-variable mesh. -/
theorem step_field (ψ : Unit ↪ Bool) :
    ∃ t : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑t ⊆ Set.range φ → ∀ (γ : r.Markings M U)
        (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted)
        {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : M.G → Equiv.Perm Y)
        (D m : ℕ) (i j : Fin (r.n + 1)),
        OnM φ (step HahnSeries.C ρ D m
          ((Puiseux.rename ψ).comp (substMarking (fibre U) (γ i).1 (hγ i)))
          ((Puiseux.rename ψ).comp (substMarking (fibre U) (γ j).1 (hγ j)))) := by
  obtain ⟨t, h⟩ := Route.field_test M U r
  refine ⟨t, ?_⟩
  intro K _ _ φ cover γ hγ Y _ _ ρ D m i j
  let a (l) := substMarking (fibre U) (γ l).1 (hγ l)
  have ha (l) (y : M.F.A) : a l y ∈ (up (J := Unit) φ).range := by
    refine RingHom.mem_range.mpr ((mem_range_up_iff φ _).mpr fun b => ?_)
    exact RingHom.mem_range.mp ((fibre U).coeff_run_mem φ.range
      (fun c => RingHom.mem_range.mpr (h φ cover γ l y c))
      (fun _ _ _ => RingHom.mem_range.mpr ⟨0, by simp [fibre]⟩) b)
  have hc : (Puiseux.rename (K := qbar) ψ).comp HahnSeries.C = HahnSeries.C :=
    RingHom.ext fun _ => Puiseux.rename_C ..
  have hf : OnM φ (step HahnSeries.C ρ D m (a i) (a j)) := by
    rw [onM_iff]
    have ht := inside_step (T := (up (J := Unit) φ).range) (M := M) (p := a i) (q := a j)
      HahnSeries.C ρ D m (ha i) (ha j)
    exact fun x y => RingHom.mem_range.mp (ht x y)
  have hf' := FullRows.onM_rename ψ hf
  rw [step_map, hc] at hf'
  exact hf'

end TateSeeds
end
end SectionConjecture.LogBound
