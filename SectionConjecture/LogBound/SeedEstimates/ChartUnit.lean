import SectionConjecture.LogBound.SeedEstimates.PlanCharts
import SectionConjecture.LogBound.SeedEstimates.OrdinaryUnit
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# The constant chart for the unit

The unit case of the finite construction in `trperiod.tex`, lines 1145–1155
and Addendum (M3), has the identity frame and zero logarithmic derivative.
The same chart works for every window of return points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory Pivot
open scoped PowerSeries LaurentSeries Kronecker

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}

/-- The unit has the constant horizontal identity on every window. -/
theorem Ordinary.unit_chart (D : Subtype P) :
    ∃ l : (Ordinary.unitInput D).Chart, (∀ i, l.deg i = 0) ∧
      ∀ W : Set (EmbeddingReturn D.1),
        l.Bounds (fun p => D.1.eval p.y) (fun _ _ => 1) W := by
  let l : (Ordinary.unitInput D).Chart :=
    { m := 1
      order := finOneEquiv
      deg := fun _ => 0
      T := 1
      flag := by
        intro F _ ψ
        let σ : D.1.A⟦X⟧ →+* F⸨X⸩ :=
          (algebraMap F⟦X⟧ F⸨X⸩).comp (PowerSeries.map ψ)
        change ModuleFlag.jump 0 = framed (GeneralLinearGroup.map σ 1).val _
        rw [map_one, Units.val_one]
        exact jump_framed 0 }
  refine ⟨l, fun _ => rfl, fun W => ⟨?_, 1, 1, one_pos, one_pos, ?_⟩⟩
  · intro p _ i j
    have hij : i = j := Subsingleton.elim (α := Unit) i j
    subst j
    simp [l]
  · change FrameFamilyBounds W (fun _ : Fin 1 => 0)
      (fun _ _ => (1 : Matrix Unit Unit ℂ).submatrix finOneEquiv finOneEquiv) 1 1
    have e : (1 : Matrix Unit Unit ℂ).submatrix finOneEquiv finOneEquiv = 1 :=
      Matrix.submatrix_one_equiv finOneEquiv
    rw [e]
    intro p _ z _
    have hd : entryDeriv (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) z = 0 := by
      ext i j
      simp [entryDeriv]
    simp [hd, Matrix.one_apply, norm_nonneg]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
