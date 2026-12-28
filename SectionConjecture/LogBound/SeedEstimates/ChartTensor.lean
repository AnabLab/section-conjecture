import SectionConjecture.LogBound.SeedEstimates.PlanCharts
import SectionConjecture.LogBound.SeedEstimates.OrdinaryTensor
import SectionConjecture.LogBound.SeedEstimates.SeriesPair
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# Tensor charts for the ordinary diagram

Trperiod 1145–1155 and Addendum (M3). The formal tensor keeps the order
of the two factors. The two analytic frames are restricted to a common disc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory Pivot NodeFrame
open scoped PowerSeries LaurentSeries Kronecker

variable {R P : Type} [CommRing R] [Tangent.Current] {s t : Input R P}

/-- Construct the formal tensor once, with addition of the two degrees.
On each later window use the Kronecker product in the same coordinates. -/
theorem Input.Chart.tensor_exists (a : s.Chart) (b : t.Chart) :
    ∃ l : (s.tensor t).Chart,
      (∀ i : s.n, ∀ j : t.n, l.deg (i, j) = a.deg i + b.deg j) ∧
      ∀ (φ : P → R →+* ℂ) (W : Set P) (U : P → ℂ → Matrix s.n s.n ℂ)
        (V : P → ℂ → Matrix t.n t.n ℂ),
        a.Bounds φ U W → b.Bounds φ V W →
          l.Bounds φ (fun p z => U p z ⊗ₖ V p z) W := by
  let e : Fin (a.m * b.m) ≃ Fin a.m × Fin b.m := finProdFinEquiv.symm
  let order : Fin (a.m * b.m) ≃ s.n.α × t.n.α := e.trans (Equiv.prodCongr a.order b.order)
  let deg : s.n.α × t.n.α → ℤ := fun i => a.deg i.1 + b.deg i.2
  let T := glTens (a.T, b.T)
  have flag {K : Type} [Field K] (ψ : R →+* K) :
      (s.tensor t).flag K ψ = framed (spec ψ T.val) deg := by
    let τ : R⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
    change (s.flag K ψ).tensor (t.flag K ψ) = _
    rw [a.flag ψ, b.flag ψ]
    change (framed (GeneralLinearGroup.map τ a.T).val a.deg).tensor
      (framed (GeneralLinearGroup.map τ b.T).val b.deg) =
      framed (GeneralLinearGroup.map τ (glTens (a.T, b.T))).val deg
    rw [map_glTens, tensor_framed]
  let l : (s.tensor t).Chart := ⟨a.m * b.m, order, deg, T, flag⟩
  refine ⟨l, fun _ _ => rfl, ?_⟩
  intro φ W U V ha hb
  obtain ⟨haTaylor, r, C, hr, _, haBounds⟩ := ha
  obtain ⟨hbTaylor, r', C', hr', _, hbBounds⟩ := hb
  let U' := fun p z => (U p z).submatrix a.order a.order
  let V' := fun p z => (V p z).submatrix b.order b.order
  have haSmall : FrameFamilyBounds W (a.deg ∘ a.order) U' (min r r') C :=
    fun p hp z hz => haBounds p hp z (lt_of_lt_of_le hz (min_le_left _ _))
  have hbSmall : FrameFamilyBounds W (b.deg ∘ b.order) V' (min r r') C' :=
    fun p hp z hz => hbBounds p hp z (lt_of_lt_of_le hz (min_le_right _ _))
  have haSeries : HasSeriesFrame W φ (a.T.val.submatrix a.order a.order) U' :=
    fun p hp i j => haTaylor p hp (a.order i) (a.order j)
  have hbSeries : HasSeriesFrame W φ (b.T.val.submatrix b.order b.order) V' :=
    fun p hp i j => hbTaylor p hp (b.order i) (b.order j)
  have hzero : ‖(0 : ℂ)‖ < min r r' := by simpa using lt_min hr hr'
  have hseries := haSeries.tensor hbSeries (fun p hp => haSmall.analyticAt hp hzero)
    (fun p hp => hbSmall.analyticAt hp hzero) e
  obtain ⟨L, hL, hBounds⟩ := haSmall.tensor hbSmall e
  refine ⟨?_, min r r', L, lt_min hr hr', hL, ?_⟩
  · intro p hp i j
    obtain ⟨i, rfl⟩ := order.surjective i
    obtain ⟨j, rfl⟩ := order.surjective j
    exact hseries p hp i j
  · exact hBounds

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
