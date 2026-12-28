import SectionConjecture.LogBound.TorusExpansion.DigitArc
import SectionConjecture.LogBound.TorusExpansion.ComplexGraph

/-!
# The analytic chart required by the two finite time corrections

The marked sample provides the value of the original series and the
translation of its displacement. Reinserting the constant gives one
chart function with both series expansions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.RankCircuits.EC ComplexGraph
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {F S : Type} [Field F] (ψ : F →+* ℂ) (x : S → PowerSeries F)

/-- The same witnesses work at every order of the time jet. -/
theorem chart_playback {r : ℝ} {t : ℂ} (ht : ‖t‖ < r)
    (conv : ∀ i, w∞.Converges (fun _ : Unit => r) (PowerSeries.map ψ (x i)))
    {pt : S → ℂ} (hp : ∀ i, pt i = w∞.sum (PowerSeries.map ψ (x i)) (fun _ => t))
    {δ : S → PowerSeries ℂ} (hd : δ = shift (displacement ψ x) (fun _ => t)) :
    ∃ u : S → (Unit → ℂ) → ℂ,
      (∀ i, w∞.HasSeries (fun _ : Unit => r) (u i) (PowerSeries.map ψ (x i))) ∧
      ∀ i, w∞.HasSeriesAt (u i) (fun _ => t)
        (δ i + algebraMap ℂ (PowerSeries ℂ) (pt i)) := by
  let D := displacement ψ x
  let c := arcPoint ψ x
  let u := fun i z => c i + w∞.sum (D i) z
  have mem : (fun _ : Unit => t) ∈ w∞.disc (fun _ => r) := fun _ => ht
  have hD (i) : w∞.Converges (fun _ : Unit => r) (D i) :=
    (conv i).sub (w∞.converges_C _ (c i))
  have globalSeries (i) : w∞.HasSeries (fun _ : Unit => r) (u i) (PowerSeries.map ψ (x i)) := by
    have he : PowerSeries.C (c i) + D i = PowerSeries.map ψ (x i) := by
      dsimp only [D, displacement, c]
      abel
    rw [← he]
    exact (w∞.hasSeries_C _ (c i)).add (hD i).hasSeries
  refine ⟨u, globalSeries, fun i => ?_⟩
  have hi : pt i = c i + w∞.sum (D i) (fun _ => t) :=
    (hp i).trans ((globalSeries i).sum_eq mem)
  have he : δ i + algebraMap ℂ (PowerSeries ℂ) (pt i) =
      PowerSeries.C (c i) + w∞.seriesAt (w∞.sum (D i)) (fun _ => t) := by
    rw [hd, PowerSeries.algebraMap_eq, hi, map_add]
    change w∞.seriesAt (w∞.sum (D i)) (fun _ => t) -
      PowerSeries.C (w∞.sum (D i) (fun _ => t)) +
      (PowerSeries.C (c i) + PowerSeries.C (w∞.sum (D i) (fun _ => t))) = _
    abel
  rw [he]
  exact (w∞.hasSeriesAt_C _ (c i)).add ((hD i).analytic.analyticAt mem).hasSeriesAt

end SectionConjecture.LogBound.TorusExpansion
