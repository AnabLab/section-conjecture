import SectionConjecture.LogBound.PlaneAnchor.PairedReadings
import SectionConjecture.LogBound.PlaneAnchor.SheetWindow

/-!
# One neighbourhood for all logarithmic lifts of the smoothing parameters

Inside a given neighbourhood of the node, shrink the base of a cut reading to an
open set on which the chosen logarithm of every smoothing unit is continuous and
every logarithmic lift of the transverse time is realized, for all labels at once.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

/-- A single smaller open works for all logarithmic lifts, keeping the
chosen logarithm of each smoothing unit on the entire open. -/
theorem CutReading.sheet {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [Finite E] {F : Pencil S G}
    {A : E → Chart S G} {p : S} {g : G} {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {W : Chart.SeamWindow F A p g} {r : ℝ} {u v c : E → ℂ}
    (R : CutReading F A p g N W r u v c) {U : Set (S × G × ℂ)}
    (hu : U ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∃ V ∈ 𝓝 (p, g, (0 : ℂ)), IsOpen V ∧ V ⊆ U ∩ R.K ∧
      (∀ e, ContinuousOn (R.read e).log V) ∧
      ∀ y ∈ V, ∀ τ, Puiseux.q τ = y.2.2 → ∀ e,
        Nonempty ((R.read e).Realization F y τ) := by
  have ha : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ e, AnalyticAt ℂ (R.read e).log y :=
    eventually_all.mpr fun e => (R.read e).regular.eventually_analyticAt
  obtain ⟨V, hV, hVo, hxV⟩ :=
    eventually_nhds_iff.mp ((show ∀ᶠ y in 𝓝 _, y ∈ U from hu).and (R.valid.and ha))
  refine ⟨V, hVo.mem_nhds hxV, hVo, fun y hy => ⟨(hV y hy).1, (hV y hy).2.1.1⟩,
    fun e y hy => ((hV y hy).2.2 e).continuousAt.continuousWithinAt, ?_⟩
  intro y hy τ hτ e
  exact (hV y hy).2.1.2.2 τ hτ e

end SectionConjecture.LogBound.PlaneAnchor.Node
