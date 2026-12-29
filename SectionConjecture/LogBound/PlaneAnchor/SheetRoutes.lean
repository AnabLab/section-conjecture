import SectionConjecture.LogBound.PlaneAnchor.SheetWindow
import SectionConjecture.LogBound.PlaneAnchor.TurnReading
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Topology Node
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

/-- C2.12–15, trperiod Lemma `lem:gen`. A single smaller window works
for both continuation between arbitrary marked lifts on this sheet
and the full turn from each of them. Keep the given mark function. -/
theorem sheet_routes {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {H : Hall} {p : S} {g : G} {U : Set (S × G × ℂ)}
    (hU : U ∈ 𝓝 (p, g, (0 : ℂ))) (m : S × G × ℂ → ℂ → H.Mark)
    (hm : Continuous (fun w : ↥(sheetDomain U) => m w.val.1 w.val.2)) :
    ∃ V ∈ 𝓝 (p, g, (0 : ℂ)), V ⊆ U ∧ IsOpen V ∧ Nonempty ↥(sheetDomain V) ∧
      (∀ w₀ w : ↥(sheetDomain V), ∃ α : Path w₀ w,
        ∃ δ : Path (m w₀.val.1 w₀.val.2) (m w.val.1 w.val.2),
          ∀ t, δ t = m (α t).val.1 (α t).val.2) ∧
      ∀ y ∈ V, ∀ z, Puiseux.q z = y.2.2 →
        Continuous (fun t : I => m (circleAt y t) (z + (t : ℂ))) := by
  obtain ⟨V, hVo, hV, hVU, hsc, -, turn, -⟩ := sheet_window hU
  have sub : sheetDomain V ⊆ sheetDomain U := fun u hu => ⟨hVU hu.1, hu.2⟩
  have hmV : Continuous (fun w : ↥(sheetDomain V) => m w.val.1 w.val.2) :=
    hm.comp (continuous_inclusion sub)
  refine ⟨V, hV, hVU, hVo, inferInstance, fun w₀ w => ?_, fun y hy z hz => ?_⟩
  · let α : Path w₀ w := PathConnectedSpace.somePath w₀ w
    exact ⟨α, α.map hmV, fun t => rfl⟩
  · have mem : ∀ t : I, (circleAt y t, z + (t : ℂ)) ∈ sheetDomain V :=
      fun t => turn y z ⟨hy, hz⟩ t
    let c : C(I, ↥(sheetDomain V)) :=
      ⟨fun t => ⟨(circleAt y t, z + (t : ℂ)), mem t⟩, by fun_prop⟩
    exact hmV.comp c.continuous

end SectionConjecture.LogBound.PlaneAnchor.Transport
