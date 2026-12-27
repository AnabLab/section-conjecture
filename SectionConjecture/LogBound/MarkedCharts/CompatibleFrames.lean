import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Continuous reference frames for the prescribed torsors, with actual
reduction maps and the transport law on arbitrary arithmetic routes. -/
theorem compatible_frames {I : Type} [Fintype I] [DecidableEq I]
    {H : Hall} {X : ArithmeticSystem 2 H I} (h : X.Integral)
    (F : ∀ b : ℕ, Torsor H.A (GL I (ZMod (2 ^ b))))
    (hF : ∀ b, IsFrameTorsor h.onAnchorZ b (F b)) :
    ∃ f : ∀ b, ∀ s : H.Mark, H.Fiber s (F b),
      (∀ b (a : F b), Continuous (fun s => f b s a)) ∧
      (∀ {m b} (le : m ≤ b), ∃ π : TorsorMap (reduce le) (F b) (F m),
        ∀ s, (f b s).comp π.ψ = f m s) ∧
      ∀ b (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)),
        (F b).pushSol (GeneralLinearGroup.map (PadicInt.toZModPow b) (h.trZ s t r))
          (r.sol (f b s)) = f b t := by
  let x (b : ℕ) : Tagged (level h.onAnchorZ b) :=
    ⟨F b, (hF b).choose, (hF b).choose_spec.1, fun g k => (hF b).choose_spec.2 k g⟩
  refine ⟨fun b => (x b).frame, fun b => (x b).frame_cont, fun {m b} le => ?_,
    fun b s t r => ?_⟩
  · obtain ⟨π, hπ⟩ := (x b).map (x m) (reduce le) (reduce_level h.onAnchorZ le)
    exact ⟨π, (x b).frame_map (x m) π hπ⟩
  · have hl : level h.onAnchorZ b (H.moor s t r) =
        GeneralLinearGroup.map (PadicInt.toZModPow b) (h.trZ s t r) :=
      congrArg (GeneralLinearGroup.map (PadicInt.toZModPow b)) (h.onAnchorZ_moor s t r)
    exact hl ▸ (x b).frame_transport s t r

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
