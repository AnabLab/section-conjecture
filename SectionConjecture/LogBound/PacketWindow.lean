import SectionConjecture.LogBound.PacketBridge
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Windows
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SamplingResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerMeasureProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.SimultaneousLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtaleProofs

/-!
# Small-ball estimates imply simultaneous packets, §11

S, proof of Proposition `approx:packets` (iii), lines 3281–3584. The
p-adic window engine works for every sufficiently large real scale.
Only algebraicity over ℚ_p is needed for the centre, and the fractions
can be taken with constant one.
-/

open Filter
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.Inputs.SplitSheets

theorem padicWindows : WindowPadic :=
  WindowPadic.of_prerequisites MahlerSampling.MahlerHeightLaws.holds
    GenericEtale.holds MahlerSampling.EtaleSamplingExists.holds
    MapConcentration.PadicMapConcentration.of_prerequisites

theorem fromBall : FromBall := by
  intro p _ m hm a _ ha K hK _ δ hδ hδ' hb
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have halg : ∀ i, IsAlgebraic ℚ_[p] (a i) := by
    intro i
    obtain ⟨x, hx⟩ := ha i
    rw [← hx]
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
      (Algebra.IsAlgebraic.isAlgebraic x)
  have hη := half_pos hδ
  have hη' := half_lt_self hδ
  have ht : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hw := padicWindows p (Fin m) a halg δ ⟨hδ, hδ'⟩ (δ / 2) ⟨hη, hη'⟩
  refine ⟨δ / 2, 1, hη, hη', zero_lt_one, ?_⟩
  filter_upwards [hb, ht.eventually hw] with n hn h
  have hoff : BallBound a δ (K n) := by
    have e := Subsingleton.elim (UniformSpace.Completion.algebra (PadicAlgCl p) ℤ)
      (Ring.toIntAlgebra ℂ_[p])
    intro d hd P hP hdP hbP
    obtain ⟨s, hs, hv⟩ := hn d hd P hP hdP hbP
    rw [e] at hv
    exact ⟨s, by simpa only [omega, neg_mul] using hs, hv⟩
  obtain ⟨ρ, hρ, hlarge, hwin⟩ := h hoff
  refine ⟨ρ, hρ.1, hρ.2, hlarge, fun E _ _ C => C.good_of_packets ?_⟩
  exact PacketBridge.holds (Fin m) ℂ_[p] _ _ _ hwin

end SectionConjecture.Inputs.SplitSheets
