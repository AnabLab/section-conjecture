import SectionConjecture.LogBound.LegendreBlock.CMChartFrameCommon
import SectionConjecture.LogBound.TorusSelection.ScheduleRadius

/-!
# Scalar clearance from the ordered marked runs

Trcal 194–232. Checking one ordered run at one complex embedding
rules out algebraic collisions. A finite list of such routes gives
uniform clearance at all embeddings, before sampling or selecting
the common order. No gap at the two moving endpoints is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open scoped Grid Alphabet UpperHalfPlane Classical

variable {w : CuspRoute Unit} {H : Hall} {C : Cage H}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {F : Torsor C.B (GL I (ZMod (2 ^ n)))}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → H.Pt}
    {B : MarkedBlock P I} {Z : Type} {t : T} {σ : qbar →+* ℂ}

/-- The fixed auxiliary point and the interior stops actually lie in
the punctured line. Every pair of neighbouring interior vertices is
one small step in one direction, so their coordinates are distinct. -/
theorem template_of_song (p : HallFrames.Placement C P (fun t => (π t).toRingHom))
    (hc : C.cusp) (punctured : P.Punctured) (st : w.Stops)
    (level : TableLevel w.M C F)
    (base : (π t).toRingHom.comp level.base.toRingHom = σ.comp w.M.q)
    (cusp : level.base w.S.c = 0)
    (holes : level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A))
    (c : ShearRoutes B.gen Z) (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (f : Z → ℂ) (x : P.Y) (ht : P.base x = t) (sings : c.Sings f x)
    (start : P.z x = 1)
    (centres : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j)
    (temp : Therm) (M : ℝ) (weight : ℕ) :
    ∃ a : Template, a.tour = w ∧ a.temp = temp ∧ a.frame = M ∧ a.weight = weight := by
  let := Plank.holds
  obtain ⟨s, hs⟩ := punctured.stands t x ht
  have sings' : c.Sings f s.atMark := hs.symm ▸ sings
  obtain ⟨z, -, -, coord, step, -⟩ := o.lift s f sings'
  have read (j : Fin (w.r.n + 1)) (h₀ : j ≠ 0) (h₁ : j ≠ Fin.last w.r.n) :
      σ (w.M.q (w.r.centre j)) = (s.p (z j)).val :=
    (centres j h₀ h₁).trans ((coord j).trans
      (congrArg (fun y => o.coord (P.z y) (P.aux (P.base y)) f j) hs)).symm
  have away (u : ℂ) (hu : u ∈ P.U t) (i) (hi : i ∈ w.S.C.holes) :
      u ≠ σ (w.M.q i) := by
    have mem : level.base i ∈ (C.holes : Set H.A) := by
      rw [← holes]
      exact ⟨i, hi, rfl⟩
    have val : σ (w.M.q i) = (π t).toRingHom (level.base i) := (RingHom.congr_fun base i).symm
    rw [val]
    exact (p.mem t u).mp hu ⟨_, mem⟩
  refine ⟨⟨w, st, ?_, ?_, ?_, ?_, temp, M, weight⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨i, hi, hi'⟩ := (show (0 : H.A) ∈ level.base '' (w.S.C.holes : Set w.S.A) by
      rw [holes]; exact hc)
    rw [← level.base.injective (hi'.trans cusp.symm)]
    exact hi
  · intro i hi he
    have zero : π t (level.base w.S.c) = σ (w.M.q w.S.c) := RingHom.congr_fun base w.S.c
    rw [cusp, map_zero] at zero
    have hu : P.z x ∈ P.U t := by rw [← ht]; exact P.mem x
    apply away _ hu i hi
    have h := congrArg σ he
    rw [map_sub, ← zero, sub_zero, map_one] at h
    exact start.trans h.symm
  · intro j h₀ h₁ i hi eq
    exact away _ (s.p (z j)).property i hi ((read j h₀ h₁).symm.trans (congrArg σ eq))
  · intro j h₀ h₁ eq
    have bad : (s.p (z j.castSucc)).val = (s.p (z j.succ)).val :=
      (read _ h₀ (Fin.castSucc_ne_last j)).symm.trans
        ((congrArg σ eq).trans (read _ (Fin.succ_ne_zero j) h₁))
    rcases step j with h | h
    · exact h.1 bad
    · exact h.1 bad.symm

/-- Use a single positive gap for a finite list of actual runs.
The threshold works for every embedding of their algebraic centres. -/
theorem scheduled_pitch {J : Type} [Finite J] (v : J → CuspRoute Unit)
    (fixed : ∀ j, ∃ a : Template, a.tour = v j)
    {ρ C₀ : ℝ} (hρ : 0 < ρ) (hC : 0 < C₀) :
    ∃ R ≥ (1 : ℝ), ∃ δ > (0 : ℝ),
      (∀ j, (v j).Stops ∧ ∀ ν : qbar →+* ℂ, (v j).Separated ν δ R) ∧
      ∀ᶠ k : ℝ in atTop, LegendreBlock.FibreChart.Pitch ρ C₀ δ R k := by
  choose a ha using fixed
  obtain ⟨R, hR, δ, hδ, cover⟩ := schedule_radius a
  refine ⟨R, hR, δ, hδ, fun j => ?_,
    LegendreBlock.FibreChart.pitch_eventually hρ hC hδ⟩
  rw [← ha j]
  exact ⟨(a j).stops, (cover j).1⟩

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
