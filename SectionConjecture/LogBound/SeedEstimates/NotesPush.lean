import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData
import SectionConjecture.LogBound.SeedEstimates.SeedTicket

/-!
# The notes move with the level sheet, and the central start

Trmark 189–220 (#2120, the H certificate). A sound choice of notes is
determined at every level sheet over the arithmetic point, and pushing the
sheet by `h` multiplies every note by `h`. So the column of a translated tip is
the translation of the column of the raw tip, whatever choice of notes is
made at the point. A ticket whose central frame is the zero vertex has
trivial step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix

section Notes

variable [Digit] {A T : Type} [CommRing A] [TopologicalSpace T] {F : UnmarkedBlock A T}

/-- A level sheet pushed by an element of the group lies over the same point
and the same line coordinate. -/
theorem lies_push {n : ℕ} {R : Type*} [CommRing R]
    {p : F.levels n →+* R} {x : A →+* R} {z : R} (hp : F.Lies p x z) (h : F.group n) :
    F.Lies ((F.levels n).push h p) x z where
  base r := by
    rw [Torsor.push_apply, UnmarkedBlock.baseMap, RingHom.comp_apply, AlgEquiv.commutes]
    exact hp.base r
  val := by
    rw [Torsor.push_apply, UnmarkedBlock.coord, AlgEquiv.commutes]
    exact hp.val

/-- **Notes move with the sheet.** If a frame at the point is reached from the
sheet `p`, then the notes at the pushed sheet are the pushed notes. -/
theorem notes_push {v : F.Notes} {b : A →+* qbar} {σ : qbar →+* ℂ}
    {t : T} {fr : F.Frames} (hv : F.MatchesFrame v b σ t fr) {n : ℕ}
    {p : F.levels n →+* qbar} (hp : F.Lies p b (b F.C.aux)) {g : F.group n} {y : F.P.Y}
    (hy : F.P.base y = t) (hl : y ∈ F.P.landing)
    (hg : (F.levels n).push g (σ.comp p) = fr n y) (h : F.group n) (i : F.brass.gen.Name) :
    v n ((F.levels n).push h p) i = h.val *ᵥ v n p i := by
  have hg' : (F.levels n).push (g * h⁻¹) (σ.comp ((F.levels n).push h p)) = fr n y := by
    rw [Torsor.push_mul]
    change (F.levels n).push g ((F.levels n).push h⁻¹ ((F.levels n).push h (σ.comp p))) = _
    rw [← (F.levels n).push_mul h⁻¹ h, inv_mul_cancel, Torsor.push_one, hg]
  have e₁ := hv n p hp g y hy hl hg i
  have e₂ := hv n _ (lies_push hp h) (g * h⁻¹) y hy hl hg' i
  have key : ∀ (M : F.group n) (x z : F.I → DigitRing n), M.val *ᵥ x = M.val *ᵥ z → x = z := by
    intro M x z hxz
    have := congrArg (fun q => (M⁻¹).val *ᵥ q) hxz
    simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mulVec] using this
  apply key (g * h⁻¹)
  rw [e₂, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, e₁]

end Notes

namespace ArchSlice.Wire.Ticket

open OAI.AlgebraicGeometry.ZilberPink PuiseuxBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ}

/-- **The central start.** When the central frame of the ticket is the zero
vertex itself, the step is trivial. -/
theorem step_eq_one_of_central (i : Ticket w) (h : i.central.1 = (w.γ 0).1) : i.step = 1 := by
  have hs := i.factor (t := i.central) (shift := 1) (a := 1)
    (by rw [Torsor.push_one, h]) (by rw [Torsor.push_one])
  rw [one_mul] at hs
  exact hs.symm

end ArchSlice.Wire.Ticket

end SectionConjecture.LogBound.SeedEstimates
