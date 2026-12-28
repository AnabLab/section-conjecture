import SectionConjecture.LogBound.SeedEstimates.ShiftedVisits
import SectionConjecture.LogBound.SeedEstimates.CuspLifts

/-!
# The issued marking and row at a horizontal sample

Trcal 207–246. Read a single replica at angle one. Take its limit
on the half-plane before undoing the frame change in the fibre.
This gives both premises of the translated sample comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Filter
open MumfordTate.Spec
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : Letters w} {wet : w.Wet} {x : Circle} {τ : Equiv.Perm b.X}
    {k : ℝ} {seed : ThermalData k} {t : Therm} {W : GridW seed t}
    {B : Pairing b.n} {F : Filtration b.n} {D ε : ℝ} {L : ℕ}
    (v : u.ShiftedVisits wet (pair x 1) τ W B F D ε L)

/-- The limit at a vertex recovers the very same issued sheet. -/
theorem ShiftedVisits.center_at_one (j : Fin (v.trip.n + 1)) :
    let r := Fin.cast (congrArg Nat.succ v.length) j
    w.M.F.push (v.g r) (v.m.β (v.trip.v j).center) = lift wet x 1 r := by
  intro r
  have e : v.m.β (v.trip.v j).center = w.M.F.push (v.g r)⁻¹ (lift wet x 1 r) := by
    apply RingHom.ext
    intro f
    have h := ((v.m.cont f).tendsto _).comp ((v.trip.v j).tends 0)
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [v.samples 0] with l hl
    exact RingHom.congr_fun (hl j) f
  rw [e, ← MarkedSystems.Torsor.push_mul, mul_inv_cancel, MarkedSystems.Torsor.push_one]

/-- For every marked tip use precisely the translation already
computed for the horizontal sample. -/
theorem ShiftedVisits.tip_sample (pos : b.n ↪ Fin w.r.n) (note : b.n → ℍ → b.n → ℤ)
    (hits : ∀ i j, Fin.cast (congrArg Nat.succ v.length) j = (pos i).succ →
      v.trip.shear j = flick b false i (note i (v.trip.v j).center)) (i : b.n) :
    ∃ z : ℍ, ∃ g : w.M.G, w.M.F.push g (v.m.β z) = lift wet x 1 (pos i).succ ∧
      (left b (u.main g))⁻¹ * u.row (pos i).succ * left b (u.main g) =
        (left b τ)⁻¹ * (flick b false i (note i z))⁻¹ * left b τ := by
  let j := Fin.cast (congrArg Nat.succ v.length).symm (pos i).succ
  have hj : Fin.cast (congrArg Nat.succ v.length) j = (pos i).succ := Fin.ext rfl
  refine ⟨(v.trip.v j).center, v.g (pos i).succ, ?_, ?_⟩
  · simpa only [hj] using v.center_at_one j
  · simpa only [hj, hits i j hj] using v.rows j

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
