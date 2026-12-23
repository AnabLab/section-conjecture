import SectionConjecture.LogBound.Gain.Common

/-!
# The factor from changing volume denominators

In (22.1) `eq:sign5` the ratio between the dimension of the pair
and the dimension of a window is fixed on each cloud. This permits
rescaling in the ordered real germ even before the quantities involved
are known to have separate real limits.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open OAI.Analysis Topology
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {z : Bulk ι} {t : ℝ} {X : Frame ι}

/-- A fixed dimension ratio gives a change of scale for [S]. -/
theorem fits (h : ∀ᶠ i in W.U, d i / z i = t) : W.Fits d z :=
  ⟨t, tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm)⟩

variable [Presentation.Sound]

/-- The fixed dimension ratio changes lattice volume by exactly that factor. -/
theorem vol_scale (h : ∀ᶠ i in W.U, d i / z i = t) (x : Lat W d X) :
    vol (x.rescale (fits h)) = algebraMap ℝ (RealGerm W.U) t * vol x := by
  rw [Lat.rescale, Rep.vol_lat]
  change (x.rep.rescale (fits h)).vol = _ * x.rep.vol
  rw [Rep.vol, Rep.vol, ← trim_const_mul]
  apply trim_congr
  filter_upwards [h] with i hi
  rw [Rep.rescale_pp, ← hi, mul_comm, div_mul_div_cancel₀ (d.pos i).ne']

/-- A directed measurement scales before taking any real limit. -/
theorem call_scale (h : ∀ᶠ i in W.U, d i / z i = t) (x y : Lat W d X) (q : ℝ) :
    call (x.rescale (fits h)) (y.rescale (fits h)) q =
      algebraMap ℝ (RealGerm W.U) t * call x y q := by
  rw [call, ← Lat.rescale_shift, gap, ← Lat.rescale_sup, vol_scale h,
    vol_scale h, ← mul_sub]
  rfl

end
end SectionConjecture.LogBound.Gain
