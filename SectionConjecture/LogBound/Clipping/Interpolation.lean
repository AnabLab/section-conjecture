import SectionConjecture.LogBound.Clipping.Matched

/-!
# Both clipped phase readings

[A, §F.8], Appendix A. Use the full order equality with
the geodesic for a pure state. Interpolate the ghost in
the same parameter at the lower cut and keep it at the
upper endpoint at the other cut.
-/

namespace SectionConjecture.LogBound.Clipping

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Fintype I]

open ActivationPlane
variable {m : ∀ i, Meter (B.arena i)}
variable {x : BandFamily B t I} {X : FullBand B t I} {q : Query I}

open FullBand

/-- Clip at the upper boundary. The ghost temperature moves
from the cold endpoint in the same proportion as the state. -/
theorem low (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hx : x.Shows X) (hp : X.Pure) (s : t.Span) (hw : 0 < (t.bottom s).width)
    (h : Reads K m x q) : Reads K m (x.sliceLow s) q := by
  have p := hp default
  rw [fullIn_default] at p
  obtain ⟨r,hr⟩ := fraction s (of_bottom hw)
  have e : (Obj.anchor _ _ t.l).geo X.full r = (X.sliceLow s).full := by
    rw [p.geo_cold, hr, full_sliceLow]
  have hs := (Raw.shows_anchor B.deep (FullLabels I) t.l).geo hx.full r
  rw [e] at hs
  apply change hK hm (hx.sliceLow s) hs
  have g := Pass.chord (matched hm t.l q) h
    (hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto) r
  rw [show (1 - (r:ℝ)) * t.l + r * t.u = (t.bottom s).u from
    (by ring : (1 - (r:ℝ)) * t.l + r * t.u = t.l + r * (t.u - t.l)).trans hr] at g
  exact g

/-- Clip at the lower boundary. The ghost stays at its hot
temperature throughout the interpolation. -/
theorem high (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hx : x.Shows X) (hp : X.Pure) (s : t.Span) (hw : 0 < (t.top s).width)
    (h : Reads K m x q) : Reads K m (x.sliceHigh s) q := by
  have p := hp default
  rw [fullIn_default] at p
  obtain ⟨r,hr⟩ := fraction s (of_top hw)
  have e : X.full.geo (Obj.anchor _ _ t.u) r = (X.sliceHigh s).full := by
    rw [p.geo_hot, hr, full_sliceHigh]
  have hs := hx.full.geo (Raw.shows_anchor B.deep (FullLabels I) t.u) r
  rw [e] at hs
  apply change hK hm (hx.sliceHigh s) hs
  have g := Pass.chord h (matched hm t.u q)
    (hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto) r
  rw [show (1 - (r:ℝ)) * t.u + r * t.u = t.u by ring] at g
  exact g

end
end SectionConjecture.LogBound.Clipping
