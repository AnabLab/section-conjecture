import SectionConjecture.LogBound.Clipping.Single
import SectionConjecture.LogBound.Clipping.Price

/-!
# Recovering the edge after a cut

[A, §F.8], Appendix A. Resolve the full square numerically
using the gain and the one-test lower bound. The upper
bound in the opposite direction is the chord inequality.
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

variable {u : FullBand B t I}

/-- A point with the correct length over the marker cannot
pass the single test at any smaller squared distance. -/
theorem recover (hK : B.Trace K) (r : Single K m q) (hu : u.StepAt (fun _ => 0))
    (hx : x.Shows X) (g : Gain u X) (h : Reads K m x q) : Activation.Edge u X := by
  have l : u.Local X :=
    ⟨t.width, by rw [le_iff.mp g.le, zero_add, D_of_le g.le, g.len]⟩
  obtain ⟨_, hv, hv'⟩ := (play r h).floor
  have lb := le_of_tendsto_of_tendsto hv (radial_limit hK hu hx l.lift_sq.symm) hv'
  rw [Round.goal, Nat.card_unique, Nat.cast_one, one_mul] at lb
  have lower : algebraMap ℝ _ (t.width ^ 2) ≤ u.sq X :=
    ((algebraMap_strictMono (Ht B.U)).monotone lb).trans_eq l.lift_sq
  have eq : u.sq X = algebraMap ℝ _ (t.width ^ 2) :=
    le_antisymm ((sq_le_of_le g.le).trans_eq (by rw [g.len, _root_.sq, map_mul])) lower
  have sat := Saturated.of_sq_ge g.le l (by rw [g.len, eq, _root_.sq, map_mul])
  exact ⟨sat.pure_iff.mp hu.pure, g.le, g.len, eq⟩

/-- Once the marker is compatible, compatibility of
the whole family follows from the optimality argument
at each positive width. -/
theorem slices (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (r : Single K m q)
    {b y : ∀ t, FullBand B t I} {z : ∀ t, BandFamily B t I}
    (hb : ∀ t, (b t).StepAt (fun _ => 0))
    (data : ∀ t, 0 < t.width →
      (z t).Shows (y t) ∧ Activation.Edge (b t) (y t) ∧ Reads K m (z t) q) :
    Activation.Slices y where
  low t s w := by
    obtain ⟨hx,ex,rx⟩ := data t (of_bottom w)
    obtain ⟨hy,ey,ry⟩ := data _ w
    have rd := low hK hm hx ex.pure s w rx
    have gain := bottom ex s w
    rw [(steps hb).low t s w] at gain
    exact unique hK r (hb _) (hx.sliceLow s) hy
      (recover hK r (hb _) (hx.sliceLow s) gain rd) ey rd ry
  high t s w := by
    obtain ⟨hx,ex,rx⟩ := data t (of_top w)
    obtain ⟨hy,ey,ry⟩ := data _ w
    have rd := high hK hm hx ex.pure s w rx
    have gain := top ex s w
    rw [(steps hb).high t s w] at gain
    exact unique hK r (hb _) (hx.sliceHigh s) hy
      (recover hK r (hb _) (hx.sliceHigh s) gain rd) ey rd ry

end
end SectionConjecture.LogBound.Clipping
