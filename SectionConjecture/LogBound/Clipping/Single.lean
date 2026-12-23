import SectionConjecture.LogBound.Clipping.Interpolation

/-!
# One phase test on the full-band refinement

[A, §F.8], Appendix A. The given one-test round provides
the blocks on the smaller filter. The trace identifies the
optimal value and the comparison of winners gives zero square.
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

/-- The one-test comparison on the default full band. -/
abbrev Single (K : LogScale B.U) (m : ∀ i, Meter (B.arena i)) (q : Query I) : Prop :=
  Round B.deep.U (fun p : α × ℕ => K.height p.1) (fun p => m p.1)
    (fun p => radial p.2) (fun _ (_ : Unit) => ask q)

/-- Restrict only the block information. The cost bound for
all varying lists follows from the pointwise meter laws. -/
theorem single (hm : AsymptoticMeasurements B.U K.height m)
    (r : Round (full B.U) (fun p : α × ℕ => K.height p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (_ : Unit) => ask q)) :
    Single K m q := by
  have s := hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto
  obtain ⟨j,D,hD,h⟩ := r.blocks
  exact ⟨s.grows, cost s.laws, j, D, hD, h.filter_mono (deeper B)⟩

variable {u Y : FullBand B t I} {y : BandFamily B t I}

/-- The state already has the correct lower temperature. -/
theorem play (r : Single K m q) (h : Reads K m x q) : r.Plays t x.full :=
  ⟨.of_forall fun _ => (StateSpace.caps_restrict ..).lower, fun _ => h⟩

/-- A solution with the required edge wins. -/
theorem best (hK : B.Trace K) (r : Single K m q) (hu : u.StepAt (fun _ => 0))
    (hx : x.Shows X) (he : Activation.Edge u X) (h : Reads K m x q) :
    r.Wins t x.full := by
  refine ⟨play r h, ?_⟩
  rw [Round.goal, Nat.card_unique, Nat.cast_one, one_mul]
  exact radial_limit hK hu hx he.sq

/-- Two winners for the original and clipped seed, with
the same leads and test, agree in order. -/
theorem unique (hK : B.Trace K) (r : Single K m q) (hu : u.StepAt (fun _ => 0))
    (hx : x.Shows X) (hy : y.Shows Y) (ex : Activation.Edge u X) (ey : Activation.Edge u Y)
    (rx : Reads K m x q) (ry : Reads K m y q) : X = Y := by
  apply SeedGrid.unique ex ey
  rw [← hx.full.sq_eq hy.full]
  apply OAI.Analysis.Scale.negligible_iff.mpr
  have e := (best hK r hu hx ex rx).near (best hK r hu hy ey ry)
  refine e.congr' (.of_forall fun p => ?_)
  change dist (x.full p) (y.full p) / √(Real.log (K.height p.1)) = √(B.weight p.1) * dist (x.full p) (y.full p)
  rw [hK.weight, Real.sqrt_inv, div_eq_inv_mul]

end
end SectionConjecture.LogBound.Clipping
