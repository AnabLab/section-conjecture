import SectionConjecture.LogBound.FlagLimits.Measured
import SectionConjecture.LogBound.MeasuredFlags.Probes

/-!
# The two squared readings of one measured representative

`Proof-ProbeGrids` §6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the readings
of `trwindow.tex` 118–133: for a representative `x` of a measured point and a chain of charts with a
common cap, the anchor coordinate of its profile at the time `t` is the standard part of the
normalized squared speed of the chain, and the distance coordinate is the normalized squared
distance from `x` to the ray of the chain at the time `t`.

* `square_anchor`, `realEmbed_square_distance`: the two coordinates;
* `rd_cast`, `ray_cast`: transport along an equality of arenas.
-/

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagLimits FlagMetric Active Ranks Wire.Register

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]
  {u : ℕ → ℕ} {Y : ℕ → Restrictions A} {n : ℕ}

section Point

variable [M : World] [Arith M] [DistanceKit M] [Rules M] [Discard M] {i : ★ ℕ}
  {S : Register.State u A i}

/-- `Proof-ProbeGrids` §6: the anchor coordinate of a measured profile is the standard part of the
normalized squared speed of the chain, times `t ^ 2`. -/
theorem square_anchor (P : Point S) (F : FlagLimits.Frame Y n i) {C : ℝ}
    (hC : F.chain.Cap (sLog (value u i)) C) (t : ℕ) :
    square n t (P.sample F) .anchor =
      (t : ℝ) ^ 2 * st (zoom (sLog (value u i)) F.chain.speed) := by
  have h := hC.slope P.rep
  rw [F.count] at h
  change (t : ℝ) ^ 2 * FlagLimits.speed n (F.chain.profile P.X P.x) = _
  rw [← h, st_map_real]

/-- `Proof-ProbeGrids` §6: the distance coordinate of a measured profile is the normalized squared
distance from the representative to the ray of the chain at the time `t`. -/
theorem realEmbed_square_distance (P : Point S) (F : FlagLimits.Frame Y n i) {C : ℝ}
    (hC : F.chain.Cap (sLog (value u i)) C) (t : ℕ) :
    realEmbed (square n t (P.sample F) .distance) =
      zoom (area P.t (sLog (value u i))) (rd P.x (F.chain.ray P.a P.t (tick P.t t)) ^ 2) := by
  have h := hC.slope P.rep
  rw [F.count] at h
  have hs := (hC.coordinates P.rep (.signal t)).1
  change realEmbed ((t : ℝ) ^ 2 * FlagLimits.speed n (F.chain.profile P.X P.x) -
    F.chain.profile P.X P.x (.signal t)) = _
  change _ = value (sLog (value u i)) P.t P.x (F.chain.ray P.a P.t (tick P.t t)) at hs
  rw [map_sub, map_mul, h, hs, F.chain.signal_eq P.b.good, map_pow, map_natCast]
  ring

end Point

section Cast

variable [M : World] {B : Wire} {a a' : ★ Arena}

/-- Distances are unchanged by transport along an equality of arenas. -/
theorem rd_cast (e : a = a') (x y : B.Register a) :
    rd (cast (congrArg (fun b => B.Register b) e) x)
      (cast (congrArg (fun b => B.Register b) e) y) = rd x y := by
  subst e
  rfl

/-- Rays commute with transport along an equality of arenas. -/
theorem ray_cast (e : a = a') (f : Chain B) (t : Temp) (s : ★ ℝ) :
    f.ray a' t s = cast (congrArg (fun b => B.Register b) e) (f.ray a t s) := by
  subst e
  rfl

end Cast

end

end SectionConjecture.LogBound.JointPlan.ProbeReadings
