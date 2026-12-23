import SectionConjecture.LogBound.ScheduleFields.Tally

/-!
# A single signal bound for all marked comparisons

[A, C.29 and H.9], [M, lines 8021–8047] and Appendix A,
Proposition A.1 (`prop:ucal`). Use the same amplitude, grid
and arithmetic scales before and after the cover realization.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

open Schanuel.Presentation Schanuel.Circuit

namespace Frame.Budget

variable {F : Frame r N} {b : F.Budget d} {a c C D M : ℝ} {i j : ℕ}
  {ha : 0 ≤ a} {hD : Hole.Adequate (max c b.C) D} {L : b.ListAt a c}

/-- The test refers to exactly the two vertices, common
band and cover of the indicated location. -/
def checked (b : F.Budget d) (D : ℝ) (v : Location F d a c i)
    (z : Hole.Values (b.edge v)) (j n : ℕ) (J : ℝ) : Prop :=
  Test (z.field D (F.Z.K.height i)) (F.Z.K.height i) (dyadic j) n J

/-- The chosen amplitude bounds the signal-normalized
leak of every successful realization of any later field. -/
theorem short (h : Calibration.Usable (r := r) (b.family ha hD L).fields.ok i j)
    (v : Location F d a c i) (z : Hole.Values (b.edge v))
    {n : ℕ} {u ℓ J : ℝ} (p : Receipt M (F.Z.K.height i) (dyadic j) n u ℓ J)
    (test : b.checked D v z j n J) :
    ℓ / signal (F.Z.K.height i) n ≤ (1 + M / 4) * dyadic j :=
  signal_bound (F.one i) (by unfold dyadic; positivity) (usable h v z) test p

/-- Use the meromorphic transport theorem at the prescribed
number of modes. The same estimate applies with an unrestricted
passive register, before dividing by the replica scale. -/
theorem gate (pay : Refund C D M)
    (h : Calibration.Usable (r := r) (b.family ha hD L).fields.ok i j)
    (v : Location F d a c i) (z : Hole.Values (b.edge v)) (hc : c ≤ C)
    (hl : ‖(v.variation.p v.x : ℂ)‖ ≤ C) (hr : ‖(v.variation.p v.y : ℂ)‖ ≤ C)
    (hd : C + 1 ≤ D) (cof : (v.variation.U : Set ℂ)ᶜ.Finite)
    (hF : (F.Z.fuel i).b.t = (F.Z.fuel i).b.step)
    {n t : ℕ} (ht : 0 < t) (small : (t : ℝ) ≤ C)
    {X : Safe (F.Z.fuel i).C.mood} {ρ : Labels X v.cover.r}
    {A : Bridge X (beats (F.Z.fuel i) (dyadic j) n)}
    (written : Written (F.Z.fuel i).C.mood X v.cover.r (v.cover.r.q v.x) (v.cover.r.q v.y)
      (fun k => beats (F.Z.fuel i) (dyadic j) n k) t ρ A) :
    Tallied v.cover.r (v.cover.r.q v.x) (v.cover.r.q v.y) (-D * F.Z.K.height i) ρ A
      (fun ℓ J => b.checked D v z j n J →
        ℓ / signal (F.Z.K.height i) n ≤ (1 + M / 4) * dyadic j) :=
  pass (v.tally (j := j) (n := n) pay hc hl hr hd cof hF ht small written)
    (fun p => short h v z p)

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
