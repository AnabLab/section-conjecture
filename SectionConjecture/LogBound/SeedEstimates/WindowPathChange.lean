import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.SeedEstimates.CanonicalDegrees
import SectionConjecture.LogBound.JointPlan.Centres.MovingPathChange

/-!
# Reindex the two moving flags at a lift

Keep the analytic frame, the good set and all its estimates. Only the
last Betti change is composed on the left. This is done separately on
each subchart before reading the two moving flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds Groups Matrix
open MarkedSystems FormalFlags FlagInterpolation
open JointPlan.Centres

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    (w : D.Window d) (g : GL D.root.n ℂ)

def rebase : D.Window d := { w with b := g * w.b }

theorem rebase_degreeBound (r : ℕ) : (w.rebase g).degreeBound r = w.degreeBound r := rfl

theorem rebase_source (h : w.Specializes) :
    (w.rebase g).Specializes ∧ (w.rebase g).SourceGoal :=
  ⟨h, fun _ => ⟨(w.rebase g).makeSource, h,
    fun _ _ hm q => (w.rebase g).ordinary h hm q⟩⟩

theorem rebase_lands {p : P} {A G : Tape ℂ D.root.n} (s : w.Lands p A G) :
    (w.rebase g).Lands p (push g.val A) (push g.val G) := by
  refine ⟨s.inside, ?_, ?_⟩
  · change push g.val A = push (g.val * w.b.val * (D.root.shot p).P.val) (D.atZero p)
    rw [Matrix.mul_assoc, push_mul g.val, s.active]
  · change push g.val G = push (g.val * w.b.val) (quiescent (D.root.shot p).H)
    rw [push_mul, s.dormant]

theorem rebase_lands_iff {p : P} {A G : Tape ℂ D.root.n} :
    (w.rebase g).Lands p A G ↔ w.Lands p (push (g⁻¹).val A) (push (g⁻¹).val G) := by
  constructor
  · intro l
    have back := (w.rebase g).rebase_lands g⁻¹ l
    have eq : (w.rebase g).rebase g⁻¹ = w := by simp [rebase]
    rwa [eq] at back
  · intro l
    have fw := w.rebase_lands g l
    rwa [← push_mul, ← push_mul, Units.mul_inv, push_one, push_one] at fw

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
