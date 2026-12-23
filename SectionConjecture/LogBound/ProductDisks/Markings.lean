import SectionConjecture.LogBound.ProductDisks.Chart

/-!
# From individual preparations to the common window test

(21.1), (21.4) and the use of addendum Propositions 15–16
in Theorem 19.1. Each marking may have its own lift, register,
common phase projection and expression. Only the bounds and
number of windows are shared.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

local instance : InterpolationSystem := recovery.sky

variable {P d n m : ℕ}

open Schanuel.Window VolumeComparison
variable {r : Regime} {k o ε a b : ℝ}

namespace Chart

/-- The input estimates (P1) and (P2) at one marking.
The scalar realization does not depend on the sampling angle. -/
structure Estimates (v : Chart r k P d) (ε : ℝ) where
  motion : Motion d
  scalar : Scalar d
  moves (x : UnitAddTorus (Fin d) × Circle) :
    dist (v.f x.1 x.2) (sliceAt v.G v.S x.2) / (v.R / √2) ≤
      motion.error (motion.roots.read x)
  fixed (x : UnitAddTorus (Fin d) × Circle) :
    dist (v.scalar x.1) v.split / (v.R / √2) ≤ scalar.error (scalar.roots.read x).1
  moving_rms : motion.rms ≤ ε
  scalar_rms : scalar.rms ≤ ε
  near (q : ℂ) : ‖q‖ ≤ Real.exp (-(r.C * k)) →
    dist (v.G q) (v.G 0) / (v.R / √2) ≤ ε
  endpoint : dist (v.G 0) v.target / (v.R / √2) ≤ ε

variable (v : Fin m → Chart r k P d) (hm : 0 < m) (e : Fin n ≃ Fin m × Fin P)

/-- Windows in the final order, computed from these charts. -/
def windows := Panel.windows (fun j => (v j).panel) hm e

/-- Build the entire row, including the sampled moving disk
and all identifications with this board. -/
def row (j : Fin m) (h : (v j).Estimates ε) (ho : ε + r.ε ≤ o) :
    Row r k o (windows v hm e) j where
  trial z := (v j).trial z (Panel.inner (fun i => (v i).panel) hm e j z)
    ((add_le_add_left ((v j).inner_le ((Real.sqrt_nonneg _).trans h.moving_rms) h.near)
      r.ε).trans ho)
  observed _ := rfl
  measurable := (v j).joint.aemeasurable
  endpoint i := (Panel.endpoint (fun j => (v j).panel) hm e j i).le
  motion := h.motion
  scalar := h.scalar
  moves := h.moves
  fixed := h.fixed

/-- The total boundary allowance is twice the individual one.
The inner comparison also uses the recovery tolerance. -/
theorem circles (j : Fin m) (h : (v j).Estimates ε)
    (hb : 2 * ε ≤ b) (ho : ε + r.ε ≤ o) (ha : ε ≤ a) :
    CirclesAt r k (windows v hm e) b o a j :=
  (row v hm e j h ho).circles h.moving_rms h.scalar_rms hb (h.endpoint.trans ha)

/-- The total window budget for this finite list of markings. -/
theorem budget (h : ∀ j, (v j).Estimates ε) :
    ∃ B : (windows v hm e).Budget, B.total = 4 * ε + r.ε := by
  let j : Fin m := ⟨0, hm⟩
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans (h j).moving_rms
  obtain ⟨B, hB⟩ := Construction.budget (windows v hm e)
    (show 0 ≤ 2 * ε by positivity) (add_nonneg he r.pos.le) he
    (fun i => (circles v hm e i (h i) le_rfl le_rfl le_rfl).circles.prepared (v i).ready)
  exact ⟨B, hB.trans (by ring)⟩

include hm in
/-- RMS comparison with the exact target copies at the arithmetic
labels. No union bound over markings or windows is taken. -/
theorem cost (h : ∀ j, (v j).Estimates ε) (σ : ℝ) :
    (∫ z, meanSq (fun l : Fin n =>
      let a := v (e l).1
      dist (a.w.I (a.window (e l).2) (a.join.attach (a.A z) (a.scalar z)))
        (a.u.copies _ (a.join.tensor a.target a.split)) / (a.R / √2)) / σ ^ 2 ∂law d)
      ≤ ((4 * ε + r.ε) / σ) ^ 2 := by
  obtain ⟨B, hB⟩ := budget v hm e h
  rw [← hB]
  exact B.integral σ

end Chart

end
end SectionConjecture.LogBound.ProductDisks
