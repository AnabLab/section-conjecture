import SectionConjecture.LogBound.ProductDisks.Factors

/-!
# Normalized windows from the actual amplified board

Equations (21.1) and (21.4). Restrict the two array measurements,
the contractions and both references to the labels used by the
phase argument. This is the version of `Frequency.windows` for
the spectator completion, including the signal normalization.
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

section

variable {A B : Type*} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {R : ℝ}

/-- Pull the measured distances back to the smaller set of labels,
normalizing before taking the mean square. -/
@[instance_reducible] def scaled (f : A → X) (h : 0 < R) : PseudoMetricSpace A where
  dist a b := dist (f a) (f b) / R
  dist_self a := by rw [dist_self, zero_div]
  dist_comm a b := by rw [dist_comm]
  dist_triangle a b c := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) h.le

/-- A continuous family of measurements is continuous in the
scaled pseudometric. -/
theorem scaled_in {D : Type*} [PseudoMetricSpace D] (f : A → X) (h : 0 < R)
    (u : D → A) (hu : Continuous (f ∘ u)) :
    letI := scaled f h
    Continuous u := by
  let _ := scaled f h
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨δ, hd, hv⟩ := Metric.continuous_iff.mp hu x _ (mul_pos hε h)
  exact ⟨δ, hd, fun y hy => (div_lt_iff₀ h).mpr (hv y hy)⟩

/-- A continuous operator induces a continuous map of labels. -/
theorem scaled_map (f : A → X) (g : B → Y) (h : 0 < R) (u : A → B) (p : X → Y)
    (hp : Continuous p) (he : ∀ a, g (u a) = p (f a)) :
    letI := scaled f h
    letI := scaled g h
    Continuous u := by
  let _ := scaled f h
  apply scaled_in g h u
  rw [show g ∘ u = p ∘ f from funext he]
  refine hp.comp (Metric.continuous_iff.mpr fun x ε hε => ?_)
  exact ⟨ε / R, div_pos hε h, fun y hy => (div_lt_div_iff_of_pos_right h).mp hy⟩

end

/-- One marking on its own board, with windows indexed in the
order used in the arithmetic register. -/
structure Panel (P d : ℕ) where
  ι : Type
  F : Pod ι
  c : Pitch F
  s : c.Stock
  X : Safe F.C.mood
  w : Board ι
  window : Fin P ≃ Fin w.P
  R : ℝ
  pos : 0 < R
  actual : UnitAddTorus (Fin d) → s.P (w.Belt F ◇ X)
  disk : UnitAddTorus (Fin d) → s.P (w.Belt F ◇ X)
  centre : s.P X
  target : s.P X
  arithmetic : Continuous actual
  geometric : Continuous disk

namespace Panel

private abbrev Label (d : ℕ) := Bool × UnitAddTorus (Fin d)

private def full (v : Panel P d) : Label d → v.s.P (v.w.Belt v.F ◇ v.X)
  | (false, w) => v.actual w
  | (true, w) => v.disk w

private def part (v : Panel P d) (i : Fin P) :
    Label d ⊕ Bool → v.s.P (v.w.Rack v.F ◇ v.X)
  | .inl l => v.w.I (v.window i) (v.full l)
  | .inr false => v.s.copies _ v.centre
  | .inr true => v.s.copies _ v.target

/-- The normalizations use the number of windows on the
actual board even when labels have been permuted. -/
theorem average (v : Panel P d) (g : Fin v.w.P → ℝ) :
    meanSq (fun i => g (v.window i)) = (∑ p, g p ^ 2) / v.w.P := by
  have h : P = v.w.P := by simpa using Fintype.card_congr v.window
  change (∑ i, (P : ℝ)⁻¹ * g (v.window i) ^ 2) = _
  rw [← Finset.mul_sum, Equiv.sum_comp v.window (fun i => g i ^ 2)]
  exact congrArg (fun a : ℕ => (a : ℝ)⁻¹ * ∑ p, g p ^ 2) h |>.trans
    (by rw [div_eq_inv_mul])

/-- The pinned contraction estimate after scaling by the same
signal at the input and each output. -/
theorem contract (v : Panel P d) (x y : v.s.P (v.w.Belt v.F ◇ v.X)) :
    meanSq (fun i => dist (v.w.I (v.window i) x) (v.w.I (v.window i) y) / v.R) ≤
      (dist x y / v.R) ^ 2 := by
  rw [v.average (fun i => dist (v.w.I i x) (v.w.I i y) / v.R)]
  simp only [div_pow, ← Finset.sum_div]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (v.w.I_dist x y) (sq_nonneg _)

variable (v : Fin m → Panel P d) (hm : 0 < m) (e : Fin n ≃ Fin m × Fin P)

/-- Make the windows from the entire joint list of markings.
The two copies in each partial register are the actual
amplifications of the geometric center and the target. -/
def windows : Windows d n where
  rows := m
  count := P
  rows_pos := hm
  count_pos := by
    let i : Fin m := ⟨0, hm⟩
    exact Fin.pos ((v i).window.symm (v i).w.mid)
  index := e
  X _ := Label d
  Y _ _ := Label d ⊕ Bool
  arrayMetric j := scaled (v j).full (v j).pos
  windowMetric j i := scaled ((v j).part i) (v j).pos
  actual _ w := (false, w)
  disk _ w := (true, w)
  window _ _ := Sum.inl
  centre _ _ := .inr false
  target _ _ := .inr true
  continuous_actual j := scaled_in _ _ _ (v j).arithmetic
  continuous_disk j := scaled_in _ _ _ (v j).geometric
  continuous_window j i := scaled_map _ _ _ _ _ ((v j).w.continuous_I ((v j).window i))
    (fun _ => rfl)
  contract j x y := (v j).contract ((v j).full x) ((v j).full y)

/-- Full array error, with no extra factor from the number
of windows or the number of rows. -/
theorem boundary (j : Fin m) (x : UnitAddTorus (Fin d)) :
    (windows v hm e).boundary x j = dist ((v j).actual x) ((v j).disk x) / (v j).R :=
  rfl

/-- The inner comparison is in the order used by recovery. -/
theorem inner (j : Fin m) (x : UnitAddTorus (Fin d)) :
    meanSq ((windows v hm e).inner j x) =
      (∑ i, (dist ((v j).w.I i ((v j).disk x))
        ((v j).s.copies _ (v j).centre) / (v j).R) ^ 2) / (v j).w.P :=
  (v j).average (fun i => dist ((v j).w.I i ((v j).disk x))
    ((v j).s.copies _ (v j).centre) / (v j).R)

/-- Repetition preserves the center to target distance at
each individual window. -/
theorem endpoint (j : Fin (windows v hm e).rows) (i : Fin (windows v hm e).count) :
    dist ((windows v hm e).centre j i) ((windows v hm e).target j i) =
      dist (v j).centre (v j).target / (v j).R :=
  congrArg (· / (v j).R)
    (((v j).s.iso_copies ((v j).w.Rack (v j).F)).dist_eq (v j).centre (v j).target)

/-- This exact quantity is charged to the geometric list when
changing the endpoint of a distance in Theorem 19.1. -/
theorem error (x : UnitAddTorus (Fin d)) (i : Fin n) :
    (windows v hm e).error x i =
      let a := v (e i).1
      dist (a.w.I (a.window (e i).2) (a.actual x)) (a.s.copies _ a.target) / a.R :=
  rfl

end Panel

end
end SectionConjecture.LogBound.ProductDisks
