import SectionConjecture.LogBound.SeedEstimates.RootTube

/-!
# A common price for the moving steps

The price is independent of the labels and the width. Take it for
all ordered pairs of vertices, so both directions are covered. The
price is valid on an entire tube before choosing the rank tolerance.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open CompositeHeights (Fare totalCharge_nonneg)
open scoped Grid Alphabet Matrix.Norms.L2Operator

local instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)
    {X : Type} [Fintype X] [DecidableEq X]

/-- Evaluate one moving step at the full set of arguments. -/
def atRoots (ρ : p.M.G →* Equiv.Perm X) (d : ℕ) (i j : Fin (p.r.n + 1)) (x : Bool → ℂ) :
    Matrix (X × Fin d) (X × Fin d) ℂ :=
  evalM σ (p.extend x) (step HahnSeries.C ρ d (p.C * d) (p.marks i) (p.marks j))

private lemma price (f : Fare) (d : ℕ) (i j : Fin (p.r.n + 1)) (ρ : p.M.G →* Equiv.Perm X)
    (h : MovingGates.Tag p.v p.e (p.s.ι none) (f + p.v.tick (10 * ((p.C + 1) * d)))
      (step HahnSeries.C ρ d (p.C * d) (p.marks i) (p.marks j)))
    (x : Bool → ℂ) (hx : Annular p.radii (p.extend x))
    (hz : p.depths (p.extend x) (p.s.ι none) ≤ ℓ.S false + 1) :
    ‖p.atRoots ρ d i j x‖ ≤ Real.exp
      (f.2 (Transport.Port.arch σ) + (ℓ.S false + 1) * f.1 +
        10 * ((p.C : ℝ) + 1) * (p.v.s (Transport.Port.arch σ) + (ℓ.S false + 1)) * d) := by
  have H := h (Transport.Port.arch σ)
  rw [Transport.Port.arch, Arith.Emb.cHom_ofCompleted] at H
  have v := H.bulk.op_le_arch rfl H.pole (p.inside _ hx _) (p.depth_lower _ hx)
  rw [depth_pin] at v
  refine v.trans (Real.exp_le_exp.mpr ?_)
  let t := 10 * ((p.C + 1) * d)
  change f.2 (Transport.Port.arch σ) + (t : ℝ) * p.v.s (Transport.Port.arch σ) +
    p.depths (p.extend x) (p.s.ι none) * ((f.1 + t : ℕ) : ℝ) ≤ _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))).trans_eq ?_
  unfold t
  push_cast
  ring

/-- Once d is at most β times the scale D, the norm bound has
exponent H D for a constant H independent of the scale. -/
theorem step_price (room : p.Room) {β : ℝ} (hβ : 0 < β) :
    ∃ r > 0, ∃ H ≥ 0, ∀ D : ℝ, 1 ≤ D → ∀ d : ℕ, (d : ℝ) ≤ β * D →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : p.M.G →* Equiv.Perm X)
        (i j : Fin (p.r.n + 1)) (θ : Spin) (x : Bool → ℂ),
        dist x (Puiseux.tint ℓ.e ℓ.S θ) ≤ r →
        Annular p.radii (p.extend x) ∧ ‖p.atRoots ρ d i j x‖ ≤ Real.exp (H * D) := by
  obtain ⟨r,hr,tube⟩ := p.tube room
  obtain ⟨f,hf⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    tag_step (p.lights i) (p.lights j) p.M.frame.kit).exists
  let B := f.2 (Transport.Port.arch σ) + (ℓ.S false + 1) * f.1
  let C := 10 * ((p.C : ℝ) + 1) * (p.v.s (Transport.Port.arch σ) + (ℓ.S false + 1))
  refine ⟨r,hr,|B| + |C| * β, by positivity, ?_⟩
  intro D hD d hd X _ _ ρ i j θ x hx
  obtain ⟨ha,hz⟩ := tube θ x hx
  have width : d + p.C * d ≤ (p.C + 1) * d := by rw [add_mul, one_mul, add_comm]
  refine ⟨ha, (p.price f d i j ρ (hf i j ρ true _ _ _ width) x ha hz).trans
    (Real.exp_le_exp.mpr ?_)⟩
  rw [add_mul |B|, mul_assoc |C|]
  exact add_le_add ((le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg _) hD))
    (mul_le_mul (le_abs_self C) hd (Nat.cast_nonneg _) (abs_nonneg _))

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
