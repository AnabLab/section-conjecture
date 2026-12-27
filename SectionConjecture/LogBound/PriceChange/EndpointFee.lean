import SectionConjecture.LogBound.PriceChange.SlicePanel

/-!
# Scalar transport at the installed endpoints

Trcal 449–495 and trchoice 425–438. Compare the two turned scalar
points with the installed pair in the stable cells of each chart.
The common cold mode cancels in both comparisons. Combine the
errors over the markings before repeating the windows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks BoundaryCosts.Physical

local instance endpointSky : InterpolationSystem := recovery.sky

variable {w : Regime} {k ε : ℝ} {n r : ℕ}

/-- A stable transport bound between the two turned points costs
just their distances from the split and final scalar points. -/
theorem displacement_le_turn {P : ℕ} {c : ProductDisks.Chart w k P n} {V fee : ℝ}
    (a : Installed c r ε V) (M : Safe c.F.C.mood)
    (g : M.post ◇ c.Y.post ⇝ M.post ◇ c.Y.post)
    (x y : Stable (Cell c.F.W) c.Y.post)
    (h : dist (run g (basePt M.post ⊠ x)) (basePt M.post ⊠ y) ≤ fee) :
    displacement a M g ≤ dist a.z.cell x + dist y a.y.cell + fee := by
  unfold displacement
  refine (dist_triangle4 _ (run g (basePt M.post ⊠ x)) (basePt M.post ⊠ y) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, add_right_comm]
  exact add_le_add le_rfl h

variable {q : Grouped w k n} {V : Fin q.m → ℝ}
    (a : ∀ i, Installed (q.v i) r ε (V i)) (M : ∀ i, Safe (q.v i).F.C.mood)
    (x : ∀ i, Bool → Stable (Cell (q.v i).F.W) (q.v i).Y.post)

local notation "wire" i:max => Safe.post (M i) ◇ Safe.post (ProductDisks.Chart.Y (q.v i))
local notation "cold" i:max b:max => (basePt (Safe.post (M i)) ⊠ x i b)
local notation "first" => (fun i => dist (AuxiliaryCompletion.cell (Installed.z (a i))) (x i false))
local notation "second" => (fun i => dist (x i true) (AuxiliaryCompletion.cell (Installed.y (a i))))

/-- Take the RMS of the sum of both errors, allowing any correlation.
The transport charge is paid once, independent of the window count. -/
theorem displacement_rms (g : ∀ i, wire i ⇝ wire i) {fee : ℝ}
    (h : ∀ i, dist (run (g i) (cold i false)) (cold i true) ≤ fee) :
    Flags.rms (fun i => displacement (a i) (M i) (g i)) ≤
      Flags.rms (first + second) + fee := by
  let f (_ : Fin q.m) := fee
  have hn : 0 ≤ fee := dist_nonneg.trans (h ⟨0, q.pos⟩)
  have hf : Flags.rms f ≤ fee :=
    PassiveWindows.rms_le_uniform q.pos (fun _ => hn) (fun _ => le_rfl)
  refine le_trans ?_ ((Flags.rms_add (first + second) f).trans (add_le_add le_rfl hf))
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ (show 0 ≤ displacement (a i) (M i) (g i) from dist_nonneg)
    (displacement_le_turn (a i) (M i) (g i) (x i false) (x i true) (h i)) 2

/-- Choose all the terminal gates with their prescribed matrix identities
`ok` and the endpoint allowance of `Panel.marked`. For a fixed share
`δ`, `ScalarSteps.exists_fraction` supplies the fee bound at every level. -/
theorem exists_paid_transport {η δ : ℝ} (ok : ∀ i, (wire i ⇝ wire i) → Prop)
    (transport : ∀ i, ∃ g : wire i ⇝ wire i, ok i g ∧
      dist (run g (cold i false)) (cold i true) ≤ 3 * 10 ^ 6 * η)
    (fee : 3 * 10 ^ 6 * η ≤ δ * signal k r)
    (errors : Flags.rms first + Flags.rms second ≤ (7 * ε / 128 - δ) * signal k r) :
    ∃ g : ∀ i, wire i ⇝ wire i, (∀ i, ok i (g i)) ∧
      Flags.rms (fun i => displacement (a i) (M i) (g i)) ≤ (7 * ε / 128) * signal k r := by
  choose g hg hd using transport
  refine ⟨g, hg, (displacement_rms a M x g hd).trans ?_⟩
  refine (add_le_add ((Flags.rms_add first second).trans errors) fee).trans_eq ?_
  rw [sub_mul, sub_add_cancel]

end
end SectionConjecture.LogBound.PriceChange
