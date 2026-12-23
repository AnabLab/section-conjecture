import SectionConjecture.LogBound.Register.Exact

/-!
# The normalization for the first register

Section 15 (`sec:metric`). At k = u j the normalizing factor is log k.
The stage uses the log of that same scale. Transfer identifies the
difference of masses with the cost of the relative index.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
variable {u v : ℕ → ℕ} {c : ℕ}
variable {X Y : Restrictions A}

/-- Normalized logarithm of the relative index in the arithmetic
sequence, with the coordinates indexed by the stage position. -/
def indexCost (u : ℕ → ℕ) (X Y : Restrictions A) (j : ℕ) : ℝ :=
  Real.log ((X j).relIndex (Y j) : ℝ) / Real.log (u j)

private theorem index_eq (h : X ≤ Y) (u : ℕ → ℕ) (j : ℕ) :
    (width (Y j) - width (X j)) / Real.log (u j) = indexCost u X Y j := by
  have hc := AddSubgroup.relIndex_mul_relIndex ⊥ (X j) (Y j) bot_le (h j)
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at hc
  have a : (Nat.card (X j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := X j)).ne'
  have b : ((X j).relIndex (Y j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos ((X j).relIndex_dvd_card (Y j)) Nat.card_pos).ne'
  unfold width indexCost
  rw [← hc, Nat.cast_mul, Real.log_mul a b, add_sub_cancel_left]

theorem mass_gap (h : X ≤ Y) (u : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ,
      (sub Y i).mass (sLog (value u i)) - (sub X i).mass (sLog (value u i)) =
        trim (sample (indexCost u X Y) i) := by
  eventually M =>
  intro i
  rw [Wire.mass, Wire.mass, ← map_sub, zoom_apply]
  congr 1
  unfold sample value Wire.cost sub
  transfer +merge
  exact index_eq h u i

/-- Total mass in the same units as the subgroup bound. -/
def cost (u : ℕ → ℕ) (A : ℕ → Type) (j : ℕ) : ℝ :=
  Real.log (Nat.card (A j) : ℝ) / Real.log (u j)

theorem total (u : ℕ → ℕ) (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)] :
    ∀ᵂ M, ∀ i : ★ ℕ, (wire A i).mass (sLog (value u i)) = trim (sample (cost u A) i) := by
  eventually M =>
  intro i
  rw [Wire.mass, zoom_apply]
  congr 1
  unfold value sample Wire.cost wire
  transfer +merge
  rfl

/-- Finite total normalized mass, with a uniform real bound. -/
def Fits [M : World] [Arith M] (u : ℕ → ℕ) (A : ℕ → Type) [∀ j, AddCommGroup (A j)]
    [∀ j, Alphabet (A j)] (i : ★ ℕ) (N : ℝ) : Prop :=
  (wire A i).Narrow (sLog (value u i)) ∧ st ((wire A i).mass (sLog (value u i))) ≤ N

variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

theorem fits {C : ℝ} (hc : ∀ᶠ j in indices hU, cost u A j ≤ C) :
    ∃ N : ℝ, ∀ᶠ q in U, Fits (M := q.world) u A q.i N := by
  obtain ⟨p, hp⟩ := exists_rat_gt C
  have l : {j | ((-1 : ℚ) : ℝ) < cost u A j} ∈ indices hU := by
    apply Filter.Eventually.of_forall
    intro j
    have hn : 0 ≤ cost u A j :=
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    exact lt_of_lt_of_le (by norm_num) hn
  have r : {j | cost u A j < (p : ℝ)} ∈ indices hU := hc.mono fun j a => a.trans_lt hp
  refine ⟨p, ?_⟩
  filter_upwards [hU.eventually (total u A), hU.eventually (lower_test (-1) (cost u A)),
    hU.eventually (upper_test p (cost u A)), (Stage.mem hU).mp l, (Stage.mem hU).mp r]
    with q mass low high a b
  let : World := q.world
  have up := ((high q.i).mp b).le
  have lim := (Limited.ratCast (-1)).between (Limited.ratCast p) (((low q.i).mp a).le) up
  have t := lim.st_mono (Limited.ratCast p) up
  rw [st_ratCast] at t
  unfold Fits Wire.Narrow
  rw [mass, trim_of_limited lim, st_map_real]
  exact ⟨Limited.map_real _ _, t⟩

/-- The normalized gap agrees with the sampled standard part whenever
the ordinary index contribution converges. -/
theorem difference (h : X ≤ Y) {r : ℝ} (hx : Tendsto (indexCost u X Y) (indices hU) (𝓝 r)) :
    ∀ᶠ q in U,
      let : World := q.world
      (sub Y q.i).mass (sLog (value u q.i)) - (sub X q.i).mass (sLog (value u q.i)) =
        realEmbed (q.read (indexCost u X Y)) := by
  filter_upwards [hU.eventually (mass_gap h u), (of_limit hU hx).1] with q eq a
  let : World := q.world
  exact (eq q.i).trans (trim_of_limited a)

end

end SectionConjecture.LogBound.Register
