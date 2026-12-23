import SectionConjecture.LogBound.Construction.Effects
import SectionConjecture.LogBound.Construction.Retraction

/-!
# Rank tests from a finite list of column calculations

Apply the one-sided version of Lemma 17.1 (`lem:table`) to the
actual jet matrices in the weighted samples. The two flags can
have different quotient minors. Only the common upper tests use
these minors.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

open RankProfiles RankTests PadCalculus Availability Active

variable [M : World] [Arith M] [BandRules M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
  {h d R P c : ℕ} {k β : ★ ℝ} {Y : Case E} {v : E → ℝ} {f : Matrix E D (★ ℤ)}
  {H : Ranks.Hodge h d R} {a : Row} {x : Data} {side : Side}
  {A : ★ Arena} {m : GridSystem k A c} {J : Band}

/-- The active and dormant quotient matrices and the separate
weight-compatible retraction. -/
structure Upper (s : RankTests.Test k P R v f) (β : ★ ℝ) (Y : Case E) : Prop where
  active : Graded (Poly (swell k β)) s.X.F Y.F ((f.map zReal).map cxMap)
  dormant : Graded (Poly k) s.X.G Y.G ((f.map zReal).map cxMap)
  weights : ∃ r : Matrix D E (★ ℝ), r * f.map zReal = 1 ∧
    MaxEntry (Subpower k) r ∧ Lowers v s.w r

/-- Assemble the two bounded splittings in their own cost classes. -/
theorem Upper.frames {s : RankTests.Test k P R v f} (u : Upper s β Y) : s.Frames β Y :=
  ⟨u.active.split s.costs.active, u.dormant.split s.costs.dormant, u.weights⟩

omit [Fintype E] [DecidableEq E] in
/-- The actual jet image at order i+1. -/
abbrev effect (s : RankTests.Test k P R v f) (i : Fin R) :=
  (s.before (i.val + 1)).map (s.jets.order i).effect

/-- The inputs at one grid position. Upper and lower refer to
lengths, so the jet rank inequalities point the other way. -/
def Check (side : Side) (H : Ranks.Hodge h d R) (a : Row) (x : Data)
    (P : ℕ) (β : ★ ℝ) (J : Band)
    (v : E → ℝ) (Y : Case E) (f : Matrix E D (★ ℤ)) : Prop :=
  Wide k (OrientationData.margin P) J ∧
  ∃ s : RankTests.Test k P R v f,
    side.bounds (s.uncut (st (J.right (sLog k))) (x .eta)) (raw H a x) ∧
    match side with
    | .upper => Upper s β Y ∧ ∀ i, Detected (effect s i) (charge a (H.costs.jets i))
    | .lower => s.Preserves Y ∧ ∀ i, Constrained (effect s i)
        (ambient a (H.costs.jets i)) (relations a (i.val + 1))

/-- Restore the actual length and deduct the charges on the same
jet equations. -/
theorem Check.checked (z : Check (k := k) side H a x P β J v Y f)
    (he : x .eta = length m β) (hn : 0 ≤ x .eta) :
    side.Checked R P m β J v Y f (RankProfiles.value H a x) := by
  obtain ⟨hw, s, hs, ht⟩ := z
  rw [value_eq]
  refine ⟨hw, s, ?_⟩
  have hp : 0 ≤ 2 * x .eta := by positivity
  cases side
  · refine ⟨ht.1.frames, ?_⟩
    rw [Side.bounds, RankTests.Test.net, ← he]
    refine sub_le_sub hs (mul_le_mul_of_nonneg_left ?_ hp)
    exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (ht.2 i).le
  · refine ⟨ht.1, ?_⟩
    rw [Side.bounds, RankTests.Test.net, ← he]
    refine sub_le_sub hs (mul_le_mul_of_nonneg_left ?_ hp)
    refine Finset.sum_le_sum fun i _ => Nat.cast_le.mpr ?_
    exact Nat.le_sub_of_add_le (ht.2 i).le


end
end SectionConjecture.LogBound.Construction
