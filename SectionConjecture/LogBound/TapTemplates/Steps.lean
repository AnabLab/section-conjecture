import SectionConjecture.LogBound.TapTemplates.Pairs

/-!
# A shared symbol at successive temperatures

Section 16 and [S, cloud-templates]. The cold top lies at
m. The highest k at which a digit is still visible places its
top at m+k u. All lower taps are kept, including the base
at zero and the original cold top.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}


variable {m u : ℝ}

/-- The tests on a digit of height r. The multiplier z is the
placement step of the cloud, independent of the local price. -/
def digit (m u : ℝ) (r : ℕ) (z : ℝ) {B : Type} : Tests B :=
  fun a x y => (a = 0 → x = y) ∧ ∀ j : ℕ, j ≤ r → a = (m + j * u) * z → x = y

/-- Include both endpoints, allowing zero lengths and ties. -/
def steps (hm : 0 ≤ m) (hu : 0 ≤ u) (r : ℕ) :
    FlagTests.Taps 0 (m + r * u) where
  J := Option (Fin (r+1))
  site
    | none => 0
    | some j => m + j.val * u
  le_site j := by cases j <;> dsimp <;> positivity
  site_le j := by
    cases j with
    | none => dsimp; positivity
    | some j =>
      have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
      dsimp
      gcongr
  has_a := ⟨none, rfl⟩
  has_b := ⟨some (Fin.last r), rfl⟩

omit [OperatorBounds] in
/-- The generator at one index reads exactly the prescribed digit. -/
theorem step_reads (hm : 0 ≤ m) (hu : 0 ≤ u) (r : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (B : Type) [Fintype B] [Nonempty B] :
    Reads (((steps hm hu r).scale z hz).tile B).gen (digit m u r z) := by
  refine ⟨(fun x _ => x), rfl, fun a x y => ?_⟩
  change (∀ j : Option (Fin (r+1)), a = (steps hm hu r).site j * z → x = y) ↔ _
  constructor
  · intro h
    refine ⟨fun e => h none (e.trans (zero_mul z).symm), ?_⟩
    exact fun j hj => h (some ⟨j,Nat.lt_succ_of_le hj⟩)
  · rintro ⟨h, h'⟩ (_|j)
    · intro e
      exact h (e.trans (zero_mul z))
    · exact h' j.val (Nat.le_of_lt_succ j.isLt)

variable (l : Laced C) (w : FlagTemplateLaws C)
  (hm : 0 ≤ m) (hu : 0 ≤ u) (hx : X.Warm)

include l w hm hu hx

/-- The tapped generator gives the canonical normalized point. -/
theorem shows_digit (r : ℕ) :
    Shows (C.ghz X 0 (m + r * u)) (fun i => digit m u r (C.step i)) := by
  let p := steps hm hu r
  refine ⟨w.vol_ghz hx _ _, Track.shared X (fun _ => p) (.const _) (.const _) (.const _),
    ?_, fun i => step_reads hm hu r _ (C.step_pos i).le (X i)⟩
  rw [l.taps]
  exact w.val_ghz hx p.le

/-- Exact distance for one digit, with all intermediate taps and
with no dependence on the common offset. -/
theorem one (r s : ℕ) :
    Pair C X (fun i => digit m u r (C.step i)) (fun i => digit m u s (C.step i))
      (X.rate / 2 * u ^ 2 * ((r : ℝ) - s) ^ 2) := by
  refine ⟨_, _, shows_digit l w hm hu hx r, shows_digit l w hm hu hx s,
    (w.balanced_ghz ..).symm.trans (w.balanced_ghz ..), ?_⟩
  rw [w.dist_ghz_sq hx (steps hm hu r).le (steps hm hu s).le]
  ring

end
end SectionConjecture.LogBound.TapTemplates
