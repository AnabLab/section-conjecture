import SectionConjecture.LogBound.Flags.Schedule
import SectionConjecture.LogBound.Scales.Rounding

/-!
# Square-root labels for the one-list presentation

The arithmetic estimates of §23 use the given integer scale k.
The two-real-copy hot bound of §§15–16 uses a single coefficient
list at label √k. Only after selecting the arithmetic schedule do
we pass to these labels. In particular there is no need to change
the row exponents, and no rounding error in the denominator.
-/

open Filter Topology

namespace SectionConjecture.LogBound

open Scales

noncomputable section

variable {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}

namespace Scales.Rounded

/-- Retain the original centres and exponents along any subsequence. -/
def restrict (u : Rounded K α P) {f : ℕ → ℕ} (hf : StrictMono f) : Rounded K α P where
  index := u.index ∘ f
  asc := u.asc.comp hf
  good j := u.good (f j)
  depth := u.depth ∘ f
  grows := u.grows.comp hf
  size j := u.size (f j)
  k := u.k ∘ f
  increasing := u.increasing.comp hf
  formula j := u.formula (f j)
  ratio := u.ratio.comp hf.tendsto_atTop

theorem square (u : Rounded K α P) {i : ℕ} (hi : 2 ≤ i) :
    u.k i = (u.k i).sqrt ^ 2 := by
  obtain ⟨j, hj⟩ := Nat.dvd_factorial (by decide : 0 < 2) (hi.trans (u.grows.id_le _))
  have f := u.formula i
  rw [hj, mul_comm 2 j, pow_mul] at f
  rw [f, Nat.sqrt_eq']

end Scales.Rounded

namespace Register

open Flags

variable {s : Survey} (r : s.Schedule) (u : Rounded K α P)

/-- Drop the first two positions to ensure even exponents. The
selected scale still has the full factorial divisibilities. -/
def retained : Rounded K α P :=
  u.restrict (r.asc.comp (show StrictMono (fun j : ℕ => j + 2) from
    fun _ _ h => Nat.add_lt_add_right h 2))

def label (j : ℕ) := ((retained r u).k j).sqrt

theorem square (j : ℕ) : (retained r u).k j = label r u j ^ 2 :=
  u.square (le_trans (by omega : 2 ≤ j + 2) (r.asc.id_le _))

theorem increasing : StrictMono (label r u) := by
  intro i j h
  have v := (retained r u).increasing h
  rw [square r u i, square r u j] at v
  exact lt_of_not_ge fun hn => v.not_ge (Nat.pow_le_pow_left hn 2)

/-- Keep every arithmetic experiment and its list cap. The new
survey is used only to index the geometric calculations. -/
def indexed : Survey where
  band := s.band
  scale := label r u
  asc := increasing r u
  cap j := s.cap (r.index (j + 2))
  unbounded := s.unbounded.comp (r.asc.comp
    (show StrictMono (fun j : ℕ => j + 2) from fun _ _ h => Nat.add_lt_add_right h 2)).tendsto_atTop
  admissible j := s.admissible (r.index (j + 2))
  test j := s.test (r.index (j + 2))

/-- No new choice of markings, phase, cloud or replicas. -/
def schedule : (indexed r u).Schedule where
  index := id
  asc := strictMono_id
  depth j := r.depth (j + 2)
  grows := r.grows.comp (show StrictMono (fun j : ℕ => j + 2) from
    fun _ _ h => Nat.add_lt_add_right h 2).tendsto_atTop
  retained j := r.retained (j + 2)
  valid j := r.valid (j + 2)
  result j := r.result (j + 2)

theorem scales (h : s.scale = u.k) (j : ℕ) :
    r.scale (j + 2) = (retained r u).k j ∧
    (retained r u).k j = ((schedule r u).scale j) ^ 2 :=
  ⟨congrFun h _, square r u j⟩

end Register
end

end SectionConjecture.LogBound
