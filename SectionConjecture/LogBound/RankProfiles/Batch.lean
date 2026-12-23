import SectionConjecture.LogBound.RankProfiles.Affine

/-!
# The active length of one weighted batch

Sections 14 and 17. Each entry uses its own grid. The floor
on the six-variable average depends only on the original band,
and the numerical expression of each row commutes with averaging.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankProfiles

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Register Ranks

open Labels
open Shear (twice)
variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J D : FI} {p : Labels f I J}

open PadCalculus Availability Active

variable {X : Restrictions A} {Y : Restrictions B}
variable [M : World] [Arith M] [BandRules M]
variable {u : ℕ → ℕ} {i : ★ ℕ} {c R : ℕ} {h d : ℕ}
open RankTests
variable {s : p.Batch u i c} {x : Data} {r : Scales.Band}

/-- A list before taking the outer ultrafilter limit. Its active
entries must be the actual active lengths of the sampled grids. -/
structure Batch (r : Scales.Band) (s : p.Batch u i c) (x : Data) where
  data : Fin s.n → Data
  avg : ∑ j, s.weight j • data j = x
  retained :
    let _ := s.fi
    let _ := s.fj
    ∀ j : Fin s.n, st (s.grids j.val).β ∈ interval r
  active :
    let _ := s.fi
    let _ := s.fj
    ∀ j, data j .eta = length (s.grids j.val).m (s.grids j.val).β

namespace Batch

variable (b : Batch r s x)

/-- Each orientation has a uniform positive floor, even if the
active lengths vary with the engines and markings. -/
theorem bound (b : Batch r s x) : x .eta ∈ Set.Icc (Active.floor r) 1 := by
  let _ := s.fi
  let _ := s.fj
  have h (j : Fin s.n) : b.data j .eta ∈ Set.Icc (Active.floor r) 1 := by
    rw [b.active]
    exact length_mem _ (b.retained j) (s.grids j.val).generic
  have a := congrFun b.avg .eta
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at a
  rw [← a]
  constructor
  · calc
      _ = ∑ j, s.weight j * Active.floor r := by rw [← Finset.sum_mul, s.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).1 (s.nonneg j)
  · exact (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j).2 (s.nonneg j)).trans_eq
        (by rw [← Finset.sum_mul, s.total, one_mul])

/-- Average the prescribed numerical estimates for any one row. -/
theorem apply {H : Ranks.Hodge h d R} {a : Row} {side : Side} {test : ℕ → ℝ → Prop}
    (q : ∀ j, test j.val (value H a (b.data j))) : side.average s test (value H a x) := by
  refine ⟨_, q, ?_⟩
  rw [average H a _ _ s.total, b.avg]
  cases side <;> exact le_rfl

end Batch

end
end SectionConjecture.LogBound.RankProfiles
