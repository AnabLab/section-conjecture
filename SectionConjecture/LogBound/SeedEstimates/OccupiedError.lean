import SectionConjecture.LogBound.SeedEstimates.SheetSeats

/-!
# Continue the occupied page to a complete family of songs

Only the actual landing at each code is needed. One can retain it on
every unused grade, and still read the original page literally.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Groups PeriodBounds HodgeBounds Transport Schanuel Circuit
open DigitWindows Grid CircleSeed OrdinaryTree LeafSeat HodgeState
open scoped Alphabet

universe u

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {band : ℕ → Region} {n : Λ → FI} (r : SourceRecipe Λ)
    (seats : ∀ l, LeafSeat I R band (n l)) {a : Arena} {t : Therm}
    (W : ℤ → ComplexState a t Unit) (i : ℕ)

theorem occupied_error (x y : HodgeState.Flags (cols I) R)
    (same : ∀ l, let s := seats l
      x s.block (band i) (s.grade i) = y s.block (band i) (s.grade i)) :
    letI := Fintype.ofFinite (r.shape (fun l => LeafSeat.shape (n l))).J
    let page := r.page (band i) (fun l => (seats l).page i)
    ∑ j, (page.blocks j).error (states W x) (states W y) ^ 2 ≤ 0 := by
  let := Fintype.ofFinite (r.shape (fun l => LeafSeat.shape (n l))).J
  intro page
  apply Finset.sum_nonpos
  intro j _
  refine error_on_page r (fun l => (seats l).page i) (K := band i)
    (states W x) (states W y) le_rfl ?_ j
  intro l j
  cases j with
  | inl => exact (zero_pow (by decide : 2 ≠ 0)).le
  | inr =>
    let s := seats l
    change dist (recenter (x s.block (band i) (s.grade i)) W (band i))
      (recenter (y s.block (band i) (s.grade i)) W (band i)) ^ 2 ≤ 0
    have h : x s.block (band i) (s.grade i) = y s.block (band i) (s.grade i) := same l
    rw [h, dist_self, zero_pow (by decide : 2 ≠ 0)]

end SectionConjecture.LogBound.SeedEstimates.M5
