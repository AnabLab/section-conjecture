import SectionConjecture.LogBound.SeedEstimates.CentralPages
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales

/-!
# One number of seats for the central presentations

Trmark 7–64 and fxgrid 22–48. Fix the source lists, including the
extra cold and hot factors, before taking the tolerances. For a given
list of blocks the same plan works for every residue pattern.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.SamplePages

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds HodgeBounds.DiagramBounds Arena DigitWindows Circuit Seating MarkedWires
open scoped Alphabet

/-- Includes the displayed band, its preimage and restrictions of either. -/
theorem shifted_length {b : CentralBand} {w : ℕ} {r : Region} {s : ℤ}
    (hw : 2 ≤ w ^ 2) (hr : r ≤ (b.band w).shift s) :
    (r.len : ℝ) ≤ b.width / Real.log 2 * Real.log (↑(w ^ 2 : ℕ) : ℝ) := by
  have h := (Region.len_mono hr).trans_eq (Region.len_shift _ _)
  exact (Nat.cast_le.mpr h).trans (length_bound b w hw)

/-- A fixed width also suffices when source bands are given only by
asymptotic endpoint bounds, allowing bounded padding at either end. -/
theorem lengths_of_fits {J : Type} [Finite J] {K : ℕ → J → Region}
    {F : Filter ℕ} {k : ℕ → ℕ} {a : ℝ}
    (fit : ∀ j, ScalarCopy.Fits (fun i => K i j) k F a) :
    ∀ᶠ i in F, ∀ j, ((K i j).len : ℝ) ≤ (a + 1) / Real.log 2 * Real.log (k i) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [fit j (a + 1) (lt_add_one _)] with i hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hi

/-- Place the blocks before choosing the residue pattern. The same
plan can be used with any of the later budgets at this size. -/
def Seats (L : ℝ) {J : Type} [Finite J] (W : J → Type) [∀ j, Finite (W j)] (N : ℕ) : Prop :=
    ∀ (k : ℝ), 1 ≤ k →
      ∀ {K : J → Region}, (∀ j, ((K j).len : ℝ) ≤ L * Real.log k) →
      ∀ {B : Type} [Fintype B] {I : B → Type} [∀ x, Finite (I x)]
        {R : B → ℕ → Type}, (∀ x, Nonempty (R x 0)) →
      ∀ v : ∀ j, Block I R (W j) (K j),
        ∃ p : Plan R N, ∀ {Y : Type} [AddCommGroup Y] [PeriodBounds.Alphabet Y]
          (φ : Pattern (∀ j, panel (W j) (K j)) Y),
          let m := sample v φ
          Ready k m p ∧ ∀ {H A α : ℝ} (d : Budget I N ScaleCap.width H A α),
            (d.invoice.order k m p).recipe = d.invoice.recipe ∧
              width (Y × (d.invoice.order k m p).W) ≤ d.invoice.budget * Real.log k

/-- A common size for any finite family of fixed presentations. The
height, grades, markings, source bands and chosen blocks can all vary
after the size is fixed. The reset and the plan precede the target
and its pattern, including the restoration of the moving digits. -/
theorem uniform_seating (L : ℝ) {Z : Type} [Finite Z]
    {J : Z → Type} [∀ z, Finite (J z)] (W : ∀ z, J z → Type) [∀ z j, Finite (W z j)] :
    ∀ᶠ N : ℕ in atTop, ∀ z, Seats L (W z) N := by
  refine eventually_all.mpr fun z => ?_
  obtain ⟨n, hn⟩ := format (W z) L
  filter_upwards [eventually_ge_atTop n] with N hN
  intro k hk K len B _ I _ R hR v
  have hs : (sources v).Fits N k := (hn hk len v).mono hk hN
  obtain ⟨p, e, hp, he⟩ := Seating.seat hR hk (sources v) hs.toSmall
  refine ⟨p, ?_⟩
  intro Y _ _ φ m
  have hm : Ready k m p := ⟨hk, hs, hp, e, he⟩
  refine ⟨hm, ?_⟩
  intro H A α d
  exact d.issued.sign _ _ _ hm

end
end SectionConjecture.LogBound.SeedEstimates.SamplePages
