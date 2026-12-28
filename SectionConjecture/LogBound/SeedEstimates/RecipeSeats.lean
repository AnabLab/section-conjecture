import SectionConjecture.LogBound.SeedEstimates.CentralSeats
import SectionConjecture.LogBound.SeedEstimates.SourceRecipe
import SectionConjecture.LogBound.SeedEstimates.NativeBudgets

/-!
# Seating the prescribed generation trees

Trcal 21–29, 97–112 and trmark 7–64. Fix the source recipes and the
column types of their leaf pages. The number of seats is common to
the whole list. A band length bound is only needed at leaves that
occur in a recipe. The extra anchor blocks use the preimage band.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.SourceRecipe

noncomputable section

open Filter OAI.AlgebraicGeometry.ZilberPink Grid
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open HodgeBounds HodgeBounds.DiagramBounds Arena DigitWindows Circuit Seating
open MarkedWires
open scoped Alphabet

universe u

section Page

variable {Leaf : Type u} {sh : Leaf → BlockShape}
    {B : Type} {I : B → Type} {R : B → ℕ → Type}
    {A : Leaf → PairedData} (r : SourceRecipe Leaf)
    (v : ∀ l, BlockPage I R (sh l) (A l))

/-- Joining pages does not enlarge a region. The bound can vary with
the scale, and applies also to every new hot and cold anchor. -/
theorem page_lengths {D : Region} {L : ℝ} (hD : (D.len : ℝ) ≤ L)
    (hv : r.All fun l => ∀ j, (((v l).regions j).len : ℝ) ≤ L) :
    ∀ j, (((r.page D v).regions j).len : ℝ) ≤ L := by
  induction r with
  | leaf l => exact hv
  | plus p q hp hq =>
    rintro (i | j)
    · exact hp hv.1 i
    · exact hq hv.2 j
  | cold p n hp =>
    rintro (i | j)
    · exact hp hv i
    · exact hD
  | hot n q hq =>
    rintro (i | j)
    · exact hD
    · exact hq hv j

variable {b : CentralBand} {w : ℕ} {L : ℝ}

local notation "k" => (Nat.cast (w ^ 2) : ℝ)

/-- In particular, different leaves can be cut from different translates
of the central band. No estimate on the translating integers is needed. -/
theorem used_lengths (hw : 2 ≤ w ^ 2) (hb : b.width / Real.log 2 ≤ L)
    (hv : r.All fun l => ∀ j, ∃ s : ℤ, (v l).regions j ≤ (b.band w).shift s) :
    r.All fun l => ∀ j, (((v l).regions j).len : ℝ) ≤ L * Real.log k := by
  have hk : 1 ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hw)
  induction r with
  | leaf l =>
    intro j
    obtain ⟨s, hs⟩ := hv j
    exact (SamplePages.shifted_length hw hs).trans
      (mul_le_mul_of_nonneg_right hb (Real.log_nonneg hk))
  | plus p q hp hq => exact ⟨hp hv.1, hq hv.2⟩
  | cold p n hp => exact hp hv
  | hot n q hq => exact hq hv

variable [Fintype B] [∀ x, Finite (I x)]

/-- One roster for the given full page, including repeated blocks. Choose
it before the target register, its pattern or the prescribed relabelling. -/
theorem seat_page {n : ℕ} (seats : SamplePages.Seats L (r.shape sh).W n)
    (hw : 2 ≤ w ^ 2) (hb : b.width / Real.log 2 ≤ L)
    (hR : ∀ x, Nonempty (R x 0))
    (hv : r.All fun l => ∀ j, (((v l).regions j).len : ℝ) ≤ L * Real.log k) :
    let p := r.page (b.preimage w) v
    ∃ q : Plan R n, ∀ {Y : Type} [AddCommGroup Y] [PeriodBounds.Alphabet Y]
      (φ : Pattern (∀ j, panel ((r.shape sh).W j) (p.regions j)) Y),
      Ready k (SamplePages.sample p.blocks φ) q := by
  intro p
  have hk : 1 ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hw)
  have hpre : ((b.preimage w).len : ℝ) ≤ L * Real.log k :=
    (SamplePages.shifted_length (s := -b.move (w ^ 2)) hw le_rfl).trans
      (mul_le_mul_of_nonneg_right hb (Real.log_nonneg hk))
  obtain ⟨q, hq⟩ := seats k hk (r.page_lengths v hpre hv) hR p.blocks
  exact ⟨q, fun φ => (hq φ).1⟩

end Page

open Construction PassiveWindows ProductDisks PriceBounds Schanuel.CAT

/-- Freeze the sources before choosing a depth and the joint regime. The
same seat count works for all entries, including the four common tests
and the arc. Later bands and grades enter only in `seat_page`. -/
theorem reserve [OriginalSpaceLaws] [Arena.Facts]
    (h d : ℕ) (band : Scales.Band) {δ Bc : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bc)
    (L : ℝ) {Z : Type} [Finite Z] {Leaf : Z → Type u}
    (r : ∀ z, SourceRecipe (Leaf z)) (sh : ∀ z, Leaf z → BlockShape)
    {U : Z → Type} [∀ z, Fintype (U z)] (I : ∀ z, U z → Type) [∀ z x, Finite (I z x)] :
    let α := Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)
    ∀ᶠ n : ℕ in atTop, (∀ z, SamplePages.Seats L ((r z).shape (sh z)).W n) ∧
      0 < α ∧ ∀ᶠ J : ℝ in atTop, 0 ≤ J ∧
      (∃ H, ∀ z, wireBound (I z) n J ≤ H) ∧
      Nonempty (∀ z, Budget (I z) n ScaleCap.width J (wireAmplitude (I z) n J ScaleCap) α) ∧
      ∀ᶠ span : ℝ in atTop, ∀ C > 0, ∃ reg : Regime,
        reg.L = span ∧ reg.C = C ∧ reg.ε ≤ α ∧ reg.βmax = 1 - band.δ / 4 ∧
        Lengths.span ((n : ℝ) * n) ScaleCap.width J (α/4) ≤ reg.L ∧
        ∀ᶠ k : ℝ in atTop, ∀ β ≤ reg.βmax, Nonempty (WindowCalendar reg k β) ∧
          ∀ x : ℂ, ‖x‖ ≤ Real.exp (-reg.C * k) → x ∈ specDom (k ^ β) := by
  intro α
  filter_upwards [SamplePages.uniform_seating L (fun z => ((r z).shape (sh z)).W)]
    with n seats
  obtain ⟨ha, hall⟩ := nativeBudgets h d band hδ hB I (fun _ => n) (fun _ => ScaleCap)
  refine ⟨seats, ha, ?_⟩
  filter_upwards [hall] with J hJ
  obtain ⟨H, hb⟩ := (Set.finite_range (fun z => wireBound (I z) n J)).bddAbove
  refine ⟨hJ.1, ⟨H, fun z => hb (Set.mem_range_self z)⟩, hJ.2.1, ?_⟩
  filter_upwards [hJ.2.2, eventually_ge_atTop (Lengths.span ((n : ℝ) * n) ScaleCap.width J
    (α/4))] with span hspan hs C hC
  obtain ⟨reg, hr, depth, small, exp, _, calendar⟩ := hspan C hC
  exact ⟨reg, hr, depth, small, exp, hs.trans_eq hr.symm, calendar⟩

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.SourceRecipe
