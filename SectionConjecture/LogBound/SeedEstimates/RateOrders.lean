import SectionConjecture.LogBound.TorusLevels.IssuePrices
import SectionConjecture.LogBound.SeedEstimates.MovingDemands

/-!
# One list at the speed of the chosen grid

Trchoice 371–425 and trcal 114–189. The finite set of formats, their prices,
seat count and chart bounds are fixed before the amplitude. The depth also
pays for every rank below that of the tensor presentation. The speed of
the chosen physical layer is sufficient, without monotonicity in rank.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel CAT CalibratedSides Construction
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable (v : TourFormats) (r : WireLimits)

/-- The vertex counts and determinant thresholds are chosen for the
fixed finite list, without using a mode or the selected pair. -/
structure Bounds where
  N : ℕ
  holes : v.Z → ℕ
  det : v.Z → ℕ
  floor : v.Z → ℝ
  plays : ∀ n ≥ N, ∀ z j, (v.chart z j).Plays n
  large : ∀ z, r.C ≤ floor z ∧ (r.C₀ : ℝ) ≤ floor z

variable {v r} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  (R : v.Reservation h d b hδ hB L) (A : v.Bounds r) (T : r.Tariff)

/-- The remaining choices, made as soon as the layer and its speeds
are known. There is a single menu even for repeated or empty blocks. -/
structure Orders (speed : ℕ → ℝ) where
  rank : v.Z → ℕ
  depth : v.Z → ℝ
  list : ℕ → Demand
  index : v.Z → ℕ
  distinct : Function.Injective index
  card : ∀ z t, Fintype.card (v.ι z t) ≤ rank z
  room : ∀ z, A.floor z ≤ depth z
  reaches : ∀ z m, m ≤ rank z → speed m + 1 ≤ depth z
  price : ∀ z, ((R.bill z).wireCost (T := GridInputs.cap) le_rfl
    (2 * r.n₀ + 1) (depth z) T.M₀).demand = list (index z)

private theorem orders_aux {Z : Type} [Finite Z] {F : Z → Type} [∀ z, Fintype (F z)]
    (ι : ∀ z, F z → Type) [indices : ∀ z t, Fintype (ι z t)]
    (n : ∀ z, F z → Type) [∀ z t, Fintype (n z t)]
    (sq : ι = fun z t => n z t × n z t) (count len M : ℕ) (J ε : ℝ)
    (bill : ∀ z, Budget (ι z) count GridInputs.cap.width J
      (wireAmplitude (ι z) count J GridInputs.cap) ε) (speed : ℕ → ℝ) (floor : Z → ℝ) :
    ∃ (rank : Z → ℕ) (depth : Z → ℝ) (π : ℕ → Demand) (index : Z → ℕ),
      Function.Injective index ∧
      (∀ z t, Fintype.card (ι z t) ≤ rank z) ∧ (∀ z, floor z ≤ depth z) ∧
      (∀ z m, m ≤ rank z → speed m + 1 ≤ depth z) ∧
      ∀ z, ((bill z).wireCost (T := GridInputs.cap) le_rfl len (depth z) M).demand =
        π (index z) := by
  subst ι
  cases Subsingleton.elim (fun z t => instFintypeProd (n z t) (n z t)) indices
  obtain ⟨rank, depth, list, index, inj, card, room, reaches, price⟩ :=
    moving_demands n (fun _ => count) (fun _ => len) (fun _ => M)
      GridInputs.cap J ε bill speed floor
  exact ⟨rank, depth, list, index, inj,
    fun z t => (Fintype.card_prod (n z t) (n z t)).trans_le (card z t), room, reaches, price⟩

/-- Paired indices give the list, specialized to the very budgets
reserved before issuing the packets. The same reservation works for
any later speed function. -/
theorem orders (n : ∀ z, v.F z → Type) [∀ z t, Fintype (n z t)]
    (sq : v.ι = fun z t => n z t × n z t) (speed : ℕ → ℝ) :
    Nonempty (Orders R A T speed) := by
  obtain ⟨rank, depth, list, index, inj, card, room, reaches, price⟩ :=
    orders_aux v.ι n sq R.count (2 * r.n₀ + 1) T.M₀ R.J _ R.bill speed A.floor
  exact ⟨⟨rank, depth, list, index, inj, card, room, reaches, price⟩⟩

namespace Orders

variable {R A T} {speed : ℕ → ℝ} (q : Orders R A T speed)

/-- The tariff entry before any sampling or seating. -/
def cost (z : v.Z) : WireCost :=
  (R.bill z).wireCost (T := GridInputs.cap) le_rfl (2 * r.n₀ + 1) (q.depth z) T.M₀

theorem cusp (z : v.Z) : r.C ≤ q.depth z :=
  (A.large z).1.trans (q.room z)

theorem jets (z : v.Z) : (r.C₀ : ℝ) ≤ q.depth z :=
  (A.large z).2.trans (q.room z)

end Orders
end SectionConjecture.LogBound.SeedEstimates.TourFormats
