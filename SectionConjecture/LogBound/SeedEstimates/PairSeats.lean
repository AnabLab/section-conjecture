import SectionConjecture.LogBound.SeedEstimates.PreparedIssue
import SectionConjecture.LogBound.SeedEstimates.SeatFormat

/-!
# One choice of the pair constants for all seats

Trchoice 348–425. The constants of the paired reading are fixed before the sample.
The consumer fixes the exponent, the calibration, the cost, the size and the tolerance
(`PairConstants.fix`). The rank is then taken as one bound for the column counts of
all seats of the pages, which are finitely many. With it, the four conditions on the
constants that the admission of an issued seat takes (`PriceCert.AtStage.admit`) hold
at every seat at once, from conditions on the consumer's exponent and tolerance and on
the disk constants.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open Construction CircleSeed OrdinaryTree

/-- The column counts of the seats of the pages have a common bound: there are finitely
many seats and finitely many blocks at each. -/
theorem FramePages.exists_rank (P : FramePages) :
    ∃ R : ℕ, ∀ z b, Fintype.card (LeafSeat.cols (P.index z) b) ≤ R := by
  obtain ⟨R, hR⟩ := (Set.finite_range
    (fun s : Σ z, P.B z => Fintype.card (LeafSeat.cols (P.index s.1) s.2))).bddAbove
  exact ⟨R, fun z b => hR ⟨⟨z, b⟩, rfl⟩⟩

/-- The common bound of the column counts of the seats of the pages. -/
def FramePages.rank (P : FramePages) : ℕ := P.exists_rank.choose

/-- Every seat of the pages has at most `P.rank` columns in each block. -/
theorem FramePages.card_cols_le_rank (P : FramePages) (z : P.Z) (b : P.B z) :
    Fintype.card (LeafSeat.cols (P.index z) b) ≤ P.rank :=
  P.exists_rank.choose_spec z b

namespace M5

/-- **The constants of the seats**: `K₀` with the consumer's exponent `e`, calibration
`η`, cost `G`, size `M` and tolerance `ξ` (`PairConstants.fix`) and with the common
column bound of the pages as rank. All other constants are those of `K₀`. -/
def PairConstants.seats (K₀ : PairConstants) (P : FramePages) (e η G : ℝ) (M : ℕ)
    (ξ : ℝ) : PairConstants :=
  { K₀.fix e η G M ξ with rank := P.rank }

/-- The conditions on the constants that the admission of an issued seat takes
(`PriceCert.AtStage.admit`), at every seat of the pages: the rank bounds the column
counts, the exponent is in the regime, the disk constants are ordered under the depth of
the regime, and the cost is under the tolerance. -/
structure PairConstants.SeatAdmissible (K : PairConstants) (P : FramePages)
    (reg : Regime) : Prop where
  rank : ∀ z b, Fintype.card (LeafSeat.cols (P.index z) b) ≤ K.rank
  exponent : K.e ≤ reg.βmax
  lower : ((K.c + 3 : ℕ) : ℝ) ≤ K.C
  upper : K.C ≤ reg.C
  cost : K.κ ≤ K.ξ / 512 * GridInputs.cap.width

/-- **One choice of the constants for all seats.** If the consumer's exponent is in the
regime, the disk constants of `K₀` are ordered under the depth of the regime and the
cost of `K₀` is under the consumer's tolerance, then the constants of the seats satisfy
the conditions of the admission at every seat. -/
theorem PairConstants.seats_admissible (K₀ : PairConstants) (P : FramePages)
    (reg : Regime) {e η G : ℝ} {M : ℕ} {ξ : ℝ} (exponent : e ≤ reg.βmax)
    (lower : ((K₀.c + 3 : ℕ) : ℝ) ≤ K₀.C) (upper : K₀.C ≤ reg.C)
    (cost : K₀.κ ≤ ξ / 512 * GridInputs.cap.width) :
    (K₀.seats P e η G M ξ).SeatAdmissible P reg :=
  ⟨P.card_cols_le_rank, exponent, lower, upper, cost⟩

/-- The disk constants `c = 0`, `C` the depth of the regime and the cost
`κ = ξ / 512 · width` satisfy the conditions of `seats_admissible` once the depth of the
regime is at least `3`. -/
def PairConstants.disk (K₀ : PairConstants) (reg : Regime) (ξ : ℝ) : PairConstants :=
  { K₀ with c := 0, C := reg.C, κ := ξ / 512 * GridInputs.cap.width }

/-- The constants of the seats from `PairConstants.disk` satisfy the conditions of the
admission at every seat, from the consumer's exponent and a depth of at least `3`. -/
theorem PairConstants.disk_seats_admissible (K₀ : PairConstants) (P : FramePages)
    (reg : Regime) {e η G : ℝ} {M : ℕ} {ξ : ℝ} (exponent : e ≤ reg.βmax)
    (depth : 3 ≤ reg.C) :
    ((K₀.disk reg ξ).seats P e η G M ξ).SeatAdmissible P reg :=
  PairConstants.seats_admissible (K₀.disk reg ξ) P reg exponent
    (by simpa [PairConstants.disk] using depth) le_rfl le_rfl

end M5

end SectionConjecture.LogBound.SeedEstimates
