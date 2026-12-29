import SectionConjecture.LogBound.Coding.FirstChange
import SectionConjecture.LogBound.RegisterMatch.Parameters
import SectionConjecture.LogBound.FinalReturns.Weights

/-!
# The first tape for the marked receiver

The table in `manuscript/trrank.tex` lines 66–83 has P and I on A alone
and C, X, N on both lists. Each duplicated column uses one digit encoding.
The first correction (Section 18, `manuscript/pocode.tex` lines 85–117 and
222–230) is confined to N. We use the shared encoder with its auxiliary
shutter v fixed at 1. Only w moves.

`TapeInput` takes the unencoded rational inputs and bounds. Its `q`, `w`,
`r`, `hq`, `hw`, `hi` and `hd` supply the tape arguments of `LeafRows.receive`.
-/

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel
open Encoding EncodingParameters Polylogarithm MvPolynomial
open FinalReturns RegisterMatch Coding

/-- Indices of the shared columns. The constant C is the `none` entry. -/
abbrev SharedColumn (z : Parameters) (I : Type) :=
  z.equations.α ⊕ I ⊕ Option z.inputs.α

/-- The two encoders have common order, cutoff and multiplier. -/
def encoder (z : Parameters) (k a : ℝ) (extra : Bool) : EncodingParameters :=
  ⟨k, a, extra, z.R, z.R⟩

/-- Data before digit encoding. The moving shutter is distinct from the torus
coordinates selected for the polynomial inputs. -/
structure TapeInput (z : Parameters) (I : Type) (n : ℕ) where
  coord : ThetaLimit n ↪ z.q.α
  selected : ∀ j, ∃ x, coord (.x x) = z.sel j
  k : ℝ
  a : ℝ
  D : ℕ
  shared : SharedColumn z I → MvPolynomial (Key n) ℚ
  constant : shared (.inr (.inr none)) = 1
  arc : z.inputs.α → MvPolynomial (Key n) ℚ
  bounds : ∀ j, (encoder z k a false).AdmissibleJetPolynomial D (shared j)
  extra : ∀ j, FirstBounds (encoder z k a true) D (arc j)

namespace TapeInput

variable {z : Parameters} {I : Type} {n : ℕ} (T : TapeInput z I n)

/-- One transmission per shared column, used identically on both copies. -/
def fixed (j : SharedColumn z I) : IntegerEncodingPolynomial n :=
  (T.bounds j).transmit.choose

/-- The shared inputs retain the encoder's coefficient bounds and response. -/
theorem fixed_spec (j : SharedColumn z I) :
    (encoder z T.k T.a false).RealizesTruncatedResponse T.D (T.shared j) (T.fixed j) :=
  (T.bounds j).transmit.choose_spec

/-- Cleared numerator of the truncated arc series. -/
def numerator (j : z.inputs.α) : MvPolynomial (Key n) ℤ :=
  (T.extra j).cleared.choose

/-- The actual (swA) seed, including the common multiplier. -/
def seed (j : z.inputs.α) : IntegerEncodingPolynomial n :=
  firstSeed (encoder z T.k T.a true) T.D (T.numerator j)

private theorem transmit (j : z.inputs.α) :
    ∃ r, (encoder z T.k T.a true).Encodes ((encoder z T.k T.a true).bill n) (T.seed j) r ∧
      (encoder z T.k T.a true).RealizesTruncatedResponse T.D (T.arc j) r :=
  first_transmit (T.extra j).toFunded rfl (T.extra j).cleared.choose_spec
    ((T.extra j).ready rfl (T.extra j).cleared.choose_spec)

/-- One transmission per arc input. -/
def change (j : z.inputs.α) : IntegerEncodingPolynomial n := (T.transmit j).choose

/-- The moving tape realizes the whole seed along the motion, and in particular
gives zero and the truncated arc input at the respective endpoints. -/
theorem change_spec (j : z.inputs.α) :
    (encoder z T.k T.a true).Encodes ((encoder z T.k T.a true).bill n) (T.seed j) (T.change j) ∧
      (encoder z T.k T.a true).RealizesTruncatedResponse T.D (T.arc j) (T.change j) :=
  (T.transmit j).choose_spec

/-- Moving coordinate in the actual layout. -/
def i : z.model.Q := T.coord .w

/-- Reindex a shared operation into the layout. -/
def column (j : SharedColumn z I) : MonomialWeights z.model.Q := rename T.coord (T.fixed j)

/-- Digit compression leaves every shared column independent of w₀. -/
theorem independent (j : SharedColumn z I) : Independent T.i (T.column j) := by
  intro m hm
  apply coeff_rename_eq_zero
  rintro u rfl
  by_contra hu
  apply hm
  rw [i, Finsupp.mapDomain_apply_of_injective T.coord.injective]
  exact ((T.fixed_spec j).pass u (mem_support_iff.mpr hu)).ok.independent

/-- Scalar part of the common table, with A labelled false and B labelled true. -/
def q (o : z.model.O) : z.model.S → MonomialWeights z.model.Q
  | .inl j => if o then 0 else T.column (.inl j)
  | .inr (b, row) => if b = o then
      match row with
      | .inl _ => T.column (.inr (.inr none))
      | .inr (.inl j) => T.column (.inr (.inr (some j)))
      | .inr (.inr _) => 0
    else 0

/-- The polynomial inputs belong to A alone. -/
def w (o : z.model.O) (j : I) : MonomialWeights z.model.Q :=
  if o then 0 else T.column (.inr (.inl j))

/-- Same first correction on both copies of N. -/
def r (j : z.inputs.α) : MonomialWeights z.model.Q := rename T.coord (T.change j)

private theorem independent_zero : Independent T.i 0 := by
  intro m _
  simp

/-- Shared scalars are stationary, including in the duplicated rows. -/
theorem hq : ∀ o j, Independent T.i (T.q o j) := by
  rintro o (j | ⟨b, _ | j | j⟩) <;> simp only [q] <;> split <;>
    first | exact T.independent_zero | exact T.independent _

/-- Polynomial weights are stationary too. -/
theorem hw (o : z.model.O) (j : I) : Independent T.i (T.w o j) := by
  unfold w
  split
  · exact T.independent_zero
  · exact T.independent _

/-- The selected logarithms omit the moving coordinate. -/
theorem hi (j : z.model.Y) : z.model.sel j ≠ T.i := by
  obtain ⟨x, hx⟩ := T.selected j
  exact fun h => by cases T.coord.injective (hx.trans h)

/-- The actual output degree of `Parameters.layout` accommodates each Taylor column. -/
theorem hd (z : Parameters) : z.model.D - 1 ≤ 2 * z.R - 2 := by
  change z.R - 1 ≤ 2 * z.R - 2
  have := z.large
  omega

/-- Every added monomial still has positive w₀ degree after digit encoding. -/
theorem active (j : z.inputs.α) (m : z.model.Q →₀ ℕ) (hm : m ∈ (T.r j).support) :
    0 < m T.i := by
  rw [r, support_rename_of_injective T.coord.injective] at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  rw [i, Finsupp.mapDomain_apply_of_injective T.coord.injective]
  exact ((T.change_spec j).2.pass u hu).ok.active

variable [Fintype I] [DecidableEq I]

/-- The code for the first step in the actual layout. -/
abbrev code : (z.layout I).shape.Code := tape (z.layout I) T.q T.w T.r

/-- Read the equation slots of the table. Only A has the original equations. -/
theorem equation (o : Bool) (j : z.equations.α) :
    T.code o (.inl (.inl j)) = if o then 0 else T.column (.inl j) := by
  change T.q o (.inl j) + 0 = _
  rw [add_zero]
  rfl

/-- Read C, X and N at once. Both outputs see the same three families and each
sees zero on the other side. N receives precisely the (swA) correction. -/
theorem row (o b : Bool) (u : Row (z.systems I)) :
    T.code o (.inl (.inr (b, u))) =
      if b = o then
        Sum.elim (fun _ => T.column (.inr (.inr none)))
          (Sum.elim (fun j => T.column (.inr (.inr (some j)))) T.r) u
      else 0 := by
  change T.q o (.inr (b, u)) + correction (z.layout I) T.r o (.inr (b, u)) = _
  rcases u with _ | j | j <;> by_cases h : b = o <;>
    simp [correction, Parameters.layout, q, h]

/-- Read the polynomial slots. As for the equations, they occur on A alone. -/
theorem polynomial (o : Bool) (j : I) :
    T.code o (.inr (PolynomialCopies.axis z.model.d j)) =
      if o then 0 else T.column (.inr (.inl j)) :=
  PolynomialCopies.polynomial z.model (z.layout I).positive (z.layout I).anchor
    (T.q + correction (z.layout I) T.r) T.w o j

end TapeInput

end
end SectionConjecture.LogBound.MarkedWindows
