import SectionConjecture.LogBound.TapDistances.Apartment
import SectionConjecture.LogBound.EndpointFlags.Reference
import SectionConjecture.LogBound.TapCoordinates.Hub

/-!
# The five rays of one marked endpoint

Sections 16 and 21, Lemma 21.5. Use precisely the ordered
registers and modes of the position. One character chart is
permitted at each cloud index and is fixed through all the levels.
-/

namespace SectionConjecture.LogBound.TapDistances

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}


open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type}

open EndpointFlags

open Schanuel.Circuit FlagTests TapCoordinates
variable [OperatorBounds] {β : ChargeScale ι} {F : DenseValueField}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (β.t i))
    {X : Type} [MetricSpace X]
    (a : Position b K C i h d (β.envₚ s p) X)
    (r : Flags.Registers) [Finite r.AB]
    (f : ι → AddChar (Register Z K) ℂ ≃ AddChar r.AB ℂ)

/-- For one chosen arc chart compare the actual annihilators
of the requested flag through the common cap. -/
def Agrees (j : Test) : Prop :=
  ∀ᶠ k in β.U, ∀ t : Fin (2 * (r.s + 4) + 1),
    TapCoordinates.Matches (f k)
      (((a.paths k).arc.registers (a.paths k).s (origin h d)).reference j t)
      (r.reference j t)

/-- The map to the receiving space before restricting to the five flags. -/
def placed (m u : ℝ) (t : RaySizes.Sites r.AB (2 * (r.s + 4))) : X :=
  image s p a.run.sweep.modes (hub f a.run) a.place m u t

omit [OperatorBounds] in
include a f in
/-- Tameness is inherited from the actual dyadic register. -/
theorem allowed (F : DenseValueField) :
    (β.frost F).fire.Allows (Nat.card r.AB) := by
  obtain ⟨j,_⟩ := (Filter.Eventually.of_forall (f := (β.U : Filter ι)) (fun _ => True.intro)).exists
  have he : Nat.card r.AB = Nat.card (Register Z K) := by
    let := Fintype.ofFinite r.AB
    let := Fintype.ofFinite (Register Z K)
    have g := Nat.card_congr (f j).symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      AddChar.card_eq, AddChar.card_eq] at g
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact g
  obtain ⟨n, hn⟩ := Alphabet.card (X := Register Z K)
  rw [he, hn]
  exact IntegralFrames.tame n (a.run.data j).final.odd

variable {m u v : ℝ}
    (l : Laced (PriceSystem.frost β F s p))
    (w : FlagTemplateLaws (PriceSystem.frost β F s p))
    (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hr : Tendsto (fun j => β.step j ^ 2 * Fintype.card (a.run.data j).positions.α)
      β.U (𝓝 v))

include l w hm hu hr

/-- The full profile identity, including the auxiliary doubled rays. -/
theorem geometry : RaySizes.Apartment (placed s p a r f m u) (v * u ^ 2 / 2) :=
  apartment s p _ _ _ l w hm hu hr (allowed s p a r f F) (balanced f a.run)

/-- The very same points are the tapped references of the
original calculation, with zero further shift. -/
theorem at_arc (j : Test) (hj : Agrees s p a r f j) :
    a.At j (placed s p a r f m u (RaySizes.levels (r.reference j) _))
      (window (β.envₚ s p) (2 * (r.s + 4)) m u β.step (step s p)) 0 := by
  obtain ⟨n, _, c, t, he, ht⟩ := RaySizes.adapted r j
  unfold Position.At Cloud.target
  rw [shift_zero, TapCoordinates.same (a := a.run) (β.envₚ s p) f m u β.step
    (step s p) (fun k => (a.paths k).arc) (fun k => (a.paths k).s)
    (fun _ => origin h d) j (r.reference j) hj]
  exact reference s p _ _ a.place l w hm hu hr (allowed s p a r f F) (balanced f a.run) he ht

end
end SectionConjecture.LogBound.TapDistances
