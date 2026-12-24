import SectionConjecture.LogBound.PhysicalWindows.Sample
import SectionConjecture.LogBound.TapWindows.Match

/-!
# The reference operand on the very same present

Lemma 22.1 and equation (21.4). At each test the tapped
reference in a marked position is the scan of a fixed repeated
reference. The base site is zero as it is in the reading table.
-/

namespace SectionConjecture.LogBound.PhysicalWindows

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

variable {ι : Type} (a : Cloud b K C i ι) (m : ι → ℕ)
    [∀ j, NeZero (m j)]

open Schanuel.Circuit SmallSpaces
variable [OperatorBounds] {β : ChargeScale ι} (s : ι → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j))

local notation "W" => β.envₚ s p

open ValuedAction FlagReceivers
open ValuedScan (scan)

variable {a s p} {P : ℕ} [NeZero P]
    {X : Type} [PseudoMetricSpace X]
    (v : ∀ j, Paths (a.data j) h d) (hc : OrderedBounds.Fits (β.envₚ s p) a.cost)
    (x : ValuedOriginComponent (β.envₚ s p) ((belt P m).prod (active a)))
    (f : Fin P → (family a m).space (β.envₚ s p) ≃ᵢ X)

variable (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))

/-- The common tap for the four common readings, and the
terminal tap for H. -/
def flag : Taps.Family W a.labels :=
  if j = .H then Cloud.target v j δ else Cloud.source v j δ

omit [OperatorBounds] in
/-- The base used in the five readings. -/
theorem base (hδ : ∀ k, (δ.schedule k).base = 0) (k : ι) :
    ((flag v j δ).flag k).base = 0 := by
  unfold flag
  split <;> exact hδ k

omit [OperatorBounds] in
/-- Every required quotient test ignores the retained frequency.
At zero the whole frequency register is recovered separately. -/
theorem levels (k : ι) (t : ℝ) (u w : ((rack m).prod (active a)) k) :
    TapWindows.tests ((flag v j δ).flag k) t u.2.1 w.2.1 ↔
      TapWindows.tests ((flag (paths m v) j δ).flag k) t
        ((order a m k).symm u).1 ((order a m k).symm w).1 := by
  unfold flag
  split <;> rfl

/-- The prescribed full-array reference, before the window is chosen. -/
def repeated (P : ℕ) [NeZero P] :=
  TapWindows.array (belt P m) (TapWindows.point (flag v j δ) a.sweep.modes)

/-- The second operand of the marked pair, computed in the very
same ordering as the scanned first operand. -/
theorem second (hδ : ∀ k, (δ.schedule k).base = 0)
    (y : ValuedOriginComponent W ((belt P m).prod (active a)))
    (hy : y.val = ValuedCenter.center (repeated m v j δ P).rep.lat)
    (k : Fin P) (ht : TapPrices.Here (tap (sample m v hc x f k) j δ)) :
    place a m s p (TapPrices.realize (tap (sample m v hc x f k) j δ)) = scan k y := by
  exact TapWindows.match_scan s p m (flag v j δ) (flag (paths m v) j δ)
    (order a m) (base v j δ hδ) (base (paths m v) j δ hδ)
    (levels m v j δ) _ ht.realized y hy k

end
end SectionConjecture.LogBound.PhysicalWindows
