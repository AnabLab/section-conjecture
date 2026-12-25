import SectionConjecture.LogBound.TapCoordinates.Fibres
import SectionConjecture.LogBound.TapCoordinates.Fixed
import SectionConjecture.LogBound.TapCoordinates.Schedule

/-!
# The exact tap coordinates on a family of receiving registers

Sections 16 and 21 (`lem:fixD`). The same readout on the
arc, including the redundant modes of its two ordered products,
can be used on the independent coordinates of every adapted chart.
-/

namespace SectionConjecture.LogBound.TapCoordinates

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
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

open EndpointFlags
variable {a : Cloud b K C i ι} [Finite A]
    (f : ι → AddChar (Register Z K) ℂ ≃ AddChar A ℂ)
    (m u : ℝ) {cap : ℕ}


/-- The actual readout, expressed in a fixed chart on the arc.
The chart may change with the marking. -/
def hub (a : Cloud b K C i ι) (k : ι) (x : a.labels k) :
    Labels A (a.data k).positions.α :=
  fun j => f k ((a.data k).indices.read x j)

omit [Finite A] in
/-- The hub has exactly uniform fibres, including all earlier
Taylor modes on either path. -/
theorem balanced (a : Cloud b K C i ι) (k : ι) :
    ∃ (B : Type) (p : a.labels k ≃ Labels A (a.data k).positions.α × B),
      ∀ x, (p x).1 = hub f a k x :=
  ⟨_, (fibres (a.data k).indices).trans
    ((Equiv.piCongrRight (fun _ => f k)).prodCongr (Equiv.refl _)), fun _ => rfl⟩

variable [ValuedLatticeLaws] (W) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ W.eps i)

/-- Equality of the two unshifted lattices. A single naming
of the replica labels is used at every temperature. -/
theorem same (r : ι → Central Z.shape K h d) (s : ι → ℕ)
    (ν : ι → Request h d) (j : Test) (D : Chain A)
    (hD : ∀ᶠ k in W.U, ∀ l : Fin (cap+1),
      Matches (f k) (((r k).registers (s k) (ν k)).reference j l) (D l)) :
    ((a.flag r s ν j (window W cap m u z hz)).tapped a.sweep.modes).lat =
      ((family W m u z hz (hub f a) (RaySizes.levels D cap)).tapped a.sweep.modes).lat := by
  apply identical
  filter_upwards [hD] with k hk
  let : Nonempty (a.labels k) := (a.data k).live
  exact restrictions (X := a.labels k) (a.data k).indices.read (f k)
    (((r k).registers (s k) (ν k)).reference j) D 0 _ hk

end
end SectionConjecture.LogBound.TapCoordinates
