import SectionConjecture.LogBound.EndpointFlags.Modes

/-!
# One endpoint reading

Sections 18 and 21 (`lem:fixD`). Read both lists via the
given ordering of the previous Taylor modes. The same readout
is used for the shared change and every remaining return.
-/

namespace SectionConjecture.LogBound.EndpointFlags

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

namespace Modes
variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}
    {t : Run b.shape (2 ^ K.len)} (e : Modes (K := K) b J t)

/-- The complete character on the original register, ignoring
only the Taylor indices. -/
def read (x : t.labels) : Labels (Register Z K) J :=
  b.read (e.split x).2.1 (e.split x).2.2

/-- Repeat the moving transition with the scalar and mode
coordinates held fixed. -/
def move (M : AddAut (Columns Z.moving.α K)) : Equiv.Perm t.labels :=
  e.split.trans (((Equiv.refl _).prodCongr
    ((labels M J).prodCongr (Equiv.refl _))).trans e.split.symm)

/-- The permutation at the end of the common steps. -/
def bridge (a c : TorusActions.Endpoint (2 ^ K.len) y)
    (M : AddAut (Columns Z.moving.α K)) : Equiv.Perm t.labels :=
  e.move M * t.act (between a c)

/-- Calculate the readout of the changed input. -/
theorem changed (a c : TorusActions.Endpoint (2 ^ K.len) y)
    (M : AddAut (Columns Z.moving.α K)) (x : t.labels) :
    e.read (e.bridge a c M x) = labels (b.change a c M) J (e.read x) := by
  rw [read, bridge, Equiv.Perm.mul_apply, move, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, e.action]
  change b.read (labels M J (e.split x).2.1)
    (TorusCovariance.dual J b.shape (2 ^ K.len) (between a c) (e.split x).2.2) = _
  apply b.transport a c M
  intro j u
  have h := TorusCovariance.pairing J (between (s := b.shape) a c) (e.split x).2.2 j u
  rw [between, TorusCovariance.column] at h
  exact h

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
