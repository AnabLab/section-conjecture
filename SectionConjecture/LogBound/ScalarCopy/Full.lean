import SectionConjecture.LogBound.ScalarCopy.Pair

/-!
# Measurements given only the first list of columns

Sections 14–17. At each entry of the weighted ensemble the
grid, exponent, markers and flags belong to the full register.
The scalar sublist and its inclusion follow from this data.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

open PadCalculus Availability Active
namespace Labels

variable [M : World] [Arith M] [BandRules M]
variable [Finite (columns I).E] [Finite (columns J).E]
variable {u : ℕ → ℕ} {i : ★ ℕ} {c : ℕ}

/-- One grid and its data before copying the shared coordinates.
The cost bound may include both the moving and scalar parts. -/
structure Full (p : Labels f I J) (u : ℕ → ℕ) (i : ★ ℕ) (c : ℕ) where
  a : ★ Arena
  m : GridSystem (Active.value u i) a c
  β : ★ ℝ
  generic : m.Generic β
  P : ℕ
  v : (columns I).E ⊕ (columns J).E → ℝ
  Y : Case ((columns I).E ⊕ (columns J).E)
  markers : Markers (Active.value u i) Y v
  costs : Y.Costs (Active.value u i) P
  valid : Valid (Active.value u i) (p.band i)

namespace Full

variable {p : Labels f I J} (l : p.Full u i c)

/-- The induced scalar case of the full list. -/
def X : Case (columns J).E :=
  (sublist l.markers l.costs).choose

/-- Both flags, the marker weights, the cost bounds and the actual
diagonal entries have been retained. -/
theorem copied : Shared l.X l.Y ∧ Markers (Active.value u i) l.X (l.v ∘ Sum.inr) ∧
    l.X.Costs (Active.value u i) l.P ∧
    l.X.D.val = l.Y.D.val.submatrix Sum.inr Sum.inr :=
  (sublist l.markers l.costs).choose_spec

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

/-- A paired measurement for all probes. -/
def point : Two A B u i := p.two l.m l.generic l.X l.Y

/-- Lemma 17.3 before imposing any of the later conditions. -/
theorem arrow (e : p.Commutes i) : Arr (twiceMap f i) l.point.Y l.point.X :=
  p.arrow l.m l.generic e l.valid l.copied.2.1 l.markers
    l.copied.2.2.1.good l.costs.good l.copied.1

end Full
end Labels

end
end SectionConjecture.LogBound.ScalarCopy
