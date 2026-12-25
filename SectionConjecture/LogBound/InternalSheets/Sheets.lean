import SectionConjecture.LogBound.InternalSheets.Regular
import SectionConjecture.LogBound.Scored.Sheets

/-!
# Marked charts of window data give the scored sheets

Lemma 22.4 (`lem:fixed5`), proof of (a). On each marked chart, every index records a lift,
a marking over it and a window, and carries window data that vary holomorphically.
Continuation along a period permutes the whole finite list of indices, and the data at the
continued index are the continued data: "continuation of the marking gives the internal
program at the continued marking", by Section `sec:mark5`, Lemma 20.1(1) (`lem:frames`)
and Proposition `prop:cyclic`(b) of the addendum.

Lemma 20.1(1) changes a marking by label permutations, which conjugate the gates. Here
that change is a change of index, so the data are compared literally after reindexing.
The negative row contains no last gate (`Stack.Window.minus`), so the final changes of
marking don't enter. Equal leaf gates, projections and baseline scores give the same
negative row (`Agree.rows`). That is the transition condition `Scored.Sheets.perm`.
-/

open Filter Topology Set

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot Trace
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}

/-- Two window data with the same leaf gates at all occurrences, the same projections of
the fills and the same baseline scores. -/
structure Agree (T T' : Window B t A C) : Prop where
  gates : T.gates = T'.gates
  proj : T.P = T'.P
  floor : T.floor = T'.floor

namespace Agree

variable {T T' : Window B t A C} (h : Agree T T')
include h

theorem scores : T.scores = T'.scores := by
  funext j
  simp only [Window.scores, h.floor]

theorem minor : T.minor = T'.minor := by
  simp only [Window.minor, h.gates]

/-- The negative rows agree as matrices, with their scores. -/
theorem rows : T.internal.A = T'.internal.A := by
  rw [internal_A, internal_A, h.scores, h.minor, h.proj]

end Agree

variable {g : ℕ}

/-- Marked charts of window data for Lemma 22.4. On the chart about `a`, the index `i`
records one lift, one marking over it and one window, with data `W a i z` at the point
`z`. The data vary holomorphically on the chart. Moving by a period permutes the whole
list of indices, and the continued data agree with the data at the new index. -/
structure Charts (B : Bank X) (t : ℝ) (A C : Branch α) (ι : Type) (Λ : Trace.Basis g)
    (S : Set (Space g)) where
  V : S → Set (Space g)
  nhds : ∀ x : S, V x ∈ 𝓝 x.val
  sub : ∀ x, V x ⊆ S
  W : S → ι → Space g → Window B t A C
  regular : ∀ a i, Regular (W a i) (V a)
  perm : ∀ (a b : S) (x : Space g) (n : Fin (2 * g) → ℤ), x ∈ V a →
    x + period Λ n ∈ V b → ∃ e : Equiv.Perm ι, ∀ i,
      Agree (W a i x) (W b (e i) (x + period Λ n))

namespace Charts

variable {ι : Type} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- The scored sheets of the negative rows. -/
def sheets (T : Charts B t A C ι Λ S) :
    Sheets B (Window.Rows A C) (Window.Cols A C) ι Λ S where
  V := T.V
  nhds := T.nhds
  sub := T.sub
  F a i := family (T.W a i) (T.regular a i)
  perm a b x n hx hy := by
    obtain ⟨e, he⟩ := T.perm a b x n hx hy
    exact ⟨e, fun i => (he i).rows⟩

/-- Each row of the sheets is the negative row of the window data at that point. -/
@[simp]
theorem sheets_P (T : Charts B t A C ι Λ S) (a : S) (i : ι) (z : Space g) :
    ((T.sheets.F a i).P z) = (T.W a i z).internal :=
  rfl

end Charts

end
end SectionConjecture.LogBound.InternalSheets
