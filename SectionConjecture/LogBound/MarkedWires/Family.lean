import SectionConjecture.LogBound.MarkedWires.Raw

/-!
# Two labelled registers on the arithmetic sequence

Sections 16 and 19. Fix the format and width before choosing a time or tolerance.
-/

namespace SectionConjecture.LogBound.MarkedWires

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

variable {S : Shape} {K : Region}

/-- All the central maps and bands, indexed by the original
integer labels, including those outside the chosen sequence. -/
structure Family (S : Shape) (h d : ℕ) where
  band : ℕ → Region
  view : ∀ k, Central S (band k) h d

namespace Family

variable (a : Family S h d) (s : ℕ) (w : ℕ → ℕ)

/-- The list of coefficients at every raw index. -/
def data (k : ℕ) := (a.view k).coefficients

/-- The common registers used before translating to any request. -/
def diagram : Diagram h d := Coefficients.diagram a.data s

/-- The two lists share exactly the suffix of scalar coordinates.
The same band is used on all columns. -/
def labels : ScalarCopy.Labels (fun i => ((a.diagram s).r (w i)).f) S.extra S.shared where
  region i := a.band (w i)
  left i := S.longLabels (a.band (w i))
  right i := S.shortLabels (a.band (w i))
  include_eq i y := by
    exact (congrArg (S.longLabels (a.band (w i)))
      ((a.view (w i)).scalar s (origin h d) y)).trans (S.include_eq _ y)

/-- The full first list has order a power of two. -/
theorem first (k : ℕ) : Alphabet ((a.diagram s).A k) := by
  change Alphabet (S.long (a.band k))
  infer_instance

/-- The second list has order a power of two. -/
theorem second (k : ℕ) : Alphabet ((a.diagram s).B k) := by
  change Alphabet (S.short (a.band k))
  infer_instance

/-- Use the actual same numbers of columns and the same number
of digit intervals at the common and arc centres. -/
def wires (b ε : ℝ) (c : Family S h d) :
    Wires ⟨S.format b, S.format b⟩ ε h d w where
  P := a.data
  a := (c.diagram ((S.format b).levels ε)).r
  mainA := a.first _
  mainB := a.second _
  arcA := c.first _
  arcB := c.second _
  b := a.labels _ w
  e := c.labels _ w

/-- Both fits use the original bands. Neither estimate
depends on which request is assembled in the diagram. -/
theorem fits {b : ℝ} (ε : ℝ) (c : Family S h d) {u : ℕ → ℕ} {l : Filter ℕ}
    (ha : ScalarCopy.Fits (a.band ∘ w) u l b)
    (hc : ScalarCopy.Fits (c.band ∘ w) u l b) :
    (a.wires w b ε c).Fits u l := ⟨ha, hc⟩

end Family

end
end SectionConjecture.LogBound.MarkedWires
