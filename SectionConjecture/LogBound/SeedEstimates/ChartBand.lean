import SectionConjecture.LogBound.SeedEstimates.ChartStart

/-!
# The chart used at the initial stop after passing to band coordinates

Trcal 114–189. Change the finite enumerations of the block and chart
together with the enumeration of the selected flag. The marking, its
coordinate, and the base neighbourhood stay unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport SurfaceMetric
open DiagramBounds FourierGates VolumeComparison Schanuel Presentation CAT Circuit
open Seating Arena SeedCompilation

variable (b : TensorBand) {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- The two enumerations are now the ones in the band itself. -/
abbrev BandBlock (P : MarkedLines T) := MarkedBlock P b.n
abbrev BandChart (X : BandBlock b P) := ArchChart X

/-- Read a point and flag with the enumerations of the band. -/
def StartAt {X : BandBlock b P} (E : BandChart b X) (x : Smooth b.n) (y : P.Y) : Prop :=
  x.B = E.B y ∧ x.F = E.F y

/-- Plays at the chosen threshold with the band enumerations. -/
abbrev PlaysBand {X : BandBlock b P} (E : BandChart b X) (N : ℕ) : Prop := E.Plays N

section

variable [d : DecidableEq b.n] [h : Fintype b.n]

def inBandBlock (X : MarkedBlock P b.n) : BandBlock b P := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact X

def inBandChart {X : MarkedBlock P b.n} (E : ArchChart X) : BandChart b (inBandBlock b X) := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact E

theorem inBandChart_start {X : MarkedBlock P b.n} (E : ArchChart X)
    (x : Smooth b.n) (y : P.Y)
    (eq : StartAt b (inBandChart b E) (inBand b x) y) :
    x.B = E.B y ∧ x.F = E.F y := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact eq

theorem inBandChart_plays {X : MarkedBlock P b.n} (E : ArchChart X)
    {N : ℕ} (hE : E.Plays N) : PlaysBand b (inBandChart b E) N := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact hE

end

open scoped Grid

variable {B : Type} {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n) (z : B × Fin n)

/-- A test in band coordinates gives the original chart occurrence
required by the grid, with its actual open line, point and flag. -/
theorem chartStart_at_band (x : Smooth (ι z.1)) (l : Tag z.1)
    (y : (P ⟨z.1, l⟩).Y) (mem : (P ⟨z.1, l⟩).base y ∈ V ⟨z.1, l⟩)
    (eq : StartAt (band ι p z) (inBandChart (band ι p z) (E ⟨z.1, l⟩))
      (inBand (band ι p z) x) y) :
    ChartStart E V z.1 x ((P ⟨z.1, l⟩).U ((P ⟨z.1, l⟩).base y)) ((P ⟨z.1, l⟩).z y) :=
  ⟨l, y, mem, rfl, rfl, inBandChart_start (band ι p z) _ x y eq⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
