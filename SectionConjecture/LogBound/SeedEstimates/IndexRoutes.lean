import SectionConjecture.LogBound.SeedEstimates.ChartCosts

/-!
# Keep the issued route when changing finite enumerations

Trmark 164–182 and trcal 114–189. The ordinary chart and its band
can use different instances on the same finite set. Carry the original
routes across that instance change, including each note at its marking.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Topology Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

section

variable (b : TensorBand) {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- A band reading using the native enumeration of the band. -/
def RouteAt {X : BandBlock b P} {Z : Type} (c : BandRoutes b X Z)
    (R : P.Y → P.Y → Prop) (f : Z → ℂ) (x : P.Y) : Prop := c.By R f x

variable [d : DecidableEq b.n] [h : Fintype b.n]
    {X : MarkedBlock P b.n} {Z : Type} (c : ShearRoutes X.gen Z)

/-- Read the original paths, names and integer matrix with the
enumerations of the band itself. -/
def onRoute : BandRoutes b (inBandBlock b X) Z := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact c

/-- The ordinary routes read the very same designated notes. -/
theorem onRoute_reads :
    HEq (onRoute b c) c ∧ routeDet b (onRoute b c) = c.mat.det.natAbs := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact ⟨HEq.rfl, rfl⟩

/-- Reuse the same runs at the same coordinates and starting mark. -/
theorem onRoute_by (R : P.Y → P.Y → Prop) (f : Z → ℂ) (x : P.Y) :
    RouteAt b (onRoute b c) R f x ↔ c.By R f x := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  rfl

/-- Pull the column estimate back to the names on the original chart. -/
theorem onRoute_columns (E : ArchChart X) (U : Set T) (M : ℝ)
    (hM : BandColumns b (inBandChart b E) (onRoute b c) U M) :
    ∀ y ∈ P.landing, P.base y ∈ U → ∀ i, FrameBound (E.B y) (E.F y) (X.gen.note (c.name i) y) M := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin h
  exact hM

end

variable {v : TourFormats} {Z : ∀ z, (Σ b, v.Tag z b) → Type}
    (c : ∀ z j, ShearRoutes (v.block z j).gen (Z z j))
    (plays : ∀ z j, ∃ N, (v.chart z j).Plays N)

/-- Install all ordinary tags using the actual route of each tag. -/
def Routes.ofCharts : v.Routes where
  labels := Z
  route z j := onRoute (v.cardBand z j.1) (c z j)
  plays := plays

/-- The determinant used for the uniform bound is the one from
the original list of vertices. -/
theorem Routes.ofCharts_det (z : v.Z) (j : Σ b, v.Tag z b) :
    routeDet (v.cardBand z j.1) ((Routes.ofCharts c plays).route z j) =
      (c z j).mat.det.natAbs :=
  (onRoute_reads (v.cardBand z j.1) (c z j)).2

/-- Use the measured band's column bound at the original designated
names. The region can be any one of the occupied bins. -/
theorem Routes.ofCharts_columns (m : Caps (Routes.ofCharts c plays))
    (z : v.Z) (j : Σ b, v.Tag z b) (A : Region)
    {name : v.ι z j.1 → (v.block z j).gen.Name} (names : (c z j).name = name) :
    ∀ y ∈ (v.P z j).landing, (v.P z j).base y ∈ m.U z j → ∀ i,
      FrameBound ((v.chart z j).B y) ((v.chart z j).F y)
        ((v.block z j).gen.note (name i) y) (m.M z j.1) := by
  subst name
  exact onRoute_columns (v.cardBand z j.1) (c z j) (v.chart z j) _ _ (m.columns z j A)

end SectionConjecture.LogBound.SeedEstimates.TourFormats
