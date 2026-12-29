import SectionConjecture.LogBound.LegendreBlock.CMChartSchedule

/-!
# The reference and terminal readings on each installed tour

Trmark 194–220 and trcal 194–258. Specialize the common chart to
the actual interpolation functions of the lift. The columns are
fixed before the compatible embedding and the sampling phases.
The reference is on the same rows as the private-angle visit.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts.Markings

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds SurfaceMetric
open OAI.AlgebraicGeometry.ZilberPink Transport PeriodCalibration Grid Matrix
open Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock
open PlaneAnchor.PlaneChart.Cubic.IntegralCusp SeedEstimates
open SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet
open scoped Grid Alphabet

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {A : Type} [Finite A] {y : A → B.ring} {P : PuncturedLineData B.ring}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H : Holes P y} {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {ρ : ℝ}
    {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
    {m : ℕ} {ε : ℝ} {S : ChosenCM H σ cont a w}
    {b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2)}
    {r : (S.paths.routes.diagram b).OnCover s z σ}
    {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {Q : PuncturedLineData T} {Y : A → T} {M : BlockModel r p q P Q Y}
    {cm : M.HasCMHoles} {W : M.CMFibre cm} {D : S.Charts b r W ρ}
    {J : Type} {d : J → ℕ} (F : D.Markings d)

open MarkedCharts CuspRoute Filter

variable (χ : k →+* qbar) (j : J) (u : F.Tour j)

namespace Issue
open OAI.Analysis.Harmonic Schanuel
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux
open BoundaryCosts.Physical ShearCalibration DigitWindows
open MovingGates MovingGates.Vertical LegendreBlock.FibreChart
open scoped UpperHalfPlane Classical
variable {F j u} (a₀ : F.Issue j u) (x : B.Fibre)
local notation "bottomT" => (F.tower j).T a₀.low
local notation "topT" => (F.tower j).T a₀.n
local notation "red₀" => F.tower_reduces j a₀.pos a₀.le
local notation "tour₀" => a₀.run χ x
local notation "tab₀" =>
  u.table (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost
local notation "ord₀" => u.tour.order
local notation "notes₀" => routes (F.scalarDesign j x) u.tour.m
local notation "arch₀" => W.scalar.periodChart (d j) (F.block j).block

/-- The projected angle on an actual issued tour carries its
reference and both terminal coordinates, including their square.
Fix the integral translation before choosing the pitch or phase. -/
theorem readings (K₀ : Region) (size : K₀.len ≤ a₀.n)
    (Q₀ : Pool) (order : Q₀.e = a₀.e) (Δ' : Bool → ℝ)
    {N₀ d₀ : ℕ} (det : (notes₀).mat.det.natAbs ≤ N₀)
    (red : Reduces (fullBand (d j) K₀).n N₀ d₀) :
    ∃ col, Prescribed (b := fullBand (d j) K₀) (w := tour₀) (F.tower j) (tab₀)
      size W.placement (arch₀) (notes₀) (ord₀) Q₀ Δ' N₀ d₀ col ∧
    ∀ (ν : qbar →+* ℂ), ν.comp χ = σ →
    ∃ shift : GL (fullBand (d j) K₀).n ℤ_[2],
    ∀ {C δ R κ : ℝ}, FibreChart.Pitch ρ C δ R κ → (tour₀).Separated ν δ R →
    ∀ D₀ ≥ max (C/2) R, ∀ (Δ : Bool → ℝ),
    Δ false = C*κ/2 → Δ' false = Δ false →
    ∀ {e₀ proj : ℕ+}, e₀ = Q₀.e * proj →
    ∀ wet : ∀ (θ : Circle) i f,
        Absolute ν (Q₀.tint Δ' (pair 1 θ) ∘ cuspSlot) ((tour₀).fibre i f),
      Cleared wet κ D₀ ∧
      let rows := Rows.ofTable (w := tour₀)
        (sheetTable (b := fullBand (d j) K₀) (w := tour₀) (F.tower j)
          (tab₀) size (ord₀).pos col) (ord₀).inside
      ∀ {n₁ : ℕ} (φ : Phases n₁) (v : UnitAddTorus (Fin n₁)),
        let θ := BoundaryCosts.angles φ.u' φ.j' (v, φ.θ) false
        let ψ := φ.descend proj
        let θ' := BoundaryCosts.angles ψ.u' ψ.j' (v, φ.θ) false
        let s₀ := (D.chart x).atLog (logAt (samplePhase e₀ Δ θ))
        Nonempty (ChartVisit (b := fullBand (d j) K₀) (w := tour₀) (F := F.tower j)
          (level := tab₀) (p := W.placement) wet (arch₀) size (notes₀) (ord₀)
          col d₀ s₀ shift θ') ∧
        Nonempty ((tour₀).Rim Q₀ Δ' ν rows.ρ rows.shear d₀) ∧
        ∀ i, i = 0 ∨ i = Fin.last (tour₀).r.n →
          let value := markedAt wet θ' i (Jet.coord (tour₀).S.C (tour₀).M.F)
          value = W.lines.z s₀.atMark ∧
          coord (W.scalar.f.lift (W.placement.mark s₀.atMark)) ^ 2 = -(value ^ 2) := by
  have st := u.issued_stops (bottomT) χ x (topT) (red₀)
    a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost
  have cusp := u.table_cusp (bottomT) χ x (topT) (red₀)
    a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost
  have holes := u.table_holes (bottomT) χ x (topT) (red₀)
    a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost
  obtain ⟨col, pick, visit⟩ := F.issued j K₀ (v := tour₀) (n₀ := a₀.n) (tab₀) st cusp size holes
    (notes₀) (ord₀) Q₀ order Δ' N₀ d₀
  refine ⟨col, pick, ?_⟩
  intro ν hν
  have base := u.table_base (bottomT) χ x (topT) (red₀)
    a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost hν
  have centres := u.issued_middle (bottomT) χ x (topT) (red₀)
    a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost hν
  refine ⟨(F.frame j K₀ (v := tour₀) (n₀ := a₀.n) (tab₀) st cusp x ν base).shift, ?_⟩
  intro C δ R κ pitch sep D₀ large Δ depth eq e₀ proj share wet
  obtain ⟨clear, visits⟩ := visit x ν base pitch sep D₀ large Δ depth eq share wet
    (u.values x) (D.atAux x).mark (u.base x) (u.sings x) (u.start x) centres det red
  refine ⟨clear, ?_⟩
  intro rows n₁ φ v θ ψ θ' s₀
  obtain ⟨⟨hit⟩, atEnds⟩ := visits φ v
  exact ⟨⟨hit⟩, hit.rim st order clear, atEnds⟩

end Issue
end SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts.Markings
end
