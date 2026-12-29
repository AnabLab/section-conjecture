import SectionConjecture.LogBound.LegendreBlock.CMChartRun
import SectionConjecture.LogBound.LegendreBlock.CMChartTourColumns
import SectionConjecture.LogBound.LegendreBlock.CMChartFrameTemplates

/-!
# Issue the scalar tours and clear them at every embedding

Trmark 187–220 and trcal 194–258. Use the very towers that provide
the scalar columns. The level and order may vary with the power.
The fixed signed excursions suffice to rule out collisions at all
embeddings before choosing the private phases.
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

/-- The given frame tower itself reduces to any of its positive
lower levels, with a 2-group kernel. -/
theorem tower_reduces (j : J) {b₀ b₁ : ℕ} (pos : 1 ≤ b₀) (le : b₀ ≤ b₁) :
    PuiseuxBounds.Reduces 2 ((F.tower j).T b₁) ((F.tower j).T b₀) :=
  ⟨LevelTorsors.reduce le, LevelTorsors.reduce_surjective le,
    LevelTorsors.isPGroup_ker_reduce pos le, ⟨(F.tower j).lower le⟩⟩

variable (χ : k →+* qbar) (j : J) (u : F.Tour j)

local notation "deckAt" => fun m : ℕ => GL (Fin (2 * d j + 1)) (ZMod (2 ^ m))

/-- Input to the marked route. The sheets are assigned to vertices,
so returning to a vertex will use exactly the original sheet. -/
structure Issue where
  low : ℕ
  n : ℕ
  pos : 1 ≤ low
  le : low ≤ n
  e : ℕ+
  dvd : Nat.card ((deckAt) n) ∣ e.val
  sheets : B.Fibre → Vertex (Fin (2 * d j + 1)) u.tour.m → (deckAt) n
  shear : (deckAt) n → Equiv.Perm Unit
  cost : ℕ

namespace Issue

variable {F j u} (a₀ : F.Issue j u)
local notation "bottomT" => (F.tower j).T a₀.low
local notation "topT" => (F.tower j).T a₀.n
local notation "red₀" => F.tower_reduces j a₀.pos a₀.le

/-- The algebraic tour at the indicated lift. -/
def run (x : B.Fibre) : CuspRoute Unit :=
  u.issued (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost

/-- One compatible embedding is enough for the noncollision tests.
The lifting uses the existing marking system on the common chart. -/
theorem template (x : B.Fibre) (temp : Therm) (bound : ℝ) (weight : ℕ) :
    ∃ h : Template, h.tour = a₀.run χ x ∧ h.temp = temp ∧ h.frame = bound ∧
      h.weight = weight := by
  obtain ⟨ν, hν⟩ := exists_embedding_comp k χ σ
  exact template_of_song (π := M.cmPoint) (B := (F.block j).block)
    (w := a₀.run χ x) (σ := ν) (t := x)
    W.placement M.holes.cusp D.punctured
    (u.issued_stops (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost)
    (u.table (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost)
    (u.table_base (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost hν)
    (u.table_cusp (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost)
    (u.table_holes (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost)
    (routes (F.scalarDesign j x) u.tour.m) u.tour.order (u.values x) (D.atAux x).mark
    (u.base x) (u.sings x) (u.start x)
    (u.issued_middle (bottomT) χ x (topT) (red₀) a₀.e a₀.dvd (a₀.sheets x) a₀.shear a₀.cost hν)
    temp bound weight

end Issue

/-- Use all lifts and every requested power. The gap and the pitch
threshold are independent of both the embedding and the sampling phase. -/
theorem clear_tours [Finite J] (tours : ∀ j, F.Tour j) (v : ∀ j, F.Issue j (tours j))
    {C₀ : ℝ} (hρ : 0 < ρ) (hC : 0 < C₀) (temp : J → Therm) :
    ∃ R ≥ (1 : ℝ), ∃ δ > (0 : ℝ),
      (∀ j x, ((v j).run χ x).Stops ∧
        ∀ ν : qbar →+* ℂ, ((v j).run χ x).Separated ν δ R) ∧
      ∀ᶠ r : ℝ in atTop, FibreChart.Pitch ρ C₀ δ R r := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  let visits (i : J × B.Fibre) := (v i.1).run χ i.2
  have chosen (i : J × B.Fibre) : ∃ h : Template, h.tour = visits i := by
    obtain ⟨h, eq, -⟩ := (v i.1).template χ i.2 (temp i.1) 1 1
    exact ⟨h, eq⟩
  obtain ⟨R, hR, δ, hδ, sep, pitch⟩ := scheduled_pitch visits chosen hρ hC
  exact ⟨R, hR, δ, hδ, fun j x => sep (j, x), pitch⟩

end SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts.Markings
end
