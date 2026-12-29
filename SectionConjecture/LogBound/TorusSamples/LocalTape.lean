import SectionConjecture.LogBound.RationalRows.ChartRows
import SectionConjecture.LogBound.TorusSamples.FixedField
import SectionConjecture.LogBound.TorusSamples.LocalRows
import SectionConjecture.LogBound.TorusSamples.SelectedTape

/-!
# The scalar tape at the genuine local division

Trperiod 815–935. The local value to be interpolated is the
prescribed scalar tuple on the torus model. The equations used
in the tape are the actual ordered list of the model.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open RationalJets
open scoped Classical

open Coding GroundRows OutputJets Components
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open OAI.NumberTheory.Transcendence SmallColumns PeriodBounds MovingGates.Radial
open TorusCharts Counterexample.Original.Charts


variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {V : TorusCharts.Values l.T τ}
  {P : V.Presentation u} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  (hv : V.Fits B₀) (hw : Nested A₀ B₀) (b₀ : LocalData A₀ z I s)
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) {R : ℕ}
  {φ : F →+* qbar} {ξ : qbar →+* PadicAlgCl p}
  (U : Ground.Rule φ (localPlace ξ) ⟨p, Fact.out⟩ (2 * R - 1))
  (q : Pair (Reserved.points (Slots σ ρ f.π.a) τ) ⟨p, Fact.out⟩ U.t R)
  (polys : Polynomials (Reserved.points (Slots σ ρ f.π.a) τ) q.β R)

/-- Only the chart expansion at the actual scaled parameters is required.
The ordinary point equations follow from the local division law. -/
theorem local_tape (hξ : ξ.comp φ = (algebraMap k (PadicAlgCl p)).comp ι)
    (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (A₁ : RationalRows.Extra (P.slots ρ f.π.a))
    (hι : (↑(K ⊔ A₁.ground.field) : Set k) ⊆ Set.range ι) (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {a : ℕ} (ha : 0 < a) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (J : Type) [Fintype J] (c₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ (A : Ground.Chart φ (Slots σ ρ f.π.a ⊕ τ) J a B M)
        (Y : J → Ground.Small φ (localPlace ξ) U.t (2 * R - 1)),
      U.Values (RationalRows.weight Complexity.lie) c₀ A Y
        (completion k p ∘ input hv hw b₀ (r.level i)) →
      SmallColumns.Realized ι q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor a r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled ha) (r.level i) R)
        (U.arc (RationalRows.weight Complexity.lie) c₀ A Y) := by
  have hr := RationalRows.chart_rows_over H A₁ hι
  obtain ⟨C, hC, ht⟩ := selected_tape ι U q polys r L hr he W d hR sel v anchor ha hB hM J c₀
  have hψ : (localPlace ξ).cHom.comp φ = (algebraMap k ℂ_[p]).comp ι :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp hξ
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht] with i hi
  intro A Y hY
  exact hi A Y _ hY (reserved_eval hv hw b₀ (L.scaled ha) ι hψ (r.level i) R)

end
end SectionConjecture.LogBound.TorusSamples
