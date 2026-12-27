import SectionConjecture.LogBound.TorusSamples.ScaledParameters
import SectionConjecture.LogBound.MovingGates.DeepTail

/-!
# Scalar tape and correction estimate from the same local expansion

Trperiod 779–941. All coefficients and the coding basis are fixed
before the multiple. Evaluate the chart at the original scaled
slots. Use the very same series for the tape and for the quadratic
truncation on the marked sheet.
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
  {K₀ : IntermediateField ℚ k} {R : ℕ}
  (Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R)

attribute [local instance] FixedField.number

/-- The size and valuation estimates and the two encodings hold on
one tail for every admissible choice of the local parameters. -/
theorem ArcInput.tape (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (E₀ : RationalRows.Extra (P.slots ρ f.π.a)) (hK : K ⊔ E₀.ground.field ≤ K₀)
    (he : α.exponent ≤ C₁) (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {a : ℕ} (ha : 0 < a) {B M ε : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hε : ε < 1)
    {J : Type} [Fintype J] (ν : J → σ) (c₀ m₀ : ℕ)
    (A : Ground.Expansion Q.ground.φ
      (RationalRows.weight (Complexity.lie : Slots σ ρ f.π.a → ℕ) (τ := τ)) J a B M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ Y, Q.Targets b₀ (r.level i) ν c₀ m₀ Y →
      A.Evaluates ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom)
        (fun j => differenceAt b₀ (r.level i) ν j / m₀)
        (completion k p ∘ input hv hw b₀ (r.level i)) →
      let X := Q.rule.arc (RationalRows.weight Complexity.lie) c₀ A.chart Y
      SmallColumns.Realized Q.ground.F.val.toRingHom Q.pair Q.polys
        (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor a r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled ha) (r.level i) R) X ∧
      ∀ j, ‖completion k p (input hv hw b₀ (r.level i) j) -
        (PowerSeries.trunc (⌊(r.round.k i : ℝ) ^ 2⌋₊ + 1) (X j)).eval₂
          ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom)
          (algebraMap k ℂ_[p] Q.rule.t.val)‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
  let ι := Q.ground.F.val.toRingHom
  have hι : (↑(K ⊔ E₀.ground.field) : Set k) ⊆ Set.range ι :=
    fun x hx => ⟨⟨x, Q.ground.contains (hK hx)⟩, rfl⟩
  obtain ⟨C, hC, ht⟩ := local_tape hv hw b₀ ι Q.rule Q.pair Q.polys Q.ground.agrees
    r L E₀ hι he W d hR sel v anchor ha hB hM J c₀
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have hψ : (localPlace Q.ground.ξ).cHom.comp Q.ground.φ = (algebraMap k ℂ_[p]).comp ι :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht, hk.eventually (Q.rule.deep_tail hε (by omega))] with i hi hd
  intro Y hY hA
  have hz := A.scaled_values Q.rule c₀ m₀ Y (differenceAt b₀ (r.level i) ν)
    (z := completion k p ∘ input hv hw b₀ (r.level i)) hY (by rwa [hψ])
  refine ⟨hi A.chart Y hz, fun j => ?_⟩
  have hj := hd _ c₀ A.chart Y hz j
  rw [hψ] at hj
  exact hj

end
end SectionConjecture.LogBound.TorusSamples
