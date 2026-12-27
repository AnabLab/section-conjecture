import SectionConjecture.LogBound.TorusExpansion.Interpolation

/-!
# The scalar tape for the genuine tower

Trperiod 824–941. Apply the uniform coding and truncation estimates
to the common interpolant, keeping the same equations and the same
denominator in both sets of transmitted coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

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
open TorusCharts Counterexample.Original.Charts TorusSamples InverseChart

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {V : TorusCharts.Values l.T τ}
  {P : V.Presentation u} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀} {b₀ : LocalData A₀ z I s}
  {K₀ : IntermediateField ℚ k} {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}

attribute [local instance] FixedField.number

variable {ν : Parameters l.T.origin u} {m₀ c₀ : ℕ}
  {A : OnTower Q.ground hv hw z ν m₀} (Y : Interpolation A c₀ b₀)

theorem Interpolation.tape (r : Stages f C₁) (L : RationalRows.ListBound H (P.slots ρ f.π.a))
    (E₀ : RationalRows.Extra (P.slots ρ f.π.a)) (hK : K ⊔ E₀.ground.field ≤ K₀)
    (he : α.exponent ≤ C₁) (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {ε : ℝ} (hε : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      let X := Y.arc (r.level i)
      SmallColumns.Realized Q.ground.F.val.toRingHom Q.pair Q.polys
        (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor A.den r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled A.pos) (r.level i) R) X ∧
      ∀ j, ‖completion k p (input hv hw b₀ (r.level i) j) -
        (PowerSeries.trunc (⌊(r.round.k i : ℝ) ^ 2⌋₊ + 1) (X j)).eval₂
          ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom)
          (algebraMap k ℂ_[p] Q.rule.t.val)‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
  obtain ⟨C, hC, h⟩ := Q.tape hv hw b₀ r L E₀ hK he W d hR sel v anchor A.pos
    A.nonneg A.growth_nonneg hε ν.index c₀ m₀ A.expansion
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with i hi
  exact hi _ (Y.correct _) (A.values s Y.mem b₀ _)

end
end SectionConjecture.LogBound.TorusExpansion
