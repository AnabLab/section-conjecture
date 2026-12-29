import SectionConjecture.LogBound.Coding.PrescribedTape
import SectionConjecture.LogBound.Coding.ReservedCode

/-!
# Simultaneous tapes at the sample levels

The table in trrank 45–83 and pocode 85–193. At every late index take the
cleared equations of the torus presentation at the actual
division level. The input families and the two switched
corrections use the same output tape.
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

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}
  [Finite σ] [Finite ρ] [Finite τ]
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) {θ : F} {R r₀ : ℕ}
  (q : Pair (Reserved.points (Slots σ ρ f.π.a) τ) ⟨p, Fact.out⟩ θ R)
  (polys : Polynomials (Reserved.points (Slots σ ρ f.π.a) τ) q.β R)

open OAI.NumberTheory.Transcendence SmallColumns

/-- The parameter types precede the level. The Lie multiples,
constant and scaled monomial inputs are fixed throughout the run.
The arc series may vary at each index. -/
theorem scalar_families_over (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : RationalRows.RowsOver ι (P.graph ∘ RationalRows.core T H.forms))
    (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    (scale : ScalarInputs (Reserved.points (Slots σ ρ f.π.a) τ).α R → ℕ)
    (φ : F →+* qbar) (hθ : θ ≠ 0)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ θ) < 1 → o.base = some ⟨p, Fact.out⟩)
    (M : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      Available ι φ q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor scale r.window.toBand M A B C (r.round.k i)
        (reservedRows L (r.level i) R) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  obtain ⟨C, hC, ht⟩ := available ι φ q polys
    (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) W d hR sel v anchor
    scale r.window.toBand M hθ hp hA hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hk.eventually ht,
    transmit_reserved_over ι q polys r L hι he (Nat.zero_lt_of_lt hR) le_rfl W h d] with i hi hrow
  obtain ⟨u, hu⟩ := hrow
  exact hi _ (fun j => ⟨u j, hu j⟩)

/-- Specialization when all constants in the given bound lie in the chosen field. -/
theorem scalar_families (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : (L.ground.field : Set k) ⊆ Set.range ι) (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    (scale : ScalarInputs (Reserved.points (Slots σ ρ f.π.a) τ).α R → ℕ)
    (φ : F →+* qbar) (hθ : θ ≠ 0)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ θ) < 1 → o.base = some ⟨p, Fact.out⟩)
    (M : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      Available ι φ q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor scale r.window.toBand M A B C (r.round.k i)
        (reservedRows L (r.level i) R) :=
  scalar_families_over ι q polys r L (RationalRows.RowsOver.of_bound L hι) he W d hR sel v anchor
    scale φ hθ hp M hA hB

end
end SectionConjecture.LogBound.TorusSamples
