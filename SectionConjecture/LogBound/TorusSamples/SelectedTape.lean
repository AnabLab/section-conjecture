import SectionConjecture.LogBound.MovingGates.ChartArc
import SectionConjecture.LogBound.Coding.SelectedEquations
import SectionConjecture.LogBound.TorusSamples.RealizedTape

/-!
# The scalar tape from evaluation at one place

Trperiod 815–935. Choose a common digit rule before the levels.
The same bound works for every point in the scaled parameter disk
whose chart values satisfy the ordinary equations at the chosen place.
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
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) {R : ℕ}

open OAI.NumberTheory.Transcendence SmallColumns PeriodBounds MovingGates.Radial

variable {φ : F →+* qbar} {o : Emb qbar}
  (U : Ground.Rule φ o ⟨p, Fact.out⟩ (2 * R - 1))
  (q : Pair (Reserved.points (Slots σ ρ f.π.a) τ) ⟨p, Fact.out⟩ U.t R)
  (polys : Polynomials (Reserved.points (Slots σ ρ f.π.a) τ) q.β R)

/-- Produce all three code families, including the exact formal division,
from the original field expansion and the ordinary point equations. -/
theorem selected_tape (r : Stages f C₁) (L : RationalRows.ListBound H P)
    (hι : RationalRows.RowsOver ι (P.graph ∘ RationalRows.core T H.forms))
    (he : α.exponent ≤ C₁)
    (W : FI) {h : ℕ} (d : ℕ) (hR : 1 < R)
    (sel v : Fin h → (Reserved.points (Slots σ ρ f.π.a) τ).α) (anchor : Fin h)
    {a : ℕ} (ha : 0 < a) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (J : Type) [Fintype J] (c₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ (A : Ground.Chart φ (Slots σ ρ f.π.a ⊕ τ) J a B M) (Y : J → Ground.Small φ o U.t (2 * R - 1))
        (Z : (Slots σ ρ f.π.a ⊕ τ) → completedAt o.base),
      U.Values (RationalRows.weight Complexity.lie) c₀ A Y Z →
      (∀ j, ∀ g : MvPolynomial (Slots σ ρ f.π.a ⊕ τ) F,
        MvPolynomial.map ι g = reservedRows (L.scaled ha) (r.level i) R j →
          MvPolynomial.eval₂ (o.cHom.comp φ) Z g = 0) →
      SmallColumns.Realized ι q polys (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count)
        W d hR sel v anchor a r.window.toBand (R + L.size) C (r.round.k i)
        (reservedRows (L.scaled ha) (r.level i) R)
        (U.arc (RationalRows.weight Complexity.lie) c₀ A Y) := by
  have hD : 0 ≤ archRate ⟨p, Fact.out⟩ c₀ (Real.log (Fintype.card J) + (M + 1) + U.D + 1) := by
    have := U.nonneg
    unfold archRate
    positivity
  obtain ⟨C, hC, ht⟩ := realized_tape_over ι q polys r L hι he W d hR sel v anchor φ U.ne
    (fun e he h => (U.contracts e he h).1) ha hB hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht] with i hi
  intro A Y Z hY hZ
  refine hi _ (U.arc_clears _ c₀ A Y) (U.arc_arch _ c₀ A Y hB hM) fun j => ?_
  exact SmallColumns.Vanishes.of_selected U.place U.contracts (U.arc_jet _ c₀ A Y hY) (hZ j)

end
end SectionConjecture.LogBound.TorusSamples
