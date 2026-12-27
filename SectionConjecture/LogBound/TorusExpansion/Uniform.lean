import SectionConjecture.LogBound.TorusExpansion.OnTower

/-!
# The same expansion at every division level

Trperiod 779–855. Choose parameters and a single clearing scale and
number field from the inverse chart and normalized section. Allow
the coding construction to enlarge the coefficient field before
choosing a neighbourhood, still before fixing any multiple.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

attribute [local instance] FixedField.number

variable [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] [Finite τ]

/-- Choose one field and clearing scale, with all the group entries
centred at the origin independently of the level and multiple. -/
theorem uniform_centered (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (b : Parameters l.T.origin u) (a : ℕ) (F : IntermediateField ℚ k),
      0 < a ∧ FiniteDimensional ℚ F ∧
      ∀ {K : IntermediateField ℚ k}, F ≤ K → ∀ {I : Finset (PadicAlgCl p)} (D : FixedField K I)
        {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
        (∀ i, u i ∈ W.ball.s) → ∃ X : OnTower D hv hw z b a, X.Centered := by
  let := Fintype.ofFinite σ
  obtain ⟨b, f, hf, D₁, hg⟩ := bounded_group U₀ hu
  obtain ⟨A⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  let e := Fintype.equivFin (b.J ⊕ Fin P.a)
  obtain ⟨R⟩ := FormalExtension.primitive l.sectionAtZero e hf A
  obtain ⟨_, D₂, hh⟩ := RegularForms.bounded_entries A R z hu hf
  have := D₁.ground.finite
  have := D₂.ground.finite
  let a := D₁.ground.den * D₂.ground.den
  have ha := Nat.mul_pos D₁.ground.pos D₂.ground.pos
  refine ⟨b, a ^ 2, D₁.ground.field ⊔ D₂.ground.field, pow_pos ha _,
    IntermediateField.finiteDimensional_sup _ _, ?_⟩
  intro K hK I D B hv T W hw hs
  have h := hK.trans D.contains
  obtain ⟨L, g, hL, h₁⟩ := hg D.F (le_sup_left.trans h) a ha (dvd_mul_right ..)
  obtain ⟨M, w, _, h₂⟩ := hh D.F (le_sup_right.trans h) a ha (dvd_mul_left ..)
  exact of_series_centered D hv hw z hf A R U₀ hu hs ha hL
    (fun i => ⟨(h₁ i).1, (h₁ i).2 D.φ⟩) (fun i => ⟨(h₂ i).1, (h₂ i).2 D.φ⟩)

theorem uniform (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (b : Parameters l.T.origin u) (a : ℕ) (F : IntermediateField ℚ k),
      0 < a ∧ FiniteDimensional ℚ F ∧
      ∀ {K : IntermediateField ℚ k}, F ≤ K → ∀ {I : Finset (PadicAlgCl p)} (D : FixedField K I)
        {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
        (∀ i, u i ∈ W.ball.s) → Nonempty (OnTower D hv hw z b a) := by
  obtain ⟨b, a, F, ha, hF, h⟩ := uniform_centered U₀ z hu
  refine ⟨b, a, F, ha, hF, ?_⟩
  intro K hK I D B hv T W hw hs
  obtain ⟨X, _⟩ := h hK D hv hw hs
  exact ⟨X⟩

end
end SectionConjecture.LogBound.TorusExpansion
