import SectionConjecture.LogBound.TorusExpansion.Tape
import SectionConjecture.LogBound.TorusExpansion.Uniform

/-!
# A scalar arc for every nearby local division

Trperiod 766–855 and 922–941. The first coefficient field contains
all prescribed and torus graph constants. After adjoining the local
field data, fix one coding field, one time element and the complete
radial chart. Even the final prime power can be chosen before
restricting the neighbourhood for the original multiple.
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

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] [Finite τ]

/-- The input for `Interpolation.tape`, in order of choice. The series on
the tower, both switches and the neighbourhood are fixed independently
of the later marked sample and the polynomial lists. -/
theorem exists_for_centered (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (K : IntermediateField ℚ k)
    [FiniteDimensional ℚ K] :
    ∃ (E : RationalRows.Extra (U₀.slots ρ P.a)) (K₀ : IntermediateField ℚ k)
      (b : Parameters l.T.origin u) (a : ℕ),
      K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧ 0 < a ∧
      ∀ (I : Finset (PadicAlgCl p)) {R : ℕ}, 0 < R →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z b a, A.Centered ∧ ∀ c : ℕ,
        ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) := by
  obtain ⟨E⟩ := RationalRows.Extra.exists_for (U₀.slots ρ P.a)
  obtain ⟨b, a, F, ha, hF, h⟩ := uniform_centered U₀ z hu
  have := E.ground.finite
  have := IntermediateField.finiteDimensional_sup K E.ground.field
  let K₀ := K ⊔ E.ground.field ⊔ F
  have hK : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_sup _ _
  refine ⟨E, K₀, b, a, le_sup_left, hK, ha, ?_⟩
  intro I R hR
  obtain ⟨Q⟩ := ArcInput.exists_for (Reserved.points (Slots σ ρ P.a) τ) K₀ I hR
  refine ⟨Q, ?_⟩
  intro B hv T W hw hs hI
  obtain ⟨A, hA⟩ := h le_sup_right Q.ground hv hw hs
  exact ⟨A, hA, fun c => interpolation A hs hI c ha⟩

/-- The interpolation conclusion after forgetting the constant coefficients. -/
theorem exists_for (U₀ : V.Presentation u) (z : ρ → l.T.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (K : IntermediateField ℚ k)
    [FiniteDimensional ℚ K] :
    ∃ (E : RationalRows.Extra (U₀.slots ρ P.a)) (K₀ : IntermediateField ℚ k)
      (b : Parameters l.T.origin u) (a : ℕ),
      K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧ 0 < a ∧
      ∀ (I : Finset (PadicAlgCl p)) {R : ℕ}, 0 < R →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z b a, ∀ c : ℕ,
        ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) := by
  obtain ⟨E, K₀, b, a, h₁, h₂, ha, h⟩ := exists_for_centered U₀ z hu K
  refine ⟨E, K₀, b, a, h₁, h₂, ha, fun I R hR => ?_⟩
  obtain ⟨Q, hQ⟩ := h I hR
  refine ⟨Q, ?_⟩
  intro B hv T W hw hs hI
  obtain ⟨A, _, hA⟩ := hQ hv hw hs hI
  exact ⟨A, hA⟩

end
end SectionConjecture.LogBound.TorusExpansion
