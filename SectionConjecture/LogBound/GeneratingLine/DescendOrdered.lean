import SectionConjecture.LogBound.GeneratingLine.LiftedBase
import SectionConjecture.LogBound.GeneratingLine.OrderedRestrict
import SectionConjecture.LogBound.MarkedCharts.LineModel

/-!
# A model through the specified point of the ordering

Trmark 175–209. Keep all horizontal inputs of the formula as functions
on the moving neighbourhood. The base field must contain the field of
the detector and of the coefficients of the generating line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {k E R T Ω : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing E] [CommRing R] [CommRing T] [Field Ω]
    {g : ℕ} {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* Ω}
    {j : R →+* T} {y : T →+* Ω} {J ι : Type} [Finite J] [Finite ι]

namespace LiftedBase

variable (L : LiftedBase f p q z j y)

/-- The same ordered sections on the new base and on the original cover.
All vertices descend at once, including repetitions of the zero cusp. -/
theorem descend_on (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (N : PuncturedLineData T) (hc : N.cusp) (hl : N.large) (ha : N.aux = 1)
    (w : J → E) (b : ι → R) (s : Set L.B) (hs : s.Finite) (t : Set R) (ht : t.Finite) :
    ∃ (M : LineModel (L.base.comp f) L.param L.zero (N.map L.incl) 0 (L.base ∘ w))
      (u : ι → M.D.R),
      F₀ ≤ M.A.F ∧ (∀ i, M.D.incl (u i) = L.incl (j (b i))) ∧
      M.cusp = 0 ∧ M.line.cusp ∧ M.line.large ∧ M.line.aux = 1 ∧
      M.D.incl '' (M.line.holes : Set M.D.R) = L.incl '' (N.holes : Set T) ∧
      (∀ a ∈ s, a ∈ Set.range M.A.incl) ∧
      (∀ a ∈ t, L.incl (j a) ∈ Set.range M.D.incl) := by
  classical
  obtain ⟨M, hF, hA, hD⟩ := exists_lineModel_over F₀ L.chart L.etale L.fixed
    (N.map L.incl) 0 (L.base ∘ w) s hs
    ((L.incl.comp j) '' (t ∪ Set.range b)) ((ht.union (Set.finite_range b)).image _)
  choose u hu using fun i => hD ⟨b i, Or.inr ⟨i, rfl⟩, rfl⟩
  have cusp : M.cusp = 0 := M.D.inj (M.cusp_eq.trans (map_zero _).symm)
  obtain ⟨hh, -, hc', hl', ha', -⟩ := ordered_restrict N L.incl hc hl
  refine ⟨M, u, hF, hu, cusp, ?_, ?_, ?_, ?_, hA,
    fun a h => hD ⟨a, Or.inl h, rfl⟩⟩
  · change (0 : M.D.R) ∈ M.line.holes
    rw [← cusp]
    exact M.cusp_mem hc'
  · unfold PuncturedLineData.large at hl' ⊢
    have h : M.line.holes.image M.D.incl = (N.map L.incl).holes := by
      apply Finset.coe_injective
      rw [Finset.coe_image, M.holes_eq]
    rw [← h, Finset.card_image_of_injective _ M.D.inj] at hl'
    exact hl'
  · apply M.D.inj
    rw [M.aux_eq, ha', ha, map_one, map_one]
  · rw [M.holes_eq, hh, Finset.coe_image]

/-- Specialize to requests pulled back from the original base. -/
theorem descend (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (N : PuncturedLineData T) (hc : N.cusp) (hl : N.large) (ha : N.aux = 1)
    (w : J → E) (b : ι → R) (s : Set E) (hs : s.Finite) (t : Set R) (ht : t.Finite) :
    ∃ (M : LineModel (L.base.comp f) L.param L.zero (N.map L.incl) 0 (L.base ∘ w))
      (u : ι → M.D.R),
      F₀ ≤ M.A.F ∧ (∀ i, M.D.incl (u i) = L.incl (j (b i))) ∧
      M.cusp = 0 ∧ M.line.cusp ∧ M.line.large ∧ M.line.aux = 1 ∧
      M.D.incl '' (M.line.holes : Set M.D.R) = L.incl '' (N.holes : Set T) ∧
      (∀ a ∈ s, L.base a ∈ Set.range M.A.incl) ∧
      (∀ a ∈ t, L.incl (j a) ∈ Set.range M.D.incl) := by
  obtain ⟨M, u, hF, hu, h₁, h₂, h₃, h₄, h₅, hA, hD⟩ :=
    L.descend_on F₀ N hc hl ha w b (L.base '' s) (hs.image _) t ht
  exact ⟨M, u, hF, hu, h₁, h₂, h₃, h₄, h₅, fun a h => hA _ ⟨a, h, rfl⟩, hD⟩

end LiftedBase

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
