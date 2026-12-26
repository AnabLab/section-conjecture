import SectionConjecture.LogBound.AbelianPanel.Steps

/-!
# The first Hodge step in de Rham coordinates

Projection is injective on the first relative Hodge step. Consequently a
spanning family of the absolute step determines the relative step as soon
as its prescribed lifts belong to the latter.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel.Steps

variable {ι D : Type} [Fintype ι] [DecidableEq ι]
    {M : MHS (Unit ⊕ ι)} {N : MHS ι} (h : Steps M N)
    {P : GL (Unit ⊕ ι) ℂ} {Ω : GL ι ℂ} {r : Matrix Unit ι ℂ}
    (hp : P.val = Matrix.fromBlocks 1 r 0 Ω.val) (s : D → ι → ℂ)
    (hN : N.F 1 = Submodule.span ℂ (Set.range fun φ => Ω.val *ᵥ s φ))
    (hlift : ∀ φ, P.val *ᵥ Sum.elim (fun _ => 0) (s φ) ∈ M.F 1)

private def adjoinZero (ι : Type) : (ι → ℂ) →ₗ[ℂ] (Unit ⊕ ι → ℂ) where
  toFun := Sum.elim (fun _ => 0)
  map_add' := by intro x y; funext z; cases z <;> simp
  map_smul' := by intro c x; funext z; cases z <;> simp

include h hp hN hlift in
/-- Test the first Hodge step on de Rham coordinates. -/
theorem mem_one (x : Unit ⊕ ι → ℂ) :
    P.val *ᵥ x ∈ M.F 1 ↔ x (.inl ()) = 0 ∧
      (fun j => x (.inr j)) ∈ Submodule.span ℂ (Set.range s) := by
  have hl : (Submodule.span ℂ (Set.range s)).map (P.val.mulVecLin.comp (adjoinZero ι)) ≤ M.F 1 := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact hlift φ
  have ht (y : ι → ℂ) :
      tailMap ι (P.val *ᵥ adjoinZero ι y) = Ω.val *ᵥ y := by
    rw [hp]
    funext i
    simp [adjoinZero, mulVec, dotProduct, Fintype.sum_sum_type]
  constructor
  · intro hx
    have hmap : (Submodule.span ℂ (Set.range s)).map Ω.val.mulVecLin = N.F 1 := by
      rw [hN, Submodule.map_span, ← Set.range_comp]
      rfl
    have hy := h.one.mapsTo hx
    rw [← hmap] at hy
    obtain ⟨y, hys, he⟩ := hy
    have e : adjoinZero ι y = x :=
      mulVec_injective_of_isUnit P.isUnit
        (h.one.injOn (hl ⟨y, hys, rfl⟩) hx ((ht y).trans he))
    rw [← e]
    exact ⟨rfl, hys⟩
  · rintro ⟨hx, hy⟩
    have e : adjoinZero ι (fun j => x (.inr j)) = x := by
      funext z
      rcases z with i | j
      · cases i
        exact hx.symm
      · rfl
    rw [← e]
    exact hl ⟨_, hy, rfl⟩

include h hp hN hlift in
/-- All Hodge steps in the same coordinates. -/
theorem mem_filtration (p : ℤ) (x : Unit ⊕ ι → ℂ) :
    P.val *ᵥ x ∈ M.F p ↔
      (p = 1 → x (.inl ()) = 0 ∧ (fun j => x (.inr j)) ∈ Submodule.span ℂ (Set.range s)) ∧
      (1 < p → x = 0) := by
  rcases lt_trichotomy p 1 with hp₀ | rfl | hp₁
  · simp [h.full p (by omega), hp₀.ne, not_lt.mpr hp₀.le]
  · simp [h.mem_one hp s hN hlift]
  · rw [h.empty p hp₁, Submodule.mem_bot]
    simp only [hp₁.ne', false_implies, true_and, hp₁, true_implies]
    exact ⟨fun he => mulVec_injective_of_isUnit P.isUnit (he.trans (mulVec_zero _).symm),
      fun he => by rw [he, mulVec_zero]⟩

end SectionConjecture.LogBound.AbelianPanel.Steps
