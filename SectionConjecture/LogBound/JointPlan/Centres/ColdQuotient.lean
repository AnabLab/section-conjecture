import SectionConjecture.LogBound.JointPlan.Centres.RestrictedWires

/-!
# Reading the original moving wires after clearing a quotient

Trmark 7–31. On the saturated restriction retain the cold target as
a coordinate of the product. The quotient [f,1] reads the cleared
map plus this coordinate. Its kernel is visible on every binary band,
even if f is divisible by two.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.IntegralCut

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open MarkedWires Restriction
open scoped Alphabet

variable {W : FI} {h d R : ℕ} {V : Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (e : (W.α → ℤ) →ₗ[ℤ] V)
    (f : (W.α → ℤ) →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ))
    (p : (withCold e f).restriction.Basis) (K : Region)
    (I X O : FI) (F : ShortTranslations.Frame h K.len)

local notation "T" => Request h d ⊕ Coeff h d R
local notation "ing" => p.ingress K I X O F

/-- The original coordinates on the band are exactly the integral
solutions of the restriction, with the cold coordinate still free. -/
theorem cold_allowed (v : Columns (W.α ⊕ T) K) :
    v ∈ (ing).allowed ↔ ∃ (x : e.ker) (y : T → ℤ),
      reduce K (Sum.elim x.val y) = v := by
  rw [show (ing).allowed = p.allowed K from rfl, p.mem_allowed]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨fun j => x.val (.inl j), x.property⟩, fun j => x.val (.inr j), ?_⟩
    funext j
    cases j <;> rfl
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨Sum.elim x.val y, x.property⟩, rfl⟩

/-- The diagonal contains the original moving vector, including the
cold input. Only the duplicate rows read the coefficient output. -/
theorem cold_reads (x : e.ker) (y : T → ℤ)
    (hx : reduce K (Sum.elim x.val y) ∈ (ing).allowed) :
    let v : (ing).allowed := ⟨_, hx⟩
    let z := f x.val + y
    (ing).poly v = Basis.polynomial K F d (fun j => (z (.inl j) : Word K)) ∧
    (ing).coeff v = (fun j => (z (.inr j) : Word K)) ∧
    (ing).diagonal v = reduce K (Sum.elim (Sum.elim x.val y) (fun j => z (.inr j))) := by
  let u : (withCold e f).restriction.U := ⟨Sum.elim x.val y, x.property⟩
  obtain ⟨h₁, h₂⟩ := p.ingress_read K I X O F u hx
  refine ⟨h₁, h₂, ?_⟩
  funext j
  cases j with
  | inl => rfl
  | inr j => exact congrFun h₂ j

/-- Every erased element is a reduced kernel vector of the integral
extended quotient. This excludes new forgotten directions at even
levels, without dividing by f. -/
theorem cold_ker (v : (ing).allowed) :
    (ing).poly v = 0 ∧ (ing).coeff v = 0 ↔
    ∃ x : e.ker, reduce K (Sum.elim x.val (-f x.val)) = v.val := by
  constructor
  · obtain ⟨x, y, hv⟩ := (cold_allowed e f p K I X O F v.val).mp v.property
    obtain ⟨u, hu⟩ := v
    dsimp only at hv
    subst u
    obtain ⟨h₁, h₂, -⟩ := cold_reads e f p K I X O F x y hu
    rintro ⟨hp, hc⟩
    rw [h₁, map_eq_zero_iff _ (Basis.polynomial K F d).injective] at hp
    rw [h₂] at hc
    refine ⟨x, ?_⟩
    funext j
    cases j with
    | inl => rfl
    | inr j =>
      have h : ((f x.val + y) j : Word K) = 0 := by
        cases j with
        | inl i => exact congrFun hp i
        | inr i => exact congrFun hc i
      change ((-f x.val) j : Word K) = (y j : Word K)
      rw [Pi.neg_apply, Int.cast_neg]
      rw [Pi.add_apply, Int.cast_add] at h
      exact neg_eq_of_add_eq_zero_right h
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := v
    dsimp only at hx
    subst u
    obtain ⟨h₁, h₂, -⟩ := cold_reads e f p K I X O F x (-f x.val) hu
    simp only [h₁, h₂, add_neg_cancel, Pi.zero_apply, Int.cast_zero]
    exact ⟨map_zero (Basis.polynomial K F d), rfl⟩

end SectionConjecture.LogBound.JointPlan.Centres.IntegralCut
