import SectionConjecture.LogBound.JointPlan.Centres.ColdReset

/-!
# A proper restriction and a nonzero kernel at every positive length

Trmark 7–31. Discard a separate column by restriction. On the
remaining list take the cleared doubling map and an additional
cold target. In particular the cleared map alone is zero on the
first binary band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.IntegralCut

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open MarkedWires Restriction DigitBlocks
open scoped Alphabet

variable (h d R : ℕ)
local notation "T" => Request h d ⊕ Coeff h d R

/-- First remove one column and then use the quotient [2,1]. -/
def doubled : IntegralCut (FI.of ((T ⊕ Unit) ⊕ T)) h d R ℤ :=
  withCold (W := FI.of (T ⊕ Unit)) (LinearMap.proj (.inr ()))
    (2 • LinearMap.funLeft ℤ ℤ Sum.inl)

variable (p : (doubled h d R).restriction.Basis)
    (K : Region) (I X O : FI) (F : ShortTranslations.Frame h K.len)
local notation "ing" => p.ingress K I X O F

/-- The two steps are both nontrivial, even at length one. -/
theorem doubled_proper (hk : 0 < K.len) :
    (ing).allowed ≠ ⊤ ∧
    ∃ v : (ing).allowed, v ≠ 0 ∧ (ing).poly v = 0 ∧ (ing).coeff v = 0 := by
  let e : (T ⊕ Unit → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj (.inr ())
  let f : (T ⊕ Unit → ℤ) →ₗ[ℤ] (T → ℤ) := 2 • LinearMap.funLeft ℤ ℤ Sum.inl
  let W := FI.of (T ⊕ Unit)
  have hn : Nontrivial (Word K) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hk.ne').ne'
  constructor
  · intro he
    have ht : (fun _ => (1 : Word K)) ∈ (ing).allowed := by rw [he]; trivial
    obtain ⟨x, y, hxy⟩ := (cold_allowed (W := W) e f p K I X O F _).mp ht
    have hx : x.val (.inr ()) = 0 := x.property
    have hz := congrFun hxy (.inl (.inr ()))
    change (x.val (.inr ()) : Word K) = 1 at hz
    rw [hx, Int.cast_zero] at hz
    exact zero_ne_one hz
  · let x : e.ker := ⟨Sum.elim (fun _ => 1) 0, rfl⟩
    let v := reduce K (Sum.elim x.val (-f x.val))
    have hv := (cold_allowed (W := W) e f p K I X O F v).mpr ⟨x, _, rfl⟩
    refine ⟨⟨v, hv⟩, ?_, (cold_ker (W := W) e f p K I X O F _).mpr ⟨x, rfl⟩⟩
    intro h0
    have hz := congrFun (congrArg Subtype.val h0) (.inl (.inl (.inl (origin h d))))
    change ((1 : ℤ) : Word K) = 0 at hz
    rw [Int.cast_one] at hz
    exact one_ne_zero hz

end SectionConjecture.LogBound.JointPlan.Centres.IntegralCut
