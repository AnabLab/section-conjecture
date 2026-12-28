import SectionConjecture.LogBound.LocalSplitting.CentreHeight
import SectionConjecture.LogBound.LocalSplitting.InverseBudget

/-!
# Paying for the inverse chart on the paired cover

Trperiod 982–1013 and trchoice 34–60. The left coordinates of the
divided point control every inverse chart used above that point.
Choose the height multiplier before selecting the embedding or the
lift. The same bound applies to the arc by taking the left point
to be the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence Arith LocalSplitting.Receiver.Pullback

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

open PeriodBounds MarkedCharts

/-- The original slope on the increment variables, before the power
substitution or truncation. The selected regular functions and all the
denominators in them have been absorbed in one constant. -/
theorem inverse_height [Algebra.Etale (Localization.Away d) E] [Finite X]
    {S : Bottom} (W : Coords S) (π : S.A →+* ringC)
    {V Z : Type} [Fintype V] [Fintype Z]
    [Algebra (MvPolynomial V k) ringC] [Algebra.Etale (MvPolynomial V k) ringC]
    (η : V → Option Z) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (χ : k →+* qbar) (v : T.R →ₐ[k] k) (q : ringC →+* qbar),
        q.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom →
        q.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom →
        ∀ l : Lift k q η, Emb.Budget (l.feasible W π).lowest.val
          (C * (1 + affineHeight (v ∘ s))) := by
  obtain ⟨F, K, hK, paid⟩ := Lift.lowest_budget (k := k) W π η
  obtain ⟨L, hL, bound⟩ := B.centre_height E (fun i : F => i.val)
  refine ⟨K * L, one_le_mul_of_one_le_of_one_le hK hL, ?_⟩
  intro χ v q left right l
  apply (paid q l).mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound χ v q left right) (zero_le_one.trans hK)

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
