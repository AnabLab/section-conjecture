import SectionConjecture.LogBound.Taps.Generator

/-!
# A sum of integral transports on one tapped generator

Lemma 21.4 (`lem:permfix`). The [S] finite-place sum estimate
charges the tag on the cloud side alone. In particular, the number
of labels on the hub never enters this cost.
-/

open Matrix

namespace SectionConjecture.LogBound.Taps

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker

variable [HasFullValueGroup] {U : Type} [Fintype U] [Nonempty U] {m : PortLayout}

/-- The matrix is a sum of integral terms, each supported on a
local transport of the same tap labels. -/
def Expansion (f : U → m.port) (A : Matrix U U ℂ) (Γ : Type) [Fintype Γ] : Prop :=
  ∃ (B : Γ → Matrix U U ℂ) (s : Γ → m.port → m.port), A = ∑ g, B g ∧
    ∀ g, EntrywiseNormBound (B g) 1 ∧ m.net.Local m.net (s g) ∧ Carries f (B g) (s g)

variable {f : U → m.port} {A : Matrix U U ℂ} {Γ : Type} [Fintype Γ]

omit [HasFullValueGroup] in
/-- The individual actions add on the very same solution. -/
theorem actions (f : U → m.port) (B : Γ → Matrix U U ℂ) (s : Γ → m.port → m.port)
    (h : ∀ g, Carries f (B g) (s g)) :
    (gen f).pp.Action (gen f).pp (∑ g, B g) (∑ g, B g ⊗ₖ probe (s g)) := by
  intro v x hv
  rw [PP.sol_pp, sum_mulVec, sum_mulVec, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl (fun g _ => (PP.sol_pp _ _ _).mp (action (h g) hv))

/-- The cloud pays the logarithm of the number of terms exactly once.
The factor in front of it is bounded by the width estimate from [S]. -/
theorem Expansion.witness [Nonempty Γ] (h : Expansion f A Γ) {t : ℝ} (ht : 0 < t) :
    ∃ E, ValuedColumnCost t (gen f).pp.portLayout (gen f).pp.portLayout E
        ((2 * (gen f).pp.portLayout.rad + t) * bits Γ) ∧
      (gen f).pp.Action (gen f).pp A E := by
  obtain ⟨B, s, rfl, hb⟩ := h
  refine ⟨_, ?_, actions f B s (fun g => (hb g).2.2)⟩
  have hcost := ValuedColumnCost.sum ht (F := fun g => B g ⊗ₖ probe (s g))
    (m := cloud U m) (n := cloud U m) (fun g => cost t (hb g).2.1 (hb g).1)
  rw [max_self, zero_add] at hcost
  exact hcost

end
end SectionConjecture.LogBound.Taps
