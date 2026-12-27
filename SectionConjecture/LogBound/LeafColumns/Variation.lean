import SectionConjecture.LogBound.LeafColumns.Follow

/-!
# The moving seed along arbitrary phase sequences

Trwindow 209–221. Apply fluidity to the actual clipped seed at
one occurrence. The through-cloud evaluation agrees exactly with
constant evaluation at the limiting phase.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι)
open Filter HodgeBounds.FourierGates

variable {L : Type} [Field L] (F : Pod ι) (ℓ : PrescribedBranch L) (σ : L →+* ℂ)
    (g : K.GateEvaluation P (Fleet Bool L))
open Jet HodgeBounds.DiagramBounds SeedEstimates

variable [OperatorBounds] in

/-- Apply the available modulus to a leaf, including all its tensor factors. -/
theorem fluid {P₀ : ∀ Y : Reg ι, Fleet Bool L Y → Prop}
    (hg : ∀ j, P₀ _ (g j)) {n : ℕ} {ε δ R : ℝ} (h : Reverb n ε δ R ℓ σ F P₀)
    (a : SeedLeaf P X p) :
    Fluid F.b.U (fun t => (follow K F ℓ σ g a t).act F.C (before K F.C a)) := by
  let seed := K.render g (Rope.leaf a)
  have hs : seed.All P₀ := K.all_render _ hg _
  have he (t : ι → Spin) :
      (follow K F ℓ σ g a t).act F.C (before K F.C a) =
        seed.eval F.C (ℓ.play F.b σ t) := by
    rw [follow, motion_act]
    exact (K.eval_render _ _ g (.leaf a)).symm
  simp_rw [he]
  exact h.fluid seed hs

variable [OriginalSpaceLaws] {k : ℝ} {c : GateScale k} {M : ℕ → Reg ℕ}

/-- The calibrated modulus works at every replica. This use requires
only its exact phase compatibility. -/
theorem fluid_of_modulus
    {d : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool L)}
    (h : GateModulus c ℓ σ d) (a : SeedLeaf P X p) (n : ℕ) :
    Fluid c.pod.b.U (fun t => (follow (counter k M n) c.pod ℓ σ (d n) a t).act c.pod.C
      (before (counter k M n) c.pod.C a)) := by
  obtain ⟨P₀, hd, h⟩ := h
  obtain ⟨δ, _, hr⟩ := h 1 1 zero_lt_one
  exact fluid _ _ _ _ _ (hd n) (hr n) a

end
end SectionConjecture.LogBound.LeafColumns
