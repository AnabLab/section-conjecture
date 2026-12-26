import SectionConjecture.LogBound.BoundaryCosts.PrivateAngle
import SectionConjecture.LogBound.TateSeeds.Rename

/-!
# A private scalar gate from a one-variable Tate gate

The scalar term of addendum Proposition 15 uses only the cusp
coordinate. Verify this on both matrices of each actual gate
before passing to the bounded move. No regularity or independence
of the unused sampling angle is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit OAI.Analysis.Harmonic
open HodgeBounds HodgeBounds.FourierGates HodgeBounds.DiagramBounds
open VolumeComparison FullRows

/-- The cusp variable is the private input of the pair. -/
def cuspSlot : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => rfl⟩

variable {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    {x x' : Spin}

/-- Both the forward and the inverse matrices of a renamed gate
can be evaluated using the private phase alone. -/
theorem eval_cusp {X : Type} (M : Matrix X X (Puiseux Unit K)) (h : x false = x' false) :
    (ℓ.port σ x).evalM (M.map (Puiseux.rename cuspSlot)) =
      (ℓ.port σ x').evalM (M.map (Puiseux.rename cuspSlot)) := by
  have he : (ℓ.port σ x).z ∘ cuspSlot = (ℓ.port σ x').z ∘ cuspSlot := by
    funext i
    change _ * ((x false : Circle) : ℂ) = _ * ((x' false : Circle) : ℂ)
    rw [h]
  rw [Port.evalM, Port.evalM, Puiseux.evalM_rename, Puiseux.evalM_rename, he]
  rfl

theorem play_cusp {X : Reg ℕ} (b : ChargeScale ℕ) (g : Fleet Bool K X)
    (hg : ∀ i, g i ∈ Set.range (renameGate cuspSlot)) (h : x false = x' false) :
    ℓ.play b σ (fun _ => x) X g = ℓ.play b σ (fun _ => x') X g := by
  unfold PrescribedBranch.play pilot
  refine congrArg₂ (Ferry.make _) (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨f, hf⟩ := hg i
    rw [← hf, renameGate_val]
    exact eval_cusp ℓ σ _ h
  · obtain ⟨f, hf⟩ := hg i
    rw [← hf, renameGate_inv_val]
    exact eval_cusp ℓ σ _ h

variable [Digit] [OriginalSpaceLaws] {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {P : SeedTable} {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A)

/-- The private gate hypothesis of the scalar installation for gates
obtained by renaming the Tate variable into the prescribed pair. -/
theorem private_of_tate (m : ℕ)
    (hg : ∀ z i, g m z i ∈ Set.range (renameGate cuspSlot)) :
    ∀ x x' : Torus, x false = x' false →
      ∀ z, act ℓ σ g I x m z = act ℓ σ g I x' m z :=
  fun _ _ h z => play_cusp ℓ σ c.pod.b (g m z) (hg z) h

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
