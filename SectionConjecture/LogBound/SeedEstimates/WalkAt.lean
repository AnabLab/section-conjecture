import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlagLaws
import SectionConjecture.LogBound.SeedEstimates.AnalyticFrame
import OAI.AlgebraicGeometry.ZilberPink.Availability.SmoothTensor

/-!
# Reading the displaced analytic flags in their original coordinates

Retain an internal reading with a finite range on both sides. The
external upper bounds are needed for `asFlt_tensor`, which reads a
filtration at the standard integral degrees.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport FlagInterpolation

/-- A reading at one point of one walk, indexed by the ordinary input. -/
def WalkAt [M : World] [Arith M] {I : Type} [FrameIx I]
    {P : Type} {n : FI} (B : P → ℂ → ModuleFlag ℂ n) (p : ★P) (z : ★ℂ)
    (F : ModuleFlag (★ℂ) I) : Prop :=
  F.Good ∧ ∃ A : iFlt ℂ I, ☆(A.Good) ∧
    ☆((⟨⬡(ixOf I), A⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨n, B ⬡p z⟩) ∧
    F = asFlt ℂ I A

variable {P : Type} {m n : FI}

theorem WalkAt.tensor (A : P → ℂ → ModuleFlag ℂ m) (B : P → ℂ → ModuleFlag ℂ n) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] {p : ★P} {z : ★ℂ}
      {G : ModuleFlag (★ℂ) I} {H : ModuleFlag (★ℂ) J}, WalkAt A p z G → WalkAt B p z H →
      WalkAt (n := FI.of (m.α × n.α)) (fun y s => (A y s).tensor (B y s)) p z
        (G.tensor H) := by
  eventually M =>
  rintro _ I J _ _ _ _ _ _ p z G H ⟨g,a,ha,ea,rfl⟩ ⟨h,b,hb,eb,rfl⟩
  refine ⟨g.tensor h, ✧(a.tensor b), ?_, ?_, ?_⟩
  · transfer +merge [ha,hb]
    exact ha.tensor hb
  · transfer +merge [ea,eb]
    cases ea
    cases eb
    rfl
  · exact ‡(asFlt_tensor ℂ) I J a b (by transfer [ha]; exact ha.anti)
      (by transfer [hb]; exact hb.anti) g.bot h.bot

theorem WalkAt.dual (B : P → ℂ → ModuleFlag ℂ n) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {p : ★P} {z : ★ℂ} {H : ModuleFlag (★ℂ) I}, WalkAt B p z H →
      WalkAt (n := n) (fun y s => dualF (B y s)) p z (dualF H) := by
  eventually M =>
  rintro _ I _ _ _ p z H ⟨h,b,hb,eb,rfl⟩
  refine ⟨dualF_good h, ✧(dualF b), ?_, ?_, ?_⟩
  · transfer +merge [hb]
    exact dualF_good hb
  · transfer +merge [eb]
    cases eb
    rfl
  · unfold dualF
    funext r
    lin_transfer [show ((1-r : ℤ) : ★ℤ) = 1-(r : ★ℤ) by simp]
    intro e
    rw [e]

theorem WalkAt.unit :
    ∀ᵂ M, ∀ [IndexWorld M] (p : ★P) (z : ★ℂ),
      WalkAt (n := FI.of Unit) (fun _ _ => ModuleFlag.jump 0) p z
        (ModuleFlag.jump 0 : ModuleFlag (★ℂ) Unit) := by
  eventually M =>
  intro _ p z
  refine ⟨ModuleFlag.jump_good _, ✧(ModuleFlag.jump 0), ?_, ?_, ?_⟩
  · transfer
    exact ModuleFlag.jump_good _
  · transfer
    rfl
  · refine (‡(asFlt_jump ℂ) Unit 0).trans ?_
    rw [Int.cast_zero]
    congr 1
    transfer
    rfl

theorem WalkAt.same (B : P → ℂ → ModuleFlag ℂ n) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I] {p : ★P} {z : ★ℂ} {F : ModuleFlag (★ℂ) I}
      (H : iFlt ℂ I), WalkAt B p z F →
      ☆((⟨⬡(ixOf I), H⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨n, B ⬡p z⟩) →
        F = asFlt ℂ I H := by
  eventually M =>
  rintro I _ p z F H ⟨_, A, _, a, rfl⟩ b
  congr 1
  transfer +merge [a,b]
  exact eq_of_heq (Sigma.mk.inj (a.trans b.symm)).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
