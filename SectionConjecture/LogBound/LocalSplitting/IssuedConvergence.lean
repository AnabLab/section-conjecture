import SectionConjecture.LogBound.LocalSplitting.WitnessTransport

/-!
# Reusing the full-list convergence test at the receiver tuple

Proof-InternalSpecialization §1. The old marking may be arbitrary.
Translate its test functions to account for the choice of a packet
marking and for the deck convention of the walk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MarkedCharts MovingGates

/-- Use `Receiver.marks_of_within` on the original lift at the actual tuple,
then pass to the packet lift and any deck change. -/
theorem FullList.runConv_push {S : Bottom} {M : MarkedChart S} {U : Coords S} {n e : ℕ}
    {L : Type} {q₀ q₁ : S.A →+* qbar} {c : Fin (n + 1) → S.A}
    {cusp : Fin (n + 1) → Polynomial qbar} {I : Type} [Fintype I] [DecidableEq I]
    {W : Type*} [NormedField W] {σ : qbar →+* W} {a : I → W}
    {s t : Subst U.Var I qbar} (g : qbar →+* qbar) (hs : CoeffChange g s t)
    (hq : q₁ = g.comp q₀) (hc : ∀ i, (cusp i).map g = cusp i)
    (F : FullList M U q₀ c cusp e L) (F' : FullList M U q₁ c cusp e L)
    (x : L) (i : Fin (n + 1)) (h : ∀ z, RunConv s (σ.comp g) a (F.γ x i z))
    (d : M.G) (y : M.F.A) :
    RunConv t σ a (M.F.push d (F'.γ x i) y) := by
  obtain ⟨z, hz⟩ := FullList.up_value g hq hc F F' x i (M.F.act d⁻¹ y)
  rw [Torsor.push_apply, hz]
  exact RunConv.up_coeff g hs.moved hs.axis hs.args (h z)

end SectionConjecture.LogBound.LocalSplitting
