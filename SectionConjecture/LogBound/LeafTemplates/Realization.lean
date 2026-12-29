import SectionConjecture.LogBound.LeafTemplates.Plan

/-!
# Realizing the actual left design in the sampling hall

Trmean 37–109 and trmark 296–316. The finite pre-gate points are
row permutations of the digit templates at the chosen chord
temperatures. This holds for every realization of the same menu.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open VolumeComparison LeafPlacement

open BoundaryCosts.Physical PriceBounds Schanuel.ThermalPrice FinitePanels

variable [Digit] [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε} {n r : ℕ} (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {m : Menu} (h : s.d.meal.menu = m)

local notation "mark" => SamplingData.sample p v r b hb φ
open TapTemplates ValuedProducts

/-- The registers and permutations can vary with the board. The
same point tree and the same chord fractions work on all of them. -/
theorem realize {R : Type} {g : R → List ℝ} {B C ζ : ℝ}
    (fit : Fits (Sum.elim (sites k m) g) B)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (t : (mark).v.s.Tray) (l : Slot (layout m)) :
    let d := design fit E q hc K hz
    ∃ (D : Fin (d.g (.inl l)) → Safe (mark).v.F.C.mood)
      (Y : Safe (mark).v.F.C.mood)
      (π : ∀ i, (row D ◇ Y) i ≃ ((mark).v.X ◇ t.reg) i),
      (∀ j, (D j).Warm) ∧
      run (AdmissibleGate.perm π)
        (templates (mark).v.F.C D (fun j => (d.θ (.inl l) j : ℝ) * B) ⊠ hallO (mark).v.F.C Y) =
      LeafGates.input p v hb φ (same s.d.meal h) t l := by
  intro d
  obtain ⟨D, Y, hw, π, hπ⟩ := on_board p v hb φ h t l
  refine ⟨D, Y, π, hw, ?_⟩
  have hθ : (fun j => (d.θ (.inl l) j : ℝ) * B) = (sites k m l).get :=
    funext fun j => fit.raw (.inl l) j
  rw [hθ]
  exact hπ

end
end SectionConjecture.LogBound.LeafTemplates
