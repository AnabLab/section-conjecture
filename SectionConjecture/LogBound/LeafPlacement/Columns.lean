import SectionConjecture.LogBound.LeafPlacement.Marked

/-!
# The moving columns used in the template cost estimate

Proof-NativePanel §4, construction S10 of #2098. The left tree has
both kinds of letters in its alphabet. Its geodesics only read the
point letters. On the unused reference letters retain the given
samples themselves.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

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
open BoundaryCosts.Physical PriceBounds Schanuel.ThermalPrice FinitePanels

variable [Digit] [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε} {n r : ℕ} (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {W : Rope Unit Unit} (h : layout s.d.meal = W) (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ

/-- The left tree of the operand design, with reference alphabet `J`. -/
def left (W : Rope Unit Unit) (J : Type) : SignalTerms.Tree (Slot W ⊕ J) :=
  PlacementMean.substitute (tree W) fun i => .leaf (.inl i)

variable {J : Type} (D : s.Disk b) (q : Factors ((p.sample v r b hb φ).chart D))

/-- The three moving inputs of `Installed.template_costs` on one marking.
The sampling witness includes the full belt and every through-cloud column.
Only the moving letters require a matrix comparison and a placement estimate. -/
theorem columns (f : Slot W ⊕ J → Circle → (mark).v.s.P (mark).v.X)
    (samples : q.TreeSamples z (left W J) f)
    (x : Slot W → Hall (mark).v.F.C ((mark).v.X ◇ q.t.reg))
    (g : Slot W → Circle → (mark).v.X ◇ q.t.reg ⇝ (mark).v.X ◇ q.t.reg)
    (hf : ∀ i u, f (.inl i) u = (mark).v.s.place q.t (run (g i u) (x i)))
    (hg : ∀ i u, Agrees q.t (g i u) (actual p v hb φ h z i u))
    (hx : ∀ i, dist ((mark).v.s.place q.t (x i)) (start (mark) h i) ≤ ε / 32 * signal k b.n)
    (he : 0 < ε) (hs : 0 < signal k b.n) :
    ∃ f₀ : Slot W ⊕ J → Circle → (mark).v.s.P (mark).v.X,
      Nonempty (q.TreeSamples z (left W J) f) ∧
      (∀ u, (left W J).value (fun l => f₀ l u) = ((mark).chart D).f z u) ∧
      ∀ l u, dist (f l u) (f₀ l u) ≤ ε / 32 * signal k b.n := by
  refine ⟨Sum.elim (ideal (mark) h z) (fun j => f (.inr j)), ⟨samples⟩, ?_, ?_⟩
  · intro u
    rw [left, PlacementMean.blocks]
    exact target (mark) h z u
  · rintro (i | j) u
    · rw [hf, Sum.elim_inl, exact_error p v hb φ h z (hg i u)]
      exact hx i
    · rw [Sum.elim_inr, dist_self]
      positivity

end
end SectionConjecture.LogBound.LeafPlacement
