import SectionConjecture.LogBound.LeafLinks.Sampled

/-!
# The sampled leaf equality in template coordinates

Trmean.tex 53–58, trwindow.tex 209–221 and addendum W5.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows ArchProducts
open scoped Alphabet Classical

local instance : InterpolationSystem := recovery.sky

variable {P d n : ℕ} {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {L : Type} {E : SignalTerms.Tree L}
    {J K : Type} [Field K] [Fintype J] {Y : c.ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {units : L → ∀ i, (Matrix (Y i) (Y i) (Puiseux J K))ˣ}
    {port : Circle → Port J K .arch}
    (S : Factors.SampledLeaves p z E Y units port)
    (s : L → LeafColumns.Source c.F c.X) (θ : Circle → Spin)


attribute [local instance] WindowErrors.Arch.nonzero
variable [NeZero P] {g : L → ℕ} (f : ∀ l, Fin (g l) → unitInterval)
    (G : GHZ.System c.F.W) (t : ℝ)
    (hg : ∀ l u, S.gate l u = LeafColumns.column (s l).tracks p.t (fun _ => θ u))
    (hx : ∀ l, S.x l = (s l).x ⊠ hallO c.F.C p.t.reg)

include hg hx in
/-- The field `ArchLeaves.link` for the given physical leaves.
Choose a separate digit chart for each leaf, using the same
active register, the same old tray and the same scalar operand. -/
theorem all_links {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR c.X.post n ◇ Q)
    (hpre : ∀ l, ∃ (A : Fin (g l) → ThermalReg c.F.W.thermalScale)
      (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, c.X.post i ≃ ∀ j, A j i),
      (∀ j, (A j).Warm) ∧
        (s l).x.toCell = run (MatrixIso.perm (X := row A) (Y := c.X.post) fun i => (π i).symm)
          (templates G A fun j => (f l j : ℝ) * t)) :
    ∃ (A : ∀ l, Fin (g l) → ThermalReg c.F.W.thermalScale)
      (_cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, c.X.post i ≃ ∀ j, A l j i),
      (∀ l j, (A l j).Warm) ∧
      ∀ l, transfer (width c)
          (joined c.w c.join p.t p.q (run (S.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ S.x l)) p.a).toCell =
        augment (layout hd (trays (A := c.X) (R := c.Y) c.join p.t p.q))
          (cellO c.F.W Q ⊠ p.a.toCell)
          ((invG assocG ⨟ (LeafLinks.sampled c (s l) θ z ⨷ idG) ⨟ assocG).enter
            (cellO c.F.W (beltP P c.w.m) ⊠
              (run (MatrixIso.perm (X := row (A l)) (Y := c.X.post) fun i => (π l i).symm)
                (templates G (A l) fun j => (f l j : ℝ) * t) ⊠ amp (cellO c.F.W c.X.post) n))) := by
  choose A cf π hw he using hpre
  refine ⟨A, cf, π, hw, fun l => ?_⟩
  rw [← he l]
  exact sampled_link S s θ hg hx hd l

end
end SectionConjecture.LogBound.LeafLinks
