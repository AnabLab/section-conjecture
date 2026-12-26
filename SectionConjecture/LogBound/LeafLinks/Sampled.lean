import SectionConjecture.LogBound.LeafLinks.Join
import SectionConjecture.LogBound.LeafLinks.Block
import SectionConjecture.LogBound.LeafColumns.Array
import SectionConjecture.LogBound.PassiveWindows.ArchLeaves

/-!
# The sampled block diagonal on the template register

Trwindow.tex 209–221 and Proof-TemplateProducts §2. Match the
actual operators before entry into the Fourier basis.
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

open LeafColumns

/-- The unpadded gate of one leaf in the sample basis. The
same rotation is used on the whole leaf. -/
def active (c : ProductDisks.Chart w k P d) (x : LeafColumns.Source c.F c.X)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d)) :
    c.w.Belt c.F ◇ c.X ⇝ c.w.Belt c.F ◇ c.X :=
  x.tracks.belt c.w.all fun i j => θ (c.α z * c.τ i * Window.sample j)

variable (hg : ∀ l u, S.gate l u = column (s l).tracks p.t (fun _ => θ u))

include hg in
/-- On the sampled register the entire tray is passive, even at
the exceptional indices of the cloud. -/
theorem active_eq (l : L) :
    S.v l = invG assocG ⨟ (active c (s l) θ z ⨷ idG) ⨟ assocG := by
  let a : ∀ i, c.w.all i → Spin := fun i j => θ (c.α z * c.τ i * Window.sample j)
  refine block_tensor_id_assoc (B := c.w.Belt c.F) (X := c.X) (D := p.t.reg)
    (fun i j => ((s l).tracks.gate (fun _ => a i j)).mat i)
    _ _ ((s l).tracks.belt_mat c.w.all a) ?_
  intro i
  rw [S.hv]
  apply congrArg OAI.Analysis.MatrixNorm.rowBlockDiagonal
  funext j
  rw [hg]
  rfl

attribute [local instance] WindowErrors.Arch.nonzero

variable [NeZero P]

/-- On the array labelled by the prescribed width, before the
Fourier change of basis. -/
def sampled (c : ProductDisks.Chart w k P d) (x : LeafColumns.Source c.F c.X)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d)) :
    beltP P c.w.m ◇ c.X.post ⇝ beltP P c.w.m ◇ c.X.post :=
  gate (W := c.F.W) (X := c.X.post) (m := c.w.m) (width c) (AdmissibleGate.toDoor (active c x θ z))

include hg in
/-- The link of `PassiveWindows.ArchLeaves` for a physical
sample, in terms of the unpadded pre-gate states. Use the
same spectator and the same ordering at every leaf. -/
theorem sampled_link
    (hx : ∀ l, S.x l = (s l).x ⊠ hallO c.F.C p.t.reg)
    {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR c.X.post n ◇ Q) (l : L) :
    transfer (width c)
      (joined c.w c.join p.t p.q (run (S.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ S.x l)) p.a).toCell =
    augment (layout hd (trays (A := c.X) (R := c.Y) c.join p.t p.q)) (cellO c.F.W Q ⊠ p.a.toCell)
      ((invG assocG ⨟ (LeafLinks.sampled c (s l) θ z ⨷ idG) ⨟ assocG).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ ((s l).x.toCell ⊠ amp (cellO c.F.W c.X.post) n))) := by
  rw [hx, active_eq S s θ hg]
  exact link (A := c.X) (R := c.Y) (n := n) c.w c.join p.t p.q (width c) Q hd (active c (s l) θ z) (s l).x p.a


end
end SectionConjecture.LogBound.LeafLinks
