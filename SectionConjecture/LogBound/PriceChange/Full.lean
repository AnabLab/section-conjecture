import SectionConjecture.LogBound.LeafLinks.Letters

/-!
# The full physical operand on the original cells

Trmean 53–58 and trwindow 209–221. Assemble the moving operand
directly from its sampled leaves and the common spectator. These
are the actual cells of the physical chart, including the scalar
factor on its own tray. The template estimate can then use a second
price system without changing the full operand or its placement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance fullSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d n : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {L : Type} {E : SignalTerms.Tree L}
    {J K : Type} [Field K] [Fintype J] {Y : c.ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {units : L → ∀ i, (Matrix (Y i) (Y i) (Puiseux J K))ˣ}
    {port : Circle → Port J K .arch}
    (S : Factors.SampledLeaves p z E Y units port)
    (s : L → LeafColumns.Source c.F c.X) (θ : Circle → Spin)
    (hg : ∀ l u, S.gate l u = LeafColumns.column (s l).tracks p.t (fun _ => θ u))
    (hx : ∀ l, S.x l = (s l).x ⊠ hallO c.F.C p.t.reg)
    {Q : ThermalReg c.F.W.thermalScale} (hd : p.t.reg.post = ampR c.X.post n ◇ Q)

local notation "order₀" => LeafLinks.layout (W := c.F.W) (X := c.X.post) hd
  (LeafLinks.trays (A := c.X) (R := c.Y) c.join p.t p.q)
local notation "spectator" => cellO c.F.W Q ⊠ p.a.toCell

include hg hx in
/-- The full equality before the Fourier step. Joining the scalar
factor and adjoining the spectator both commute with the chord tree. -/
theorem sampled_full :
    transfer (width c) p.program.x.toCell = augment (order₀) (spectator)
      (E.value fun l => (invG assocG ⨟ (LeafLinks.sampled c (s l) θ z ⨷ idG) ⨟ assocG).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ ((s l).x.toCell ⊠ amp (cellO c.F.W c.X.post) n))) := by
  have hF : Isometry fun x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ p.t.reg) =>
      transfer (width c) (joined c.w c.join p.t p.q x p.a).toCell :=
    (isometry_transfer (width c)).comp (Zone.isometry_toCell.comp
      ((isometry_run _).comp ((isometry_run _).comp (isometry_pack_right p.a))))
  have h := SignalTerms.Tree.map_value hF
    (fun l => run (S.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ S.x l)) E
  rw [← S.hx] at h
  refine h.trans (Eq.trans ?_ (SignalTerms.Tree.map_value (preserves (order₀) (spectator)) _ E).symm)
  exact congrArg E.value (funext (LeafLinks.sampled_link S s θ hg hx hd))

/-- The physical term after the Fourier step, using the very gates in
the placement estimate. -/
theorem sampled_transform (E : SignalTerms.Tree L) (z : UnitAddTorus (Fin d)) (n : ℕ) :
    transform (E.value fun l =>
      (invG assocG ⨟ (LeafLinks.sampled c (s l) θ z ⨷ idG) ⨟ assocG).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ ((s l).x.toCell ⊠ amp (cellO c.F.W c.X.post) n))) =
    E.value fun l => (invG assocG ⨟ (LeafLinks.fourier c (s l) θ z ⨷ idG) ⨟ assocG).enter
      (cellO c.F.W (beltP P c.w.m) ⊠ ((s l).x.toCell ⊠ amp (cellO c.F.W c.X.post) n)) := by
  have hD (x : Cell c.F.W (c.X.post ◇ ampR c.X.post n)) :
      run (invG (dftGate (fun i => P * c.w.m i) ⨷ idG))
        (cellO c.F.W (beltP P c.w.m) ⊠ x) = cellO c.F.W (beltP P c.w.m) ⊠ x := by
    apply run_injective (dftGate (fun i => P * c.w.m i) ⨷ idG)
    rw [run_inv']
    exact (run_dft_repeat _ x).symm
  rw [transform]
  refine (PlacementMean.carry E (isometry_run _) _ _ fun l => ?_).symm
  rw [LeafLinks.fourier, ← enter_dft_conj_assoc, ScanReading.enter_eq,
    ScanReading.enter_eq, run_seq, run_seq, hD]

/-- The reference tree uses precisely its fixed leaves. Their Fourier
conjugates act trivially, and the same repeated inputs serve both trees. -/
theorem sampled_target (z : UnitAddTorus (Fin d)) (n : ℕ) {R : Type}
    (F : SignalTerms.Tree R) (f : R → L)
    (h : ∀ r, LeafLinks.sampled c (s (f r)) θ z = idG) :
    cellO c.F.W (beltP P c.w.m) ⊠ (F.value fun r =>
      (s (f r)).x.toCell ⊠ amp (cellO c.F.W c.X.post) n) =
    (PlacementMean.substitute F fun r => .leaf (f r)).value fun l =>
      (invG assocG ⨟ (LeafLinks.fourier c (s l) θ z ⨷ idG) ⨟ assocG).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ ((s l).x.toCell ⊠ amp (cellO c.F.W c.X.post) n)) := by
  rw [PlacementMean.blocks]
  refine (PlacementMean.carry F (isometry_pack_left _) _ _ fun r => ?_).symm
  rw [SignalTerms.Tree.value, LeafLinks.fourier, h, id_seq, inv_seq_self,
    par_id_id, id_seq, inv_seq_self, ScanReading.identity]

end
end SectionConjecture.LogBound.PriceChange
