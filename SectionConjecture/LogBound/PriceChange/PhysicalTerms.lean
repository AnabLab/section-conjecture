import SectionConjecture.LogBound.PriceChange.Full
import SectionConjecture.LogBound.PriceChange.Marked

/-!
# The two operands on arbitrary active pages

Trmean 53–88 and trwindow 209–221. First read the repeated reference
and the sampled array in the same coordinates. A single equality at
the physical placement then installs both terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance termSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} (B : OperandLetters.Design) {X Z : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    (x : B.I → Cell c.F.W X) (y : B.J → Cell c.F.W X)

local notation "X₀" => (X ◇ ampR X B.q)

/-- Apply the Fourier change only to the moving side. The reference
leaves already act as identities. -/
def gates : B.I ⊕ B.J → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X :=
  Sum.elim (fun l => invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟ g l ⨟
    (dftGate (fun i => P * c.w.m i) ⨷ idG)) (fun _ => idG)

/-- The moving tree on the active pages before the Fourier step. -/
def array : Cell c.F.W (beltP P c.w.m ◇ X₀) :=
  B.point.value fun l => (invG assocG ⨟ (g l ⨷ idG) ⨟ assocG).enter
    (cellO c.F.W (beltP P c.w.m) ⊠ (x l ⊠ amp (cellO c.F.W X) B.q))

/-- The same padding is used on the entire reference tree. -/
def repeated : Cell c.F.W X₀ :=
  B.reference.value fun l => y l ⊠ amp (cellO c.F.W X) B.q

/-- The point to which the placement estimate applies on each side. -/
def model (e : Bool) : Cell c.F.W (beltP P c.w.m ◇ X₀) :=
  (B.E e).value fun l => (invG assocG ⨟ (gates (c := c) B g l ⨷ idG) ⨟ assocG).enter
    (cellO c.F.W (beltP P c.w.m) ⊠ (Sum.elim x y l ⊠ amp (cellO c.F.W X) B.q))

theorem array_eq :
    transform (array (c := c) B g x) = model (c := c) B g x y false := by
  have hD (a : Cell c.F.W X₀) :
      run (invG (dftGate (fun i => P * c.w.m i) ⨷ idG))
        (cellO c.F.W (beltP P c.w.m) ⊠ a) = cellO c.F.W (beltP P c.w.m) ⊠ a := by
    apply run_injective (dftGate (fun i => P * c.w.m i) ⨷ idG)
    rw [run_inv']
    exact (run_dft_repeat _ a).symm
  rw [array, model, B.internal, transform]
  refine (PlacementMean.carry B.point (isometry_run _) _ _ fun l => ?_).symm
  simp only [Function.comp_apply, gates, Sum.elim_inl]
  rw [← enter_dft_conj_assoc, ScanReading.enter_eq, ScanReading.enter_eq, run_seq, run_seq, hD]

theorem repeated_eq :
    cellO c.F.W (beltP P c.w.m) ⊠ repeated (c := c) B y = model (c := c) B g x y true := by
  rw [model, B.target, repeated]
  refine (PlacementMean.carry B.reference (isometry_pack_left _) _ _ fun l => ?_).symm
  simp only [Function.comp_apply, gates, Sum.elim_inr]
  rw [par_id_id, id_seq, inv_seq_self, ScanReading.identity]

variable (j : (X ◇ ampR X B.q) ◇ Z ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post)
    (b : Cell c.F.W Z)
    (hf : transfer (width c) p.program.x.toCell = augment j b (array (c := c) B g x))
    {R : ℝ} (A : ScanReading.Compiled c.F.W (beltP P c.w.m ◇ (X ◇ ampR X B.q))
      (B.pair.term R false) (B.pair.term R true))
    (T : Bool → (X ◇ ampR X B.q) ⇝ (X ◇ ampR X B.q)) (r : (X ◇ ampR X B.q) ⇝ (X ◇ ampR X B.q))

/-- Use the full equality on the physical array to install the compiled
instruction. Both terminal gates can still be chosen independently. -/
def physicalTerms : Terms (B.pair.term R false) (B.pair.term R true) p :=
  ⟨(X ◇ ampR X B.q), Z, j, b, A, T, r, array (c := c) B g x, repeated (c := c) B y, hf⟩

theorem controlled_of_model {β : ℝ}
    (h : ∀ e, dist ((B.pair.term R e).read (fun i => (A.V i).enter A.g))
      (model (c := c) B g x y e) ≤ β * R) :
    controlled B R β (physicalTerms (p := p) B g x y j b hf A T r) := by
  intro e
  specialize h e
  cases e
  · rw [← array_eq] at h
    exact h
  · rw [← repeated_eq] at h
    exact h

end
end SectionConjecture.LogBound.PriceChange
