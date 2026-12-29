import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.ResetLast

/-!
# The original H preparation with a separate final moving change

Trmark 306–319 and trmean 23–35. The output change is constant
through the repetitions of one marking and preserves the whole
internal instruction. Carry the existing arithmetic estimates over.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace OperandSheets.Banks

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open scoped Classical

attribute [local instance] finite field number ports

variable {D : Design} {h o : ℕ} (A : Banks D h o)
    (β : ∀ i, Bool → Equiv.Perm (A.B i).Leg)

/-- Insert a permutation directly before each old last gate. -/
def resetOutputs : Banks D h o :=
  { A with row := fun i =>
      { A.row i with last := fun dir => (A.row i).last dir * glPerm _ (β i dir) } }

theorem resetOutputs_internal : (A.resetOutputs β).internal = A.internal := rfl

variable {A} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}

/-- Both full operands keep all numerical bounds, with no increase
in the terminal budget. -/
theorem Fits.resetOutputs (a : A.Fits hk b j M E) : (A.resetOutputs β).Fits hk b j M E where
  pos := a.pos
  depth := a.depth
  pit := a.pit
  letters := a.letters
  margin := a.margin
  heat := a.heat
  size := a.size
  paid i := by
    refine ⟨(a.paid i).motion, fun dir => ?_⟩
    have h₁ := ((a.paid i).last dir).mul
      ((0 : GrowthBudget A.K A.e).carries_glPerm (β i dir))
    rw [GrowthBudget.merge_zero] at h₁
    exact h₁

end OperandSheets.Banks

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance hResetSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

/-- One active output permutation, with the same action on every
replica. Neither the ancillas nor any of the modes are changed. -/
def Moving.activeReset (r₀ : Equiv.Perm v.Y) : Equiv.Perm ((X₀) i) :=
  (counter k (melodies k η) n).send v.prep.pile
    (r₀.prodCongr (Equiv.refl v.prep.W)) i

theorem Moving.activeReset_apply (r₀ : Equiv.Perm v.Y) (x : (X₀) i) :
    v.activeReset η n i r₀ x = ((fun j => (r₀ (x.1 j).1, (x.1 j).2)), x.2) := rfl

variable {A : Type} [Fintype A] (p : A → HRead v)
    {N : ℕ} (order : Fin N ≃ A × Fin P) (ρ : A → Equiv.Perm v.Y)

local notation "pages" => Reg.prod (X₀) (M.prod (Y₀))
local notation "actions" => fun a => v.activeReset η n i (ρ (Prod.fst (order a)))

/-- Use the same reset for one marking throughout all its windows. -/
def hResetPorts (a : Fin N) : Bool → Equiv.Perm (bank₀).bank.Leg :=
  FixedPorts.resetPorts (X₀) M (Y₀) i (P * d i)
    ⟨FixedPorts.pad (pages) q, (bank₀).bank.W.gen.portLayout,
      FixedPorts.leg (pages) P d t (time₀) q i⟩ (v.activeReset η n i (ρ (Prod.fst (order a))))

set_option maxHeartbeats 400000 in
/-- The two initial pages, preparation, unprepared gates and the slot
schedule remain those of the arithmetic bank. -/
theorem hExpansion_arithmetic_reset {o n₁ d₁ : ℕ} [NeZero n₁] [NeZero d₁]
    (x : HExpansion ((bank₀).frame (fun a => (order a).2)) o n₁ d₁)
    (b : ∀ j, (p j).moving.Chart x.L) (χ : A → Bool ↪ x.L)
    (u : A → Air x.L x.K (M i × scalarPage s n i)) (last : GrowthBudget x.K x.e)
    (hprice : x.s = cutbackPrice η (fun j => (p j).moving) (fun j => (p j).scalar s)
      b χ x.ι n i last)
    (hmotion : ∀ a c, hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ x.ι
        (order a).1 c = (x.leaf a c).leaf.point x.js x.jc n₁ d₁ x.ι x.hζ) :
    x.banks (FixedPorts.issuedReset (X₀) M (Y₀) i P d (design₀)
      (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
      (fun l => (D.digits l).order) t (time₀)
      (fun a => u (order a).1) (actions)) =
    (arithmeticBanks η (fun j => (p j).moving) (fun j => (p j).scalar s) n M P d
      (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      i b χ x.ι u x.S last x.slot x.wind x.shift order).resetOutputs
        (hResetPorts v η s n M P d fit F q hc K hz D hw i order ρ) := by
  let H := FixedPorts.issuedReset (X₀) M (Y₀) i P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) t (time₀)
    (fun a => u (order a).1) (actions)
  let motion := fun a =>
    hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ x.ι (order a).1
  suffices x.banks H = FixedPorts.assemble x.ι x.S
      (cutbackPrice η (fun j => (p j).moving) (fun j => (p j).scalar s) b χ x.ι n i last)
      x.slot x.wind x.shift (fun a =>
        FixedPorts.pack (FixedPorts.window (pages) P d (design₀)
          (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
          (fun l => (D.digits l).order) i (order a).2 t (time₀) (motion a) (H a))) from this
  rw [← hprice]
  exact FixedPorts.banks_of_motion (X₀) M (Y₀) P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) i t (time₀) (fun a => (order a).2) x H motion hmotion

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
