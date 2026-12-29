import SectionConjecture.LogBound.PriceChange.RayLayout
import SectionConjecture.LogBound.PriceChange.ArithmeticBanks
import SectionConjecture.LogBound.PriceChange.FrameBank

/-!
# One arithmetic preparation at every H marking

Trmean 23–35, 190–206 and 224–268. The moving evaluation and the scalar
embedding can change. The two invoices, input expressions and the complete
digit layout are chosen before the family of readings. The output reset
belongs to the terminal action, outside this preparation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance hLayoutSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

/-- The evaluation data of one occurrence. In particular, the moving
family on its marked sheet is allowed to change. -/
structure HRead where
  ℓ : PrescribedBranch ℂ
  σ : qbar →+* ℂ
  r : Family ι v.p ℓ σ

namespace HRead

variable {v} (a : HRead v)

/-- Retain the unposted moving pattern and its plan. -/
def moving : Moving ι k J α := { v with ℓ := a.ℓ, σ := a.σ, r := a.r }

/-- Change the archimedean reading of the fixed scalar program. -/
def scalar : Program k η' J α := { s with σ := a.σ }

end HRead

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

/-- The bank depends only on the original two pages, layout and schedule. -/
def hBank : HSlots.WindowBank (design₀) P :=
  FixedPorts.issuedBank (X₀) M (Y₀) P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) i t (time₀)

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

/-- The unprepared moving action at one occurrence. It still uses
the two actual chart units and the two axes of the marking. -/
def hMotion (j : A) (l : (design₀).I) :
    (Block (bank₀).bank.W.gen.portLayout Y L)ˣ :=
  FixedPorts.motion (X₀) M (Y₀) i (P * d i) (Equiv.refl _) ((b j).axis true)
    ((b j).axis false) (RingHom.id qbar) s.φ (Function.Embedding.refl _) (χ j) φ
    ((p j).moving.chartUnits η (b j) n i hm l.1) (s.chartUnits n i hm' l.2)
    ⟨FixedPorts.pad ((X₀).prod (M.prod (Y₀))) q, (bank₀).bank.W.gen.portLayout,
      FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i⟩

set_option maxHeartbeats 400000 in
/-- Use the common preparation and read the cuts at the second
projection of the original order. The scalar and moving charges,
slot numbering and last units are unchanged. -/
theorem arithmeticBanks_at_H :
    arithmeticBanks η (fun j => (p j).moving) (fun j => (p j).scalar s) n M P d
      (fun _ => hm) (fun _ => hm') fit F q hc K hz
      (fun _ => D) (fun _ => hw) i b χ φ u S last slot wind shift order =
    FixedPorts.assemble φ S (cutbackPrice η (fun j => (p j).moving) (fun j => (p j).scalar s)
      b χ φ n i last) slot wind shift (fun a =>
      let pp := (order a).2
      FixedPorts.pack (b := (bank₀).bank)
        ⟨⟨hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ φ (order a).1,
          (bank₀).prep pp⟩, (FixedPorts.issuedLast (X₀) M (Y₀) P d (design₀)
            (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
            (fun l => (D.digits l).order) i t (time₀)
            (fun a => u (order a).1)) a, (bank₀).present pp, (bank₀).future pp,
          (bank₀).disjoint pp⟩) := rfl

set_option maxHeartbeats 400000 in
/-- Identify the complete arithmetic array from the price and the
unprepared point gates. No agreement of different markings is required. -/
theorem hExpansion_arithmetic {n₁ d₁ : ℕ} [NeZero n₁] [NeZero d₁]
    (x : HExpansion ((bank₀).frame (fun a => (order a).2)) o n₁ d₁)
    (b : ∀ j, (p j).moving.Chart x.L) (χ : A → Bool ↪ x.L)
    (u : A → Air x.L x.K (M i × scalarPage s n i)) (last : GrowthBudget x.K x.e)
    (hprice : x.s = cutbackPrice η (fun j => (p j).moving) (fun j => (p j).scalar s)
      b χ x.ι n i last)
    (hmotion : ∀ a c, hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ x.ι
        (order a).1 c = (x.leaf a c).leaf.point x.js x.jc n₁ d₁ x.ι x.hζ) :
    x.banks (FixedPorts.issuedLast (X₀) M (Y₀) P d (design₀)
      (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
      (fun l => (D.digits l).order) i t (time₀) (fun a => u (order a).1)) =
    arithmeticBanks η (fun j => (p j).moving) (fun j => (p j).scalar s) n M P d
      (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      i b χ x.ι u x.S last x.slot x.wind x.shift order := by
  rw [arithmeticBanks_at_H, ← hprice]
  exact FixedPorts.banks_of_motion (X₀) M (Y₀) P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) i t (time₀) (fun a => (order a).2) x _
    (fun a => hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ x.ι (order a).1)
    hmotion

open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

set_option maxHeartbeats 400000 in
/-- Select a single layout before the readings, with all reference
and menu identities on the evaluation of every marked sheet. -/
theorem exists_hLayout (hk : 0 < k)
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (E : Z ≃ v.Y × s.Y)
    (ray : FlagMetric.RayCharts Z) (time δ : ℕ)
    {left right : ResidueForm} (hd : ray.depth = δ)
    (hl : v.prep.anc.form = left) (hr : s.prep.anc.form = right)
    {T : ℝ} (fit₁ : Fits (Sum.elim (pairSites 1 m m') r) T) (pick : R)
    (hp : r pick = jointWidths (FlagMetric.RayCharts.form J (time * ScaleCap.width) δ)
      left right ()) :
    ∃ a : DigitLayout (X₀) M (Y₀) (pairSites k m m') (fun i => (r i).map (k * ·)),
      ∀ z : HRead v,
      a.Represents (menuPair (counter k (melodies k η) n) (counter k (melodies k η') n)
        z.moving.prep.meal (z.scalar s).prep.meal hm hm') pick
        (rayReference k (pageLen Nat.succ n) (melodies k η n) (melodies k η' n)
          z.moving.prep (z.scalar s).prep E ray J time) := by
  obtain ⟨a, ha⟩ := ray_layout hk (pageLen Nat.succ n) (melodies k η n) (melodies k η' n)
    M v.prep s.prep hm hm' E ray J time hd hl hr fit₁ pick hp
  exact ⟨a, fun _ => ha⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
