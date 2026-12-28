import SectionConjecture.LogBound.LeafLinks.JointPoint
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.TraceCharts.LeafVariables

/-!
# Point leaves for the collected H menus

Trmean 23–35. Keep the two collected gates and the complete moving
frequency register. Read the scalar unit in its two original variables.
The position chooses the two charts. The unprepared gate is calculated
before reading the window and the template permutation.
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

local instance hCollectSky : InterpolationSystem := recovery.sky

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

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

/-- The full pair at the original marked position, before preparation. -/
def hLetter (j : A) (l : (design₀).I) : PointLeaf 1 1 Y (bank₀).bank.Leg :=
  jointPoint (P * d i) (Equiv.refl ((X₀) i))
    ((Equiv.refl (M i)).prodCongr (Equiv.refl ((Y₀) i)))
    ((b j).axis true) ((b j).axis false)
    (FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) (χ j)
    ((p j).moving.chartUnits η (b j) n i hm l.1)
    (glTens ((1 : Air Bool s.K (M i)), s.chartUnits n i hm' l.2))

set_option maxHeartbeats 400000 in
omit [Fintype A] [NumberField L] in
/-- The price comparison uses the same unprepared gate as the trace. -/
theorem hLetter_point (j : A) (l : (design₀).I) :
    (hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ j l).point
      ((b j).axis true) ((b j).axis false) 1 1 φ IsPrimitiveRoot.one =
    hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ φ j l := by
  apply congrArg (downU φ)
  exact jointPoint_gate (P * d i) (Equiv.refl ((X₀) i))
    ((Equiv.refl (M i)).prodCongr (Equiv.refl ((Y₀) i)))
    ((b j).axis true) ((b j).axis false)
    (FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) (χ j)
    ((p j).moving.chartUnits η (b j) n i hm l.1)
    (glTens ((1 : Air Bool s.K (M i)), s.chartUnits n i hm' l.2)) φ

omit [Fintype A] in
/-- Different positions and different expansion alphabets use the same
registers, scalar series and port bijection for each letter. -/
theorem hLetter_inVariables {A' Y' : Type} [Fintype Y'] (p' : A' → HRead v)
    (b' : ∀ j, (p' j).moving.Chart Y') (χ' : A' → Bool ↪ Y')
    (j : A) (j' : A') (l : (design₀).I) :
    let x := hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ j l
    let y := hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p' b' χ' j' l
    x.inVariables y.ψM y.ψS y.gM x.gS = y := rfl

private theorem reads_of_motion {T : OperandLetters.Design} (f : HFrame T N) (a : Fin N)
    (W : OperandSheets.Window T (f.B a) Y L) (price : ℝ) (dir : Bool) (js jc : Y)
    (x : T.I → PointLeaf 1 1 Y (f.B a).Leg)
    (hm : ∀ l, W.placement.motion l = (x l).point js jc 1 1 φ IsPrimitiveRoot.one)
    (hp : W.placement.prep = f.prep a) :
    (f.shape a).Reads js jc 1 1 φ IsPrimitiveRoot.one (fun c => x c.1)
      (W.sheet price dir).data := by
  obtain ⟨⟨motion, prep⟩, last, pr, fu, dis⟩ := W
  change prep = f.prep a at hp
  have h : motion = fun l => (x l).point js jc 1 1 φ IsPrimitiveRoot.one := funext hm
  subst motion prep
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

set_option maxHeartbeats 400000 in
/-- Every marked position, with both operands in either order, reads
the two collected menus at the original window. The terminal units
need no equality with those of another marking. -/
theorem arithmeticBanks_reads (a : Fin N) (price : ℝ) (dir : Bool) :
    let j := (order a).1
    letI U := arithmeticBanks η (fun j => (p j).moving) (fun j => (p j).scalar s) n M P d
      (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      i b χ φ u S last slot wind shift order
    letI shape := ((bank₀).frame (fun a => (order a).2)).shape a
    shape.Reads ((b j).axis true) ((b j).axis false) 1 1 φ IsPrimitiveRoot.one
      (fun l => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ j l.1)
      (((U.row a).sheet price dir).data) := by
  intro j
  let U := arithmeticBanks η (fun j => (p j).moving) (fun j => (p j).scalar s) n M P d
    (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i b χ φ u S last slot wind shift order
  exact reads_of_motion φ ((bank₀).frame (fun a => (order a).2)) a (U.row a) price dir
    ((b j).axis true) ((b j).axis false)
    (hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ j)
    (fun l => (hLetter_point v η s n M P d hm hm' fit F q hc K hz D hw i p b χ φ j l).symm) rfl

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
