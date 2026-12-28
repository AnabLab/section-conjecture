import SectionConjecture.LogBound.PriceChange.RcvAtoms
import SectionConjecture.LogBound.PriceChange.RcvData

/-!
# The same point and frozen gates in the matched internal row

Use the physical forward map for ia and the common index for ic.
Both orderings enter the result. The lead's two terminal units are free.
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

local instance receiverForwardSky : InterpolationSystem := recovery.sky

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

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

variable {A' Y' L' : Type} [Fintype A'] [Fintype Y'] [Field L'] [NumberField L']
    (p' : A' → HRead v) (b' : ∀ j, (p' j).moving.Chart Y')
    (χ' : A' → Bool ↪ Y') (φ' : L' →+* qbar)
    (u' : A' → Air Y' L' (M i × scalarPage s n i))
    {depth' : Y' → ℕ+} (S' : Y' → ℝ) (last' : GrowthBudget L' depth')
    (slot' : Y' ↪ Fin o) (wind' : Y' → ℕ+) (shift' : Y' → Circle)
    (order' : Fin N ≃ A' × Fin P)
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

local notation "arc₀" =>
    arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i b χ φ u S last slot wind shift order
local notation "common₀" =>
    arithmeticBanks η (fun j => HRead.moving (p' j)) (fun j => HRead.scalar s (p' j))
      n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      i b' χ' φ' u' S' last' slot' wind' shift' order'

open PadicSchanuel.LocalWeights

variable [DecidableEq Y] [DecidableEq Y'] {p₀ : ℕ} [Fact p₀.Prime] [HasFullValueGroup]
    (ia ic : Fin N)

local notation "addrA" => (Prod.fst (order ia))
local notation "addrC" => (Prod.fst (order' ic))
local notation "La" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ addrA
local notation "Lc" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p' b' χ' addrC

set_option maxHeartbeats 400000 in
/-- A receiver reading at the physical arc position gives exactly the
frozen gates of the common grid sheet, with its original point family. -/
theorem receiver_on_two_lists
    (E : LocalPriceExtension p₀) (σ : qbar →+* ℂ_[p₀])
    (y : Y → ℂ_[p₀]) (z : Y' → ℂ_[p₀])
    {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Q ≃ (bank₀).bank.Leg)
    (V : (design₀).α → (Matrix Q Q ℂ)ˣ)
    (same : (order ia).2 = (order' ic).2)
    (δ price : ℝ) (dir : Bool) {ω : ℂ_[p₀]} (hω : IsPrimitiveRoot ω (P * d i))
    (tags : ∀ t, AbsoluteM σ y (((p addrA).moving.chartTags η (b addrA).wire n i) t).val ∧
      AbsoluteM σ z (((p' addrC).moving.chartTags η (b' addrC).wire n i) t).val ∧
      ∀ j : Fin (P * d i),
        evalM σ (FourierPump.phase ((b addrA).axis true) ((b addrA).axis false)
          (P * d i) 1 ω 1 y j 0)
          (((p addrA).moving.chartTags η (b addrA).wire n i) t).val =
        evalM σ (FourierPump.phase ((b' addrC).axis true) ((b' addrC).axis false)
          (P * d i) 1 ω 1 z j 0)
          (((p' addrC).moving.chartTags η (b' addrC).wire n i) t).val)
    (hs : y ∘ χ addrA = z ∘ χ' addrC)
    (hs₀ : ∀ t, AbsoluteM (σ.comp s.φ) (z ∘ χ' addrC) (s.chartUnits n i hm' t).val)
    (sta : ∀ l, Stored φ (arc₀).s (((La) l).gate ((b addrA).axis true) ((b addrA).axis false)
      1 1 φ IsPrimitiveRoot.one))
    (stc : ∀ l, Stored φ' (common₀).s (((Lc) l).gate ((b' addrC).axis true) ((b' addrC).axis false)
      1 1 φ' IsPrimitiveRoot.one))
    (ha : ∀ l, AbsoluteM (σ.comp φ) y ((((arc₀).row ia).placement).gates l).val)
    (ha' : ∀ l, AbsoluteM (σ.comp φ) y ((((arc₀).row ia).placement).gates l).inv)
    (hc₁ : ∀ l, AbsoluteM (σ.comp φ') z ((((common₀).internal.row ic).placement).gates l).val)
    (hc' : ∀ l, AbsoluteM (σ.comp φ') z ((((common₀).internal.row ic).placement).gates l).inv)
    (hV : ∀ l : (design₀).α, V l = frozenUnit E (σ.comp φ) y ρ
      ((((arc₀).row ia).placement).gates l)
        (ha l) (ha' l)) :
    letI a := (arc₀).row ia
    letI c := (common₀).internal.row ic
    (c.gridSheet p₀ δ price dir).data =
      ⟨(bank₀).bank.W.gen.portLayout, Address (design₀).I (design₀).q,
        Address (design₀).J (design₀).q, alignTerm p₀ δ ((design₀).pair.term price (!dir)),
        alignTerm p₀ δ ((design₀).pair.term price dir), c.placement.point, a.placement.ref,
        1, 1, a.present, a.future, (bank₀).bank.sites,
        ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩,
        align p₀ δ ((design₀).pair.radius price (!dir)),
        align p₀ δ ((design₀).pair.radius price dir)⟩ ∧
    ∀ l : (design₀).α, V l = frozenUnit E (σ.comp φ') z ρ
      ((((common₀).internal.row ic).placement).gates l)
        (hc₁ l) (hc' l) :=
  ⟨arithmeticBanks_common_grid v η s n M P d hm hm' fit F q hc K hz D hw i
    p b χ φ u S last slot wind shift order p' b' χ' φ' u' S' last' slot' wind' shift' order'
    ia ic same p₀ δ price dir,
   hMotion_at_receiver v η s n M P d hm hm' fit F q hc K hz D hw i
    p b χ φ p' b' χ' φ' addrA addrC (order' ic).2 E σ y z ρ V hω tags hs hs₀
    sta stc ha ha' hc₁ hc' hV⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
