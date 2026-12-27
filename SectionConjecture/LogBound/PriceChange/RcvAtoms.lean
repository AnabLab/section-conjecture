import SectionConjecture.LogBound.PriceChange.HCollect
import SectionConjecture.LogBound.PriceChange.RcvPages
import SectionConjecture.LogBound.LeafLinks.RcvJoint
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Frozen atoms of the two collected H windows

The matched arc position supplies the positive receiver reading.
Transfer that reading to the actual internal menu at the same window.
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

local instance receiverAtomSky : InterpolationSystem := recovery.sky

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

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open PadicSchanuel.LocalWeights OperandLetters

variable {A' Y' L' : Type} [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    [Field L'] [NumberField L'] (p' : A' → HRead v)
    (b' : ∀ j, (p' j).moving.Chart Y') (χ' : A' → Bool ↪ Y') (φ' : L' →+* qbar)
    (a : A) (c : A') (pp : Fin P)
    {p₀ : ℕ} [Fact p₀.Prime] [HasFullValueGroup]

local notation "La" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ a
local notation "Lc" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p' b' χ' c
local notation "Ua" => hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b χ φ a
local notation "Uc" => hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p' b' χ' φ' c

omit [Fintype A] in
set_option maxHeartbeats 400000 in
/-- Transfer all the frozen units, keeping the window and preparations fixed.
Use a = (ob (lists.forward i)).1, c = (oa i).1 and pp = (oa i).2. -/
theorem hMotion_at_receiver
    (E : LocalPriceExtension p₀) (σ : qbar →+* ℂ_[p₀])
    (y : Y → ℂ_[p₀]) (z : Y' → ℂ_[p₀])
    {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Q ≃ (bank₀).bank.Leg)
    (V : (design₀).α → (Matrix Q Q ℂ)ˣ)
    {ω : ℂ_[p₀]} (hω : IsPrimitiveRoot ω (P * d i))
    (tags : ∀ t, AbsoluteM σ y (((p a).moving.chartTags η (b a).wire n i) t).val ∧
      AbsoluteM σ z (((p' c).moving.chartTags η (b' c).wire n i) t).val ∧
      ∀ j : Fin (P * d i),
        evalM σ (FourierPump.phase ((b a).axis true) ((b a).axis false) (P * d i) 1 ω 1 y j 0)
          (((p a).moving.chartTags η (b a).wire n i) t).val =
        evalM σ (FourierPump.phase ((b' c).axis true) ((b' c).axis false) (P * d i) 1 ω 1 z j 0)
          (((p' c).moving.chartTags η (b' c).wire n i) t).val)
    (hs : y ∘ χ a = z ∘ χ' c)
    (hs₀ : ∀ t, AbsoluteM (σ.comp s.φ) (z ∘ χ' c) (s.chartUnits n i hm' t).val)
    {ea : Y → ℕ+} {ec : Y' → ℕ+} {sa : GrowthBudget L ea} {sc : GrowthBudget L' ec}
    (sta : ∀ l, Stored φ sa (((La) l).gate ((b a).axis true) ((b a).axis false)
      1 1 φ IsPrimitiveRoot.one))
    (stc : ∀ l, Stored φ' sc (((Lc) l).gate ((b' c).axis true) ((b' c).axis false)
      1 1 φ' IsPrimitiveRoot.one))
    (ha : ∀ l, AbsoluteM (σ.comp φ) y
      ((⟨Ua, (bank₀).prep pp⟩ : Placement (design₀) (bank₀).bank.W.gen.portLayout Y L).gates l).val)
    (ha' : ∀ l, AbsoluteM (σ.comp φ) y
      ((⟨Ua, (bank₀).prep pp⟩ : Placement (design₀) (bank₀).bank.W.gen.portLayout Y L).gates l).inv)
    (hc₁ : ∀ l, AbsoluteM (σ.comp φ') z
      ((⟨Uc, (bank₀).prep pp⟩ : Placement (design₀)
        (bank₀).bank.W.gen.portLayout Y' L').gates l).val)
    (hc' : ∀ l, AbsoluteM (σ.comp φ') z
      ((⟨Uc, (bank₀).prep pp⟩ : Placement (design₀)
        (bank₀).bank.W.gen.portLayout Y' L').gates l).inv)
    (hV : ∀ l : (design₀).α, V l = frozenUnit E (σ.comp φ) y ρ
      ((⟨Ua, (bank₀).prep pp⟩ : Placement (design₀) (bank₀).bank.W.gen.portLayout Y L).gates l)
        (ha l) (ha' l)) :
    ∀ l : (design₀).α, V l = frozenUnit E (σ.comp φ') z ρ
      ((⟨Uc, (bank₀).prep pp⟩ : Placement (design₀)
        (bank₀).bank.W.gen.portLayout Y' L').gates l)
        (hc₁ l) (hc' l) := by
  refine common_atom_hV (M := (bank₀).bank.W.gen.portLayout)
    E ρ (σ.comp φ) (σ.comp φ') y z
      (⟨Ua, (bank₀).prep pp⟩ : Placement (design₀) (bank₀).bank.W.gen.portLayout Y L).point
      (⟨Uc, (bank₀).prep pp⟩ : Placement (design₀)
        (bank₀).bank.W.gen.portLayout Y' L').point
      (⟨Ua, (bank₀).prep pp⟩ : Placement (design₀) (bank₀).bank.W.gen.portLayout Y L).ref V
    ha ha' hc₁ hc' hV ?_
  intro addr
  let l := addr.1
  let π := (bank₀).prep pp (.inl l) addr.2
  obtain ⟨hg, hg', hm₀⟩ :=
    chartUnits_at_receiver v η n i (p a) (p' c) (b a) (b' c) σ y z hm hω tags l.1
  have hseed : AbsoluteM (σ.comp s.φ) (y ∘ χ a) (s.chartUnits n i hm' l.2).val := by
    rw [hs]
    exact hs₀ l.2
  have hp := frozen_jointPoint (P * d i)
    ((Equiv.refl (M i)).prodCongr (Equiv.refl ((Y₀) i)))
    (FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i)
    s.φ (glTens ((1 : Air Bool s.K (M i)), s.chartUnits n i hm' l.2))
    ((b a).axis true) ((b a).axis false) (χ a) ((p a).moving.chartUnits η (b a) n i hm l.1) φ
    ((b' c).axis true) ((b' c).axis false) (χ' c) ((p' c).moving.chartUnits η (b' c) n i hm l.1) φ'
    E σ y z ρ π hω ((b a).axis.injective.ne (by decide))
    ((b' c).axis.injective.ne (by decide)) hg hg' hm₀ hs
    (Puiseux.absoluteM_one.kron hseed) (sta l) (stc l)
  change (
    let Ga := ((La) l).point ((b a).axis true) ((b a).axis false) 1 1 φ IsPrimitiveRoot.one *
      glPerm (Puiseux Y L) π
    let Gc := ((Lc) l).point ((b' c).axis true) ((b' c).axis false) 1 1 φ' IsPrimitiveRoot.one *
      glPerm (Puiseux Y' L') π
    ∀ (a₁ : AbsoluteM (σ.comp φ) y Ga.val) (a₂ : AbsoluteM (σ.comp φ) y Ga.inv)
      (c₁ : AbsoluteM (σ.comp φ') z Gc.val) (c₂ : AbsoluteM (σ.comp φ') z Gc.inv),
      frozenUnit E (σ.comp φ) y ρ Ga a₁ a₂ =
      frozenUnit E (σ.comp φ') z ρ Gc c₁ c₂) at hp
  rw [hLetter_point, hLetter_point] at hp
  exact hp (ha (.point addr)) (ha' (.point addr)) (hc₁ (.point addr)) (hc' (.point addr))

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
