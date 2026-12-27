import SectionConjecture.LogBound.PriceChange.FixedPair
import SectionConjecture.LogBound.PriceChange.PhysicalReset
import SectionConjecture.LogBound.PriceChange.ArithmeticWindow

/-!
# The full arithmetic row on the nominated moving axes

Trwindow 209–221 and trmean 23–35. Keep the initial motion in the
internal chart and change the moving axes in the last action only.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open VolumeComparison Puiseux Groups FullRows LeafLinks
open scoped Classical

namespace FixedPorts

variable {δ : Type} (X Z Y : Reg δ) (P : ℕ) [NeZero P] (m : δ → ℕ) [∀ i, NeZero (m i)]
    (D : OperandLetters.Design)
    (A : ∀ l, Fin (D.g l) → Reg δ) (cf : ∀ l j i, GHZ.Config (A l j i))
    (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ j, A l j i)
    (i : δ) (pp : Fin P) (t ε : ℝ)
    {I F J L H B : Type} [Fintype I] [Field F] [Fintype J] [Field L] [NumberField L]
    [Fintype H] [Field B] (js jc : I) (φ : F →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : D.I → Air I F (X i)) (h : D.I → Air H B (Y i))
    (u : Air J L (Z i × Y i))

local notation "pages" => X.prod (Z.prod Y)

/-- The moving permutation is padded together with the scalar unit. -/
def pairedReset (ρ : Equiv.Perm (X i)) : Packed D J L :=
  let p : Padded (pages) i (P * m i) :=
    ⟨pad (pages) D.q, (bank (pages) P m t ε D.q i).W.gen.portLayout,
      leg (pages) P m t ε D.q i⟩
  pack (window (pages) P m D A cf π i pp t ε
    (fun l => motion X Z Y i (P * m i) (Equiv.refl _) js jc φ χ ψ ξ ι (g l) (h l) p)
    (resetLast X Z Y i (P * m i) p ρ u))

end FixedPorts

namespace Columns.Charts

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance resetPairSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {I A J L H B : Type} [Fintype I] [Field A] [Fintype J] [Field L] [NumberField L]
    [Fintype H] [Field B]
    (js jc : I) (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : Slot (LeafPlacement.layout m) → Air I A (c.X i))
    (h : Slot (LeafPlacement.layout m') → Air H B (c.Y i))
    (u : Air J L ((j.M ◇ c.Y.post) i))

variable (ρ : ∀ l, Equiv.Perm (c.X l)) {ε : ℝ} (hε : c.F.W.eps i = ε) (pp : Fin P)

local notation "B₀" => pairDesign fit F q hc K hz

set_option maxHeartbeats 400000 in
include hε in
omit [Fintype I] [Fintype H] in
/-- Compare the row on the sampled panel and the arithmetic row
with the same output change on every copy of the belt. -/
theorem fixed_reset_pair :
    FixedPorts.pack (v.physicalWindow hS i pp
      (v.panelMotion hS i (Equiv.refl _) js jc φ χ ψ ξ ι g h) (v.panelReset hS i ρ u)) =
      FixedPorts.pairedReset c.X.toReg j.M.toReg c.Y.toReg P c.w.m (B₀)
        (fun l j => (v.D l j).toReg) v.cf v.π i pp t ε js jc φ χ ψ ξ ι
        (fun l => g l.1) (fun l => h l.2) u (ρ i) := by
  rw [funext (v.fixed_motion hS i (Equiv.refl _) js jc φ χ ψ ξ ι g h hε),
    funext (v.fixed_reset hS i ρ u hε)]
  exact fixed_window hS i v hε pp _ _

end Columns.Charts
end
end SectionConjecture.LogBound.PriceChange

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

local instance resetArithmeticRowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J ε η' : ℝ} (v : Moving ι k J ε) (η : ℝ) (s : Program k η' J ε) (n : ℕ)

variable (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (A : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ) (pp : Fin P) (pace : ℝ)
    {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    (b : v.Chart Y) (ξ : Bool ↪ Y) (φ : L →+* qbar)
    (u : Air Y L (M i × scalarPage s n i))

/-- Fix the moving change at the assigned arithmetic day. -/
def arithmeticResetRow (ρ : Equiv.Perm (v.page η n i)) :
    FixedPorts.Packed (pairDesign fit F q hc K hz) Y L :=
  FixedPorts.pairedReset (v.page η n) M (scalarPage s n) P d (pairDesign fit F q hc K hz)
    (fun l => (A.digits l).padded) (fun l => (A.digits l).config hw)
    (fun l => (A.digits l).order) i pp t pace (b.axis true) (b.axis false)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) ξ φ
    (fun l => v.chartUnits η b n i hm l.1) (fun l => s.chartUnits n i hm' l.2) u ρ

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
