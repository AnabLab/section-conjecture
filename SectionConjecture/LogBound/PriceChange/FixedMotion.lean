import SectionConjecture.LogBound.PriceChange.MotionBudget
import SectionConjecture.LogBound.PriceChange.PaddedPorts
import SectionConjecture.LogBound.PriceChange.FixedWindow

/-!
# Moving and scalar units on prescribed ports

Trwindow 209–221 and trmean 53–76. The belt order, the empty
transport register and the passive copies are specified before
the paired unit is evaluated on a marked sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open VolumeComparison Puiseux Groups FullRows LeafLinks
open scoped Classical

namespace FixedPorts

variable {δ : Type} (X Z Y : Reg δ) (i : δ) (n : ℕ) [NeZero n]
    {I A J L H B M : Type} [Fintype I] [Field A] [Fintype J] [Field L]
    [Fintype H] [Field B] [Fintype M] [DecidableEq M] (ρ : Z i ≃ M)
    (js jc : I) (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : Air I A (X i)) (h : Air H B (Y i))

/-- A single paired motion at an arithmetic address. -/
def motion (a : Padded (X.prod (Z.prod Y)) i n) : (Block a.2.1 J L)ˣ :=
  downU ι (jointPump n (Equiv.refl (X i)) (Equiv.prodCongr ρ (Equiv.refl (Y i)))
    js jc a.2.2 φ χ ψ ξ g (glTens ((1 : Air H B M), h)))

variable {X Z Y i n}

omit [Fintype I] [Fintype J] [Fintype H] in
theorem motion_cast {a b : Padded (X.prod (Z.prod Y)) i n} (he : a = b)
    (e : (Block a.2.1 J L)ˣ = (Block b.2.1 J L)ˣ) :
    motion X Z Y i n ρ js jc φ χ ψ ξ ι g h a =
      cast e.symm (motion X Z Y i n ρ js jc φ χ ψ ξ ι g h b) := by
  subst b
  rfl

end FixedPorts

namespace Columns.Charts

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open scoped Alphabet Classical

local instance arithmeticMotionSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {I A J L H B M : Type} [Fintype I] [Field A] [Fintype J] [Field L]
    [Fintype H] [Field B] [Fintype M] [DecidableEq M] (ρ : j.M i ≃ M)
    (js jc : I) (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : Slot (LeafPlacement.layout m) → Air I A (c.X i))
    (h : Slot (LeafPlacement.layout m') → Air H B (c.Y i))

variable {ε : ℝ} (hε : c.F.W.eps i = ε)

local notation "B₀" => pairDesign fit F q hc K hz
local notation "raw₀" => FixedPorts.bank j.X.toReg P c.w.m t ε q i
local notation "rawLeg₀" => FixedPorts.leg j.X.toReg P c.w.m t ε q i

omit [Fintype I] [Fintype J] [Fintype H] in
/-- The descent of the paired units takes place in precisely the
prescribed arithmetic block ring. -/
theorem fixed_motion (l : (B₀).I) :
    v.panelMotion hS i ρ js jc φ χ ψ ξ ι g h l =
      cast (fixed_blocks hS i v hε J L).symm
        (FixedPorts.motion c.X.toReg j.M.toReg c.Y.toReg i (P * c.w.m i)
          ρ js jc φ χ ψ ξ ι (g l.1) (h l.2)
          ⟨FixedPorts.pad j.X.toReg q, (raw₀).W.gen.portLayout, rawLeg₀⟩) :=
  FixedPorts.motion_cast (X := c.X.toReg) (Z := j.M.toReg) (Y := c.Y.toReg)
    ρ js jc φ χ ψ ξ ι (g l.1) (h l.2)
    (FixedPorts.physical_padded (c := c) (B₀)
      j.motion v.agree v.system v.warm v.D v.cf v.π t hS i hε)
    (fixed_blocks hS i v hε J L)

end Columns.Charts
end
end SectionConjecture.LogBound.PriceChange
