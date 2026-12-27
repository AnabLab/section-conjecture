import SectionConjecture.LogBound.PriceChange.PaddedPorts
import SectionConjecture.LogBound.PriceChange.FixedWindow
import SectionConjecture.LogBound.PriceChange.PhysicalLast

/-!
# Terminal gates on the arithmetic bank

Trmean 22–31 and 190–222. Pad the prescribed action on the
transport and scalar registers by identities on the moving page,
the amplifier and the belt. The other last gate is the identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit Window FullRows
open scoped Classical

variable {J L : Type} [Field L]

namespace FixedPorts

variable {δ : Type} (X Z Y : Reg δ) (i : δ) (n : ℕ) (u : Air J L (Z i × Y i))

/-- The two terminal units before choosing a chart or any prices. -/
def last (a : Padded (X.prod (Z.prod Y)) i n) (b : Bool) : (Block a.2.1 J L)ˣ :=
  if b then 1 else glReindex a.2.2 (glTens ((1 : Air J L (Fin n)),
    glTens (glTens ((1 : Air J L (X i)), u), (1 : Air J L (a.1 i)))))

variable {X Z Y i n}

theorem last_cast {a a' : Padded (X.prod (Z.prod Y)) i n} (h : a = a')
    (e : (Block a.2.1 J L)ˣ = (Block a'.2.1 J L)ˣ) (b : Bool) :
    last X Z Y i n u a b = cast e.symm (last X Z Y i n u a' b) := by
  subst a'
  rfl

end FixedPorts

namespace Columns.Charts

open OAI.Analysis.Harmonic CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet Classical

local instance fixedLastSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    (u : Air J L ((j.M ◇ c.Y.post) i))
    {ε : ℝ} (hε : c.F.W.eps i = ε)

local notation "raw₀" => FixedPorts.bank j.X.toReg P c.w.m t ε q i
local notation "rawLeg₀" => FixedPorts.leg j.X.toReg P c.w.m t ε q i

/-- The transported arithmetic last gates are the gates on the compiled
bank at this pace, for both directions of the window. -/
theorem fixed_last (b : Bool) :
    v.panelLast hS i u b =
      cast (fixed_blocks hS i v hε J L).symm
        (FixedPorts.last c.X.toReg j.M.toReg c.Y.toReg i (P * c.w.m i) u
          ⟨FixedPorts.pad j.X.toReg q, (raw₀).W.gen.portLayout, rawLeg₀⟩ b) :=
  FixedPorts.last_cast (X := c.X.toReg) (Z := j.M.toReg) (Y := c.Y.toReg) u
    (FixedPorts.physical_padded (c := c) (pairDesign fit F q hc K hz)
      j.motion v.agree v.system v.warm v.D v.cf v.π t hS i hε)
    (fixed_blocks hS i v hε J L) b

end Columns.Charts
end
end SectionConjecture.LogBound.PriceChange
