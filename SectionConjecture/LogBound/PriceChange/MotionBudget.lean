import SectionConjecture.LogBound.LeafLinks.ScalarPad
import SectionConjecture.LogBound.PriceChange.PhysicalPump

/-!
# Moving units and their budget on a physical panel

Trwindow 209–221, trmean 53–76 and Proof-TemplateProducts §§4–6.
Keep the scalar transport register idle, combine the two leaf units
in the variables of the bank, then descend in its port numbering.
Both the reading and the coefficient estimate use this same family.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.Columns.Charts

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open scoped Alphabet Classical

local instance panelSky : InterpolationSystem := recovery.sky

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

local notation "scalar" => (fun l => glTens ((1 : Air H B M), h l))
local notation "order₀" => Equiv.prodCongr ρ (Equiv.refl (c.Y i))
local notation "pair₀" => jointPump (P * c.w.m i) (Equiv.refl (c.X i)) order₀
  js jc (v.leg hS i) φ χ ψ ξ

/-- Descend the moving units of the panel with the prescribed variable
embeddings and the port order of the compiled bank. -/
def panelMotion (l : (pairDesign fit F q hc K hz).I) :
    (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ :=
  downU ι (pair₀ (g l.1) (scalar l.2))

variable [NumberField L] {a : I → ℕ+} {b : H → ℕ+} {e : J → ℕ+}
    {s : GrowthBudget L a} {s' : GrowthBudget L b}
    (he : e ∘ ψ = a) (he' : e ∘ ξ = b)
    (hg : ∀ l, Stored ι s (upU φ (g l))) (hh : ∀ l, Stored ι s' (upU χ (h l)))

local notation "u₀" => v.panelMotion hS i ρ js jc φ χ ψ ξ ι g h
local notation "budget₀" => GrowthBudget.merge (s.rename ψ e) (s'.rename ξ e)

include he he' hg hh

/-- The exact lift required by `motion_eval` and the joint budget for
all pairs. Padding the scalar on the left preserves its original budget. -/
theorem panelMotion_spec :
    (∀ l, upU ι (u₀ l) = pair₀ (g l.1) (scalar l.2)) ∧
      ∀ l, (budget₀).Carries (u₀ l) := by
  have hs (l : (pairDesign fit F q hc K hz).I) :
      Stored ι budget₀ (pair₀ (g l.1) (scalar l.2)) :=
    jointPump_stored (P * c.w.m i) (Equiv.refl (c.X i)) order₀ js jc (v.leg hS i)
      φ χ ψ ξ (g l.1) (scalar l.2) he he' (hg l.1) (scalarPad_stored M (hh l.2))
  exact ⟨fun l => (hs l).upU_downU, fun l => (hs l).carries⟩

/-- Use any panel budget above the merged leaf budget. Increasing
the allowance leaves the lift of every moving unit unchanged. -/
theorem exists_motion {price : GrowthBudget L e} (hle : budget₀ ≤ price) :
    ∃ u : (pairDesign fit F q hc K hz).I → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ,
      (∀ l, upU ι (u l) = pair₀ (g l.1) (scalar l.2)) ∧ ∀ l, price.Carries (u l) := by
  have h₀ := v.panelMotion_spec hS i ρ js jc φ χ ψ ξ ι g h he he' hg hh
  exact ⟨u₀, h₀.1, fun l => (h₀.2 l).up hle⟩

end
end SectionConjecture.LogBound.PriceChange.Columns.Charts
