import SectionConjecture.LogBound.PriceChange.MotionBudget
import SectionConjecture.LogBound.PriceChange.PhysicalBanks
import SectionConjecture.LogBound.PriceChange.PhysicalLast

/-!
# The paid units of a physical panel

Trmean 53–76 and 190–222, Proof-TemplateProducts §§4–6. Fix the
descended pair at each moving slot and the two final actions in the
same bank. Their budget applies before the window is chosen. At an
issued port, read the moving and scalar leaves on its restrictions
and the terminal action on the transport and scalar register.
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
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance pairedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {I A J L H B M : Type} [Fintype I] [Field A] [Fintype J] [Field L] [NumberField L]
    [Fintype H] [Field B] [Fintype M] [DecidableEq M] (ρ : j.M i ≃ M)
    (js jc : I) (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : Slot (LeafPlacement.layout m) → Air I A (c.X i))
    (h : Slot (LeafPlacement.layout m') → Air H B (c.Y i))
    (u : Air J L ((j.M ◇ c.Y.post) i))

/-- Issue the paired leaves and the terminal action on the same bank.
Only the latter uses the transport register. -/
def pairedUnits : Units v hS i J L where
  moving := v.panelMotion hS i ρ js jc φ χ ψ ξ ι g h
  last := v.panelLast hS i u

local notation "bank₀" => v.pairedUnits hS i ρ js jc φ χ ψ ξ ι g h u

variable {a : I → ℕ+} {b : H → ℕ+} {e : J → ℕ+}
    {s : GrowthBudget L a} {s' : GrowthBudget L b}
    (he : e ∘ ψ = a) (he' : e ∘ ξ = b)
    (hg : ∀ l, Stored ι s (upU φ (g l))) (hh : ∀ l, Stored ι s' (upU χ (h l)))

include he he' hg hh

/-- The two estimates for `physical_fits` are the motion and last
fields of the paid row at any window. -/
theorem pairedUnits_paid {price : GrowthBudget L e}
    (hle : (s.rename ψ e).merge (s'.rename ξ e) ≤ price)
    (hu : price.Carries u) (pp : Fin P) :
    ((bank₀).row pp).Paid price := by
  have hs := v.panelMotion_spec hS i ρ js jc φ χ ψ ξ ι g h he he' hg hh
  exact (bank₀).paid pp price (fun l => (hs.2 l).up hle) (v.panelLast_carries hS i u hu)

local notation "DFT₀" => (dftGate (fun i => P * c.w.m i) ⨷ idG :
  beltP P c.w.m ◇ j.X ⇝ beltP P c.w.m ◇ j.X)
local notation "U₀" => (fun l => invG DFT₀ ⨟ j.motion l ⨟ DFT₀)

/-- The `hu` and `hlast` inputs of `physical_windows` at a common port.
The scalar terminal gate acts on the first term as in `slicePanel`.
The second term has the identity gate. -/
theorem pairedUnits_eval [DecidableEq I]
    (p₀ : Port J L .arch) (σ : qbar →+* ℂ) (hj : js ≠ jc) (hp : p₀.σ = σ.comp ι)
    {x : Port I A .arch} {y : Port H B .arch}
    (hx : x = ⟨σ.comp φ, p₀.z ∘ ψ⟩) (hy : y = ⟨σ.comp χ, p₀.z ∘ ξ⟩)
    (hg' : ∀ l, ReadsBelt c (j.src l) j.θ z i js jc x (g l))
    (hh' : ∀ l, Reads y (h l) ((j.g l).mat i) ((j.g l).back i))
    (G : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hG : G.mat i = p₀.evalM u.val) :
    (∀ l, AbsoluteGate p₀.σ p₀.z ((bank₀).moving l) ∧
      (invG assocG ⨟ (U₀ l ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ j.register ⇝ _).mat i =
        (p₀.evalM ((bank₀).moving l).val).submatrix (v.leg hS i) (v.leg hS i)) ∧
    ∀ b : Bool, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
      p₀ (v.leg hS i) (if b then idG else (idG ⨷ G) ⨷ idG) ((bank₀).last b) := by
  have hs := v.panelMotion_spec hS i ρ js jc φ χ ψ ξ ι g h he he' hg hh
  exact ⟨v.motion_eval hS i ρ (bank₀).moving p₀ φ χ ψ ξ ι σ g h hj hp hx hy hs.1 hg' hh',
    v.panelLast_eval hS i u p₀ G hu hG⟩

end
end SectionConjecture.LogBound.PriceChange.Columns.Charts
