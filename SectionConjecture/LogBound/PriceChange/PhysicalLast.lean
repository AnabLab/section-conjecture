import SectionConjecture.LogBound.ArchOutput.Terminal
import SectionConjecture.LogBound.PriceChange.PhysicalPrep

/-!
# The two terminal units of a physical panel

Trmean 22–31 and 190–222, Proof-TemplateProducts §§5–6.
Extend the transport and scalar action across the moving register,
amplifier copies and frequency belt before using the numbering of
the compiled bank. The second operand has the identity action.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Matrix OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit Window FullRows ArchOutput
open scoped Kronecker

variable {J L : Type} [Fintype J] [Field L]

/-- Transport a replicated last action to the actual bank ports. -/
theorem ArchOutput.LastAt.relabel {α : Type} {W : Env α} {X : ThermalReg W.thermalScale}
    {i : α} {n : ℕ} {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {p : Port J L .arch} {r : Fin n × X i ≃ Y} {T : X ⇝ X} {U : Air J L Y}
    (h : LastAt p r T U) (e : Y ≃ Z) :
    LastAt p (r.trans e) T (glReindex e U) := by
  have ha : AbsoluteGate p.σ p.z U := ⟨h.1, h.2.1⟩
  refine ⟨(ha.reindex e).1, (ha.reindex e).2, ?_⟩
  rw [h.2.2, glReindex_val, Port.evalM_reindex]
  ext a b
  simp [Matrix.reindex_apply]

namespace PriceChange.Columns.Charts

open OAI.Analysis.Harmonic CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet Classical

local instance lastSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    (u : Air J L ((j.M ◇ c.Y.post) i))

local notation "moving" => (1 : Air J L (c.X i))
local notation "copies" => (1 : Air J L (ampR j.X q i))
local notation "belt₀" => (1 : Air J L (Fin (P * c.w.m i)))
local notation "active" => glTens (glTens (moving, u), copies)

/-- Only the transport modes and scalar page see the terminal action.
The whole unit is written in the port numbering of the physical bank. -/
def panelLast (b : Bool) : (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ :=
  if b then 1 else glReindex (v.leg hS i) (glTens (belt₀, active))

/-- The scalar budget already carries both issued terminal gates.
The identity factors and the port equivalence add no cost. -/
theorem panelLast_carries [NumberField L] {depth : J → ℕ+} {s : GrowthBudget L depth}
    (hu : s.Carries u) (b : Bool) : s.Carries (v.panelLast hS i u b) := by
  cases b
  · have hm : (0 : GrowthBudget L depth).Carries moving := GrowthBudget.carries_one _
    have hc : (0 : GrowthBudget L depth).Carries copies := GrowthBudget.carries_one _
    have hf : (0 : GrowthBudget L depth).Carries belt₀ := GrowthBudget.carries_one _
    have h := (hf.kron ((hm.kron hu).kron hc)).reindex (v.leg hS i)
    simp only [GrowthBudget.merge_zero, GrowthBudget.zero_merge] at h
    exact h
  · exact s.carries_one

/-- The terminal evaluations required by `physical_windows` for
the two actions of `slicePanel`. Only the unpadded first action
requires an evaluation. -/
theorem panelLast_eval (p₀ : Port J L .arch) (g : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hg : g.mat i = p₀.evalM u.val) :
    ∀ b : Bool, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
      p₀ (v.leg hS i) (if b then idG else (idG ⨷ g) ⨷ idG) (v.panelLast hS i u b) := by
  intro b
  cases b
  · have hx : AbsoluteGate p₀.σ p₀.z moving := AbsoluteGate.one
    have ha : AbsoluteGate p₀.σ p₀.z copies := AbsoluteGate.one
    have ht : (((idG ⨷ g) ⨷ idG) : j.register ⇝ j.register).mat i =
        (p₀.evalM (active).val).submatrix (Equiv.refl _) (Equiv.refl _) := by
      rw [MatrixIso.mat_par, MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_idG, hg,
        glTens_val, Port.evalM_kron (p := p₀) (hx.kron hu).1 ha.1,
        glTens_val, Port.evalM_kron (p := p₀) hx.1 hu.1, Units.val_one, Units.val_one,
        Port.evalM_one, Port.evalM_one]
      rfl
    exact (LastAt.pad (W := c.F.W) (X := j.register) (k := i) p₀ (P * c.w.m i)
      (Equiv.refl _) ((hx.kron hu).kron ha) ht).relabel (v.leg hS i)
  · exact LastAt.one (W := c.F.W) (X := j.register) (k := i) p₀ (v.leg hS i)

end PriceChange.Columns.Charts

end
end SectionConjecture.LogBound
