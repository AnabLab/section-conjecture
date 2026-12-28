import SectionConjecture.LogBound.SeedEstimates.PlacedWire
import SectionConjecture.LogBound.SeedEstimates.ChartRadius
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Both marked families at one corrected tuple

Trmark 397–425. Use the placements fixed by the common and arc roles.
The common wires read only the shared variables. The arc wires read
the additional time and error variables at the given correction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux Arith
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice PriceChange.RoleSlots
open scoped Grid Alphabet Classical

local instance placeSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y : Type} {K : Type} [Field K] [NumberField K]
    {v : Moving ι k J ε} (q : v.Chart Y) (ψ : K →+* qbar) (η : ℝ) (n i : ℕ)
    (cover : ↑v.routeTest ⊆ Set.range ψ) (inputs : ∀ j, (v.r j).InputsOver ψ)
    (p : Emb qbar)

local notation "d" => TensorBand.tone k η n i
local notation "c" => v.chartBudget η q ψ n i

/-- Only the moving cusp is kept at the starting argument. -/
def keepCusp {A L : Type} [Zero L] (x : A) (w : A → L) : A → L :=
  Pi.single x (w x)

include cover inputs

theorem Chart.place (z : Y → completedAt p.base)
    {h : Y → ℝ} (le : (c).h p.base (p.cHom.comp ψ) ≤ h)
    (hz : ∀ y, ‖z y‖ < rad q.e h y) (ne : z (q.axis false) ≠ 0)
    (j : B × Fin v.N) {A : Type} [Fintype A] (f : A ↪ Y)
    (r : (v.r j).A ↪ A) (x : A)
    (hr : q.wire j = r.trans f) (hx : r ((v.r j).axis false) = x) :
    (v.r j).Placed ψ d p r (q.e ∘ f) ((c).h p.base (p.cHom.comp ψ) ∘ f)
      (keepCusp x (z ∘ f)) (z ∘ f) := by
  have hw : z ∘ q.wire j = (z ∘ f) ∘ r := by rw [hr]; rfl
  have hs : (v.r j).cuspStart (z ∘ q.wire j) = keepCusp x (z ∘ f) ∘ r := by
    rw [hw, ← hx, (v.r j).cusp]
    funext a
    by_cases ha : a = (v.r j).s.ι none
    · subst a
      simp [Wire.cuspStart, keepCusp]
    · simp [Wire.cuspStart, keepCusp, ha, r.injective.ne ha]
  have last : ∀ a, ‖(z ∘ f) a‖ <
      rad (q.e ∘ f) ((c).h p.base (p.cHom.comp ψ) ∘ f) a := by
    intro a
    refine lt_of_lt_of_le (hz (f a)) ?_
    rw [rad, rad, Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (le _) (by positivity)
  refine ⟨?_, ?_, ?_, last, ?_, ?_⟩
  · exact (congrArg (fun l : (v.r j).A ↪ Y => q.e ∘ l) hr.symm).trans (q.orders j)
  · have hh := q.wire_le ψ η n i j p.base (p.cHom.comp ψ)
    rw [hr] at hh
    exact hh
  · intro a
    by_cases ha : a = x
    · subst a; simpa [keepCusp] using last x
    · rw [keepCusp, Pi.single_eq_of_ne ha, norm_zero]
      exact Real.exp_pos _
  · rw [← hs]
    exact Wire.cuspStart_horizontal _ _
  · rw [← hs, ← hw]
    exact q.wire_pair ψ η n i j cover inputs p z le hz ne

variable {Δ : Type} [Fintype Δ] (o : Orders) (D : Depths) (s : ℝ) (θ : Arc Δ → Circle)
    (z : Arc Δ → completedAt p.base)
    (hc : v.CommonRoles o D s θ) (ha : v.ArcRoles o D s θ)
    (hn : z (shared (moving false)) ≠ 0)

local notation "c₀" => v.chartBudget η (v.commonChart o D s θ hc) ψ n i
local notation "c₁" => v.chartBudget η (v.arcChart o D s θ ha) ψ n i

include hn

/-- Every common wire uses the very same pair of arguments, with
the original order and price for its registered variables. -/
theorem common_placed {g : Common Δ → ℝ}
    (le : (c₀).h p.base (p.cHom.comp ψ) ≤ g)
    (hz : ∀ y, ‖z (shared y)‖ < rad o.common g y) (j : B × Fin v.N) :
    (v.r j).Placed ψ d p (hc j).index.toEmbedding (o.common ∘ wire)
      ((c₀).h p.base (p.cHom.comp ψ) ∘ wire)
      (keepCusp wireAxes.cusp (z ∘ shared ∘ wire)) (z ∘ shared ∘ wire) :=
  (v.commonChart o D s θ hc).place ψ η n i cover inputs p (z ∘ shared)
    le hz hn j wire (hc j).index.toEmbedding wireAxes.cusp rfl ((hc j).active false)

/-- On the arc the corrected time and errors are read directly
from the original tuple. Its cusp slot is the shared one. -/
theorem arc_placed {g : Arc Δ → ℝ}
    (le : (c₁).h p.base (p.cHom.comp ψ) ≤ g)
    (hz : ∀ y, ‖z y‖ < rad o.arc g y) (j : B × Fin v.N) :
    (v.r j).Placed ψ d p (ha j).index.toEmbedding (o.arc ∘ arcWire)
      ((c₁).h p.base (p.cHom.comp ψ) ∘ arcWire)
      (keepCusp (Sum.inr wireAxes.cusp) (z ∘ arcWire)) (z ∘ arcWire) :=
  (v.arcChart o D s θ ha).place ψ η n i cover inputs p z
    le hz hn j arcWire (ha j).index.toEmbedding _ rfl ((ha j).active false)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
