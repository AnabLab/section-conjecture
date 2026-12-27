import SectionConjecture.LogBound.PriceChange.RoleRoute
import SectionConjecture.LogBound.PriceChange.ChartPorts

/-!
# One choice of phases for the common and arc charts

Trsync 33–49 and trchoice 199–207. Fix the three private slots and
the ordinary scalar angle once. Each wire uses its own embedding into
the chart, so the same ordinary readings work across all markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws PriceRows
open scoped Grid Alphabet Classical

local instance rolePortsSky : InterpolationSystem := recovery.sky
local instance rolePortsRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

namespace PriceChange.RoleSlots

/-- Index of the ordinary scalar argument in the full list. -/
def auxiliary (Δ : Type) : R₁ Δ := .inr (.inr (.inr ()))

theorem ordinary_auxiliary {Δ : Type} :
    ordinaryRole (auxiliary Δ) = shared (scalar true) := rfl

namespace Slots

variable {Δ : Type} {o n : ℕ} (s : Slots Δ o n)

theorem ordinary_slot (u : R₁ Δ) :
    s.arc (ordinaryRole u) = finSumFinEquiv (.inl (s.ordinary u)) := by
  cases u <;> rfl

/-- This choice precedes the markings and works for either chart. -/
def phases [Fintype Δ] (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o)) : Phases n :=
  let a := Angles.ofVars (o := o) (d := n) s.arc wind shift
  let e := Fintype.equivFin (Arc Δ)
  privatePhases a e.symm (fun b => shared (moving b)) (fun b => s.active (some b))
    (privateRoot a (e (shared (scalar false))) (s.active none)) 0
    (s.read wind shift x (auxiliary Δ))

end Slots
end PriceChange.RoleSlots

namespace SeedEstimates.ArchSlice.MarkedArray.Installation

open PriceChange RoleSlots

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}

open Plant.Readings (count)

variable {Δ : Type} [Fintype Δ] {o n : ℕ} {K : Type} [Field K] [NumberField K]
    (slots : RoleSlots.Slots Δ o n) (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o))

section Roles

variable {Y : Type} [Fintype Y] (d₁ : ChartRoute v i Y K (o + n)) (f : Y ↪ Arc Δ)
    (hw : d₁.wind = wind ∘ f) (ht : d₁.shift = shift ∘ f)
    (ha : ∀ j b, f ((d₁.q j).axis b) = shared (RoleSlots.moving b))
    (hc : ∀ j b, f (d₁.χ j b) = shared (RoleSlots.scalar b))

include hw ht ha hc

/-- The private data depend only on the fixed roles, even though the
enumeration of all the variables changes from one chart to the other. -/
theorem ChartRoute.role_phases (j : Fin (count Γ m i)) :
    d₁.phaseAt j (fun b => slots.active (some b)) (slots.active none)
      (slots.read wind shift x (auxiliary Δ)) = slots.phases wind shift x := by
  simp [ChartRoute.phaseAt, RoleSlots.Slots.phases, privatePhases, privateRoot, Angles.ofVars,
    hw, ht, ha, hc]

variable [Nonempty Γ] {r N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}
    (s : Installation v i r n N X β ξ) (σ : qbar →+* ℂ)

/-- Both charts use the three private roles and the ordinary scalar
role. It remains to read each wire at its assigned ordinary positions. -/
theorem atChartSlots_of_roles (hslot : d₁.slot = f.trans slots.arc)
    (hφ : ∀ j, s.φ j = slots.phases wind shift x)
    (hm : ∀ j, (v.pairAt i j).moving.σ = σ)
    (hs : ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)
    (hp : ∀ j t (u : (v.pairAt i j).moving.Passive t),
      ∃ b, f ((d₁.q j).wire t u.val) = ordinaryRole b)
    (hr : ∀ j t (u : (v.pairAt i j).moving.Passive t),
      d₁.tint x s.z ((d₁.q j).wire t u.val) = (d₁.q j).phase ((d₁.q j).wire t u.val)) :
    s.AtChartSlots d₁ σ x := by
  refine s.atChartSlots_of_phases d₁ σ x (fun _ b => slots.active (some b))
    (fun _ => slots.active none) (fun _ => slots.read wind shift x (auxiliary Δ))
    (fun j => (hφ j).trans (d₁.role_phases slots wind shift x f hw ht ha hc j).symm)
    hm hs ?_ ?_ ?_ ?_
  · intro j b
    rw [hslot, Function.Embedding.trans_apply, ha]
    rfl
  · intro j
    rw [hslot, Function.Embedding.trans_apply, hc]
    rfl
  · intro j
    refine ⟨slots.ordinary (auxiliary Δ), ?_, ?_⟩
    · rw [hslot, Function.Embedding.trans_apply, hc]
      rfl
    · rw [ht, hw, Function.comp_apply, Function.comp_apply, hc]
      rfl
  · intro j t u
    obtain ⟨b, hb⟩ := hp j t u
    have hposition : d₁.slot ((d₁.q j).wire t u.val) = finSumFinEquiv (.inl (slots.ordinary b)) := by
      rw [hslot, Function.Embedding.trans_apply, hb, slots.ordinary_slot]
    refine ⟨slots.ordinary b, hposition, ?_⟩
    have hread := (hr j t u).trans ((d₁.q j).passive t u.val u.property)
    rw [ChartRoute.tint_apply, hposition, join_left] at hread
    exact hread

end Roles

variable [Nonempty Γ] {r N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}
    (s : Installation v i r n N X β ξ) (q : RoleSlots.Orders) (D : RoleSlots.Depths)
    (φ : K →+* qbar) (cover : v.FieldCover i φ) (hd : v.ScalarRoles i q D)
    (σ : qbar →+* ℂ) (hφ : ∀ j, s.φ j = slots.phases wind shift x)
    (hm : ∀ j, (v.pairAt i j).moving.σ = σ)
    (hs : ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)

include hφ hm hs

/-- All ordinary inputs of a common wire are read on the common slots. -/
theorem atCommonRoles
    (u : ∀ j, (v.pairAt i j).moving.CommonRoles q D (e i.1 i.2) (slots.phase wind shift x)) :
    s.AtChartSlots (v.commonRoute i q D slots wind shift x φ cover hd u) σ x := by
  refine atChartSlots_of_roles slots wind shift x
    (v.commonRoute i q D slots wind shift x φ cover hd u) shared
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) s σ rfl hφ hm hs ?_ ?_
  · intro j t y
    obtain ⟨b, hb⟩ := (v.pairAt i j).moving.commonChart_ordinary q D _ _ (u j) t y.val y.property
    exact ⟨.inr b, congrArg shared hb⟩
  · intro j t y
    exact (v.pairAt i j).moving.commonChart_read q D _ slots wind shift x s.z (u j)
      t y.val y.property

/-- The arc uses the same phase family. Its time and error slots
are ordinary coordinates of the larger alphabet. -/
theorem atArcRoles
    (u : ∀ j, (v.pairAt i j).moving.ArcRoles q D (e i.1 i.2) (slots.phase wind shift x)) :
    s.AtChartSlots (v.arcRoute i q D slots wind shift x φ cover hd u) σ x := by
  refine atChartSlots_of_roles slots wind shift x
    (v.arcRoute i q D slots wind shift x φ cover hd u) (Function.Embedding.refl _)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) s σ rfl hφ hm hs ?_ ?_
  · intro j t y
    exact (v.pairAt i j).moving.arcChart_ordinary q D _ _ (u j) t y.val y.property
  · intro j t y
    exact (v.pairAt i j).moving.arcChart_read q D _ slots wind shift x s.z (u j)
      t y.val y.property

end SeedEstimates.ArchSlice.MarkedArray.Installation

end
end SectionConjecture.LogBound
