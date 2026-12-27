import SectionConjecture.LogBound.PriceChange.ChartRoute
import SectionConjecture.LogBound.PriceChange.ArrayRouting
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# The common and arc charts of the paired bank

Trsync 33–49 and trchoice 6–10. Across markings, the two moving
charts share the ordinary perturbations, the scalar argument and
both ramp positions. Only the corrected chart uses time and errors.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws
open scoped Grid Alphabet Classical

local instance roleRouteSky : InterpolationSystem := recovery.sky
local instance roleRouteRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open PriceChange.RoleSlots

/-- The scalar program uses only its own cusp and the ordinary
auxiliary argument. It does not use the moving sampling variable. -/
structure ScalarRoles (q : Orders) (D : Depths) : Prop where
  order : ∀ j, (v.pairAt i j).scalar.ℓ.d = q.es
  height : ∀ j, (v.pairAt i j).scalar.ℓ.S false = D.Ss.val
  auxiliary : ∀ j, (v.pairAt i j).scalar.ℓ.S true = D.auxiliary.val

variable {Δ K : Type} [Field K] [NumberField K] {o n : ℕ}
    (q : Orders) (D : Depths)
    (slots : PriceChange.RoleSlots.Slots Δ o n)
    (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle) (x : UnitAddTorus (Fin o))
    (φ : K →+* qbar) (cover : v.FieldCover i φ) (hs : v.ScalarRoles i q D)

/-- Apply the original cusp schedule when the scalar auxiliary
depth is fixed across the markings of this request. -/
theorem scalarRoles_of_cusps (c : v.CommonCusps i)
    (hd : c.es = q.es) (hS : c.Ss = D.Ss.val)
    (h : ∀ j, (v.pairAt i j).scalar.ℓ.S true = D.auxiliary.val) :
    v.ScalarRoles i q D where
  order j := (c.order' j).trans hd
  height j := (c.height' j).trans hS
  auxiliary := h

/-- The paired route over the original chart. -/
def commonRoute
    (u : ∀ j, (v.pairAt i j).moving.CommonRoles q D (e i.1 i.2) (slots.phase wind shift x)) :
    Installation.ChartRoute v i (Common Δ) K (o + n) where
  φ := φ
  cover := cover
  p := q.common
  S := D.common k (e i.1 i.2)
  depth := D.common_pos k _ (zero_lt_one.trans (one_lt_two.trans_le a.c.large))
  q j := (v.pairAt i j).moving.commonChart q D _ _ (u j)
  χ _ := scalar
  he _ := rfl
  hd _ := rfl
  he' j := by
    funext b
    cases b
    · exact (hs.order j).symm
    · rfl
  hd' j := by
    funext b
    cases b
    · exact (hs.height j).symm
    · exact (hs.auxiliary j).symm
  x := moving false
  y := scalar false
  hx _ := rfl
  hy _ := rfl
  slot := slots.common
  wind := wind ∘ shared
  shift := shift ∘ shared

/-- The paired route over the corrected chart. -/
def arcRoute
    (u : ∀ j, (v.pairAt i j).moving.ArcRoles q D (e i.1 i.2) (slots.phase wind shift x)) :
    Installation.ChartRoute v i (Arc Δ) K (o + n) where
  φ := φ
  cover := cover
  p := q.arc
  S := D.arc k (e i.1 i.2)
  depth := D.arc_pos k _ (zero_lt_one.trans (one_lt_two.trans_le a.c.large))
  q j := (v.pairAt i j).moving.arcChart q D _ _ (u j)
  χ _ := scalar.trans shared
  he _ := rfl
  hd _ := rfl
  he' j := by
    funext b
    cases b
    · exact (hs.order j).symm
    · rfl
  hd' j := by
    funext b
    cases b
    · exact (hs.height j).symm
    · exact (hs.auxiliary j).symm
  x := shared (moving false)
  y := shared (scalar false)
  hx _ := rfl
  hy _ := rfl
  slot := slots.arc
  wind := wind
  shift := shift

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
