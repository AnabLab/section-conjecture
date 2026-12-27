import SectionConjecture.LogBound.PriceChange.SeedColumns
import SectionConjecture.LogBound.PriceChange.Charts
import SectionConjecture.LogBound.PriceChange.TransportGate

/-!
# Gate allowances for sampled seeds

Trcal 449–478 and trmean 53–60. Each mesh is charged at the selected
cast. The two menus then give a single allowance for all copied letters.
The moving and scalar fields may differ. The interposed transport register
acts by the identity while the scalar gate is read.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open ArchDecay (Within)
open scoped Alphabet Grid

local instance seedGateSky : InterpolationSystem := recovery.sky

attribute [local instance] mask_full Sampling.full WindowErrors.Arch.nonzero

/-- Convert the mesh allowance of one preparation to the signal units
of the paired design. The size multiplier depends only on its menu. -/
theorem menu_phase [Digit] {ι L : Type} [Field L] {P : SeedTable} {Y : Type}
    [PeriodBounds.Alphabet Y] {q : Pile} {K : ArithmeticPlans ι} {F : Pod ι}
    {ℓ : PrescribedBranch L} {σ : L →+* ℂ} {g : K.GateEvaluation P (Fleet Bool L)}
    {k : ℝ} (hk : 1 < k) {r n : ℕ} (hn : n = r + 3)
    {d : SeedTree P Y q} {m : Menu} (hm : d.menu = m)
    (h : ∀ j, ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) (uMac k n) (g j i))
    (x : SeedLeaf P Y q) :
    PhaseBound F (LeafColumns.follow K F ℓ σ g x) (signal k r * gateAllowance m) := by
  have he : signal k r * gateAllowance m = DiagramBounds.size q * uMac k n := by
    rw [← hm, gateAllowance_menu, hn, PassiveWindows.JointCast.native_scale]
    ring
  rw [he]
  exact phase_follow (uMac_pos hk n).le h x

section Letters

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {f : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns f z m m' R q} {t C K ζ S : ℝ} {u : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') u) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ}

/-- The moving estimate is uniform in phase. The scalar estimate is only
needed at the private angle already selected by the columns. -/
theorem Columns.Charts.letters_within (v : Columns.Charts j fit F hc K hz)
    (hS : 0 ≤ S) (hK : gateAllowance m + gateAllowance m' ≤ K)
    (hm : ∀ l, PhaseBound c.F (j.src l).f (S * gateAllowance m))
    (hs : ∀ l, Within (W := c.F.W) (j.g l) (S * gateAllowance m')) :
    ∀ i, Within (W := c.F.W) (v.letters i) (S * K) :=
  paired_copies_within (c := c) (pairDesign fit F q hc K hz) (Y := j.M ◇ c.Y.post)
    (fun l => LeafLinks.sampled c (j.src l.1) j.θ z) (fun l => j.scalarGate l.2)
    v.D v.cf v.π hS hK (add_nonneg (gateAllowance_nonneg m) (gateAllowance_nonneg m'))
    (fun l => sampled_within (c := c) (j.src l.1) (hm l.1) j.θ z)
    (fun l => interposed_within j.M (hs l.2))

end Letters

section Seeds

variable [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    {r : ℕ} {b : (fest I M).Cast} {hb : b.n = r + 3}
    {m m' : Menu} {hm : s.d.meal.menu = m} {hm' : s.d'.meal.menu = m'}
    {hr : LeafGates.Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n)}
    {hv : GateModulus a.c s.ℓ s.σ s.g}
    {hr' : LeafGates.Rates ((fest I s.M').K b.n) a.c.pod s.ℓ' s.σ' (s.g' b.n)}

local notation "src₀" => seedSource (a := a) (s := s) (b := b) hm hr hv
local notation "src₁" => atSlot s.d'.meal (same s.d'.meal hm')

include hb in
/-- The moving source can sample its phases at every position on the belt. -/
theorem seed_moving_phase
    (h : ∀ j, ∀ᶠ i in a.c.pod.b.U,
      s.ℓ.Sturdy s.σ (a.c.pod.b.t i) (uMac k b.n) (s.g b.n j i))
    (l : Slot (layout m)) :
    PhaseBound a.c.pod ((src₀) l).f (signal k r * gateAllowance m) :=
  menu_phase (K := (fest I M).K b.n) (F := a.c.pod) (g := s.g b.n)
    (one_lt_two.trans_le a.c.large) hb hm h (atSlot s.d.meal (same s.d.meal hm) l)

include hb in
/-- The scalar seed needs the bound at its single private angle. -/
theorem seed_scalar_within
    (h : ∀ j, ∀ᶠ i in a.c.pod.b.U,
      s.ℓ'.Sturdy s.σ' (a.c.pod.b.t i) (uMac k b.n) (s.g' b.n j i))
    (θ : Spin) (l : Slot (layout m')) :
    Within (W := a.c.pod.W) (scalarGate hr' θ ((src₁) l)) (signal k r * gateAllowance m') :=
  (menu_phase (K := (fest I s.M').K b.n) (F := a.c.pod) (g := s.g' b.n)
    (one_lt_two.trans_le a.c.large) hb hm' h ((src₁) l)).scalar
      (LeafColumns.tracks hr' ((src₁) l)) θ

end Seeds

end
end SectionConjecture.LogBound.PriceChange
