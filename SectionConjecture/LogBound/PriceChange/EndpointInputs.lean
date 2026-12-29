import SectionConjecture.LogBound.PriceChange.BeltPage
import SectionConjecture.LogBound.PriceChange.HComponents
import SectionConjecture.LogBound.PriceChange.RcvStore
import SectionConjecture.LogBound.TraceCharts.AssignedEndpoint

/-!
# Moving and scalar readings at the initial marked fibre

The full belt is inside the moving factor. The outer sample and
branch are singletons. Both scalar arguments stay fixed and can
therefore be evaluated before choosing the labels or the lifts.
-/

set_option autoImplicit false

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

local instance endInputSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

open InternalSheets TraceCharts Topology MovingGates

variable (ξ : Bool ↪ Y) (τ : qbar →+* ℂ)
local notation "entry₀" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b (fun _ => ξ)
local notation "K₀" => counter k (melodies k η) n

omit [Fintype A] in
/-- An allowance over the actual orders. The chart need only agree
on those orders, and its payment precedes the bank merge. -/
theorem collected_moving_price (a : A)
    (routes : ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ z, ((p a).moving.r z).InputsOver φ)
    (he : depth = (b a).e)
    (hlt : ∀ y, ((p a).moving.chartBudget η (b a) φ n i).h none (τ.comp φ) y < S y) :
    ∃ price : GrowthBudget L depth,
      (∀ c, Stored φ price (((entry₀) a c).gM)) ∧
      ∀ y, price.h none (τ.comp φ) y < S y := by
  subst depth
  exact ⟨(p a).moving.chartBudget η (b a) φ n i,
    hLetter_moving v η s n M P d hm hm' fit F q hc K hz D hw i p b
    (fun _ => ξ) φ a routes inputs, hlt⟩

omit [Fintype A] in
/-- The local read for a whole address follows from the individual
unrenamed shots. The outer rotation can have arbitrary phase. -/
theorem collected_moving_ray (a : A) (ax : Bool ↪ Y) (hax : (b a).axis = ax)
    (w : Y → ℂ) (Z : ℂ → Fin (P * d i) → Tags K₀ i (v.p.inputsOf ι) ℂ)
    (hray : ∀ (j : B × Fin v.N) (l : Fin (P * d i)), ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay (beltAxes ((p a).moving.r j).axis)
        (FourierPump.read (ax true) (ax false) 1 w l (0 : Fin 1) ∘ (b a).wire j) z
      let g := ((p a).moving.r j).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate τ y g, Z z l j = evalUnit τ y g h)
    (c : (design₀).I) (ω : ℂ) (l r : Fin 1) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let u' := ordinaryRay (beltAxes ax) (FourierPump.read (ax true) (ax false) ω w l r) z
      ∃ h : AbsoluteGate τ u' (((entry₀) a c).gM),
        v.beltValue η n i hm c.1 (Z z) = evalUnit τ u' (((entry₀) a c).gM) h := by
  subst ax
  exact (p a).moving.beltValue_ray η (b a) n i hm c.1 τ w Z hray ω l r

open Arith

local notation "cost₀" => s.scalarBudget φ n i (s.P.cutback s.d)
local notation "charge₀" => cutbackPrice η (fun j => HRead.moving (p j))
  (fun j => HRead.scalar s (p j)) b (fun _ => ξ) φ n i last

omit [Fintype Y] in
/-- The scalar evaluation uses the slopes already paid at the marked row. -/
theorem collected_scalar_slope (a₀ : A)
    (h : ∀ y, (charge₀).h none (τ.comp φ) y < S y) :
    ∀ y, (cost₀).h none (τ.comp φ) y ≤ S (ξ y) := by
  intro y
  have hy := (scalar_le_cutback v η s n i p b (fun _ => ξ) φ last a₀).2.2
    none (τ.comp φ) (ξ y)
  rw [GrowthBudget.rename_h, pad_apply] at hy
  exact hy.trans (h (ξ y)).le

omit [Fintype A] in
/-- Produce the stationary units and both bounds once on the two scalar
coordinates. Every occurrence has the identical formal scalar series. -/
theorem collected_scalar (a₀ : A)
    (r₀ : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh r₀) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he : depth ∘ ξ = CompositeHeights.mesh s.P.e)
    (hS : ∀ y, (cost₀).h none (τ.comp φ) y ≤ S (ξ y))
    (θ : Y → Circle) :
    let z := Puiseux.tint depth S θ ∘ ξ
    let C₀ := Real.exp ((cost₀).b none (τ.comp φ) +
      Puiseux.depth (CompositeHeights.mesh s.P.e) (S ∘ ξ) (cost₀).m)
    ∃ h : ∀ c, AbsoluteGate τ z (((entry₀) a₀ c).gS), ∀ c,
      let g := evalUnit τ z (((entry₀) a₀ c).gS) (h c)
      Op g.val C₀ ∧ Op g⁻¹.val C₀ := by
  intro z C₀
  have hnorm (y : Bool) : ‖z y‖ = rad (CompositeHeights.mesh s.P.e) (S ∘ ξ) y := by
    rw [← he]
    exact norm_tint depth S θ (ξ y)
  choose h hh using fun c => hLetter_scalar_bound v η s n M P d hm hm' fit F q hc K hz D hw i
    p b (fun _ => ξ) φ r₀ hr own cover a₀ c τ (S ∘ ξ) hS z hnorm
  exact ⟨h, hh⟩

omit [Fintype Y] in
/-- The stationary series is the one from the reference occurrence. -/
theorem scalar_fixed {E : Type} [Fintype E] [DecidableEq E] (g : Air Bool qbar E)
    (z : Bool → ℂ) (h : AbsoluteGate τ z g) (w : Y → ℂ) (hz : w ∘ ξ = z) :
    AbsoluteGate τ (w ∘ ξ) g := hz.symm ▸ h

omit [Fintype Y] in
/-- Reading the two stationary variables after the outer Fourier
operation uses exactly the original pair, including the scalar cusp. -/
theorem scalar_singleton {E : Type} [Fintype E] [DecidableEq E] (g : Air Bool qbar E)
    (z : Bool → ℂ) (h : AbsoluteGate τ z g) (w : Y → ℂ) (hz : w ∘ ξ = z)
    (ax : Bool ↪ Y) (ω : ℂ) (l r : Fin 1) :
    let y := FourierPump.read (ax true) (ax false) ω w l r ∘ ξ
    ∃ hy : AbsoluteGate τ y g, evalUnit τ z g h = evalUnit τ y g hy := by
  rw [read_singleton, hz]
  exact ⟨h, rfl⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
