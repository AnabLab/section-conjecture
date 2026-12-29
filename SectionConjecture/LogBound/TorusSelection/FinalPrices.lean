import SectionConjecture.LogBound.TorusSelection.ScalarFloor
import SectionConjecture.LogBound.TorusSelection.SeedBounds
import SectionConjecture.LogBound.PriceChange.IssuedMesh
import SectionConjecture.LogBound.WireDecay.Gates

/-!
# Prices at the chosen cut and the two desk indices

Trchoice 348–425 and trsync 99–146. Apply the bounds at the certificate
actually used by the rules. In particular the count of seats and the
extra ink term do not change the receiver allowance or select a new
pair of desks.

The schedule supplies `ScheduleBounds` before the budget. The moving
and scalar tours supply the edge, jet and probe bounds. The installed
ordinary schedule supplies the degree and terminal comparison, with
terminal allowance one from `rates_terminal`. The H source supplies
the two non-clock band exponents to `seed_mesh`. The price construction
still owes the bound on the three receiver gates in `seed_receiver`
uniformly over the actual issued programs. The bound is measured in
units of the signal and is fixed before choosing the price certificate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
attribute [local instance] ListTerms.finite ListTerms.tails

variable [Fintype ϑ] [NumberField f.π.F] {q : WorkingAt z}

open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instFinalPriceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instFinalPriceFacts : Arena.Facts := Arena.Facts.holds

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

namespace ModelCert

variable (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
  (menu : PriceMenu q) [∀ t, Finite (Jᵣ t)]
  (floor : menu.scalar.Z → ℝ) (probe : ℕ)


variable {M menu floor probe} {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} {d : PriceInputs q cert}
set_option maxHeartbeats 400000 in
/-- The quoted charges keep all three allowances at the chosen open. -/
theorem BothLists.charges_eq (pay : M.BothLists menu floor probe d) (j : ℕ) :
    d.w j = M.charges j (menu.list.format j) (menu.list.terminal j)
      (menu.list.receiver j) := by
  cases pay
  rfl

set_option maxHeartbeats 400000 in
/-- The time root has order one. Only the prescribed band allowance
affects the mesh term in the actual rate table. -/
theorem BothLists.mesh_eq (pay : M.BothLists menu floor probe d) (j : ℕ) :
    d.r₀ = 0 ∧ (d.rates j).mesh = max (0 : ℝ) (menu.list.band j) * Real.log 2 := by
  cases pay
  exact ⟨rfl, congrArg (fun t : ℝ => max t (menu.list.band j) * Real.log 2) Nat.cast_zero⟩

variable [Tangent.Current]

/-- Carry a price on a seed menu through both changes of the amount. -/
theorem PricedMenu.seed_charges {w : SeedMenu q}
    (pay : M.PricedMenu w.menu w.floor w.probe d) (j : ℕ) :
    w.bounds.format j ≤ (d.w j).base.env.F ∧
    (d.w j).terminal = w.bounds.terminal j ∧
    w.bounds.receiver j ≤ (d.w j).K := by
  rw [BothLists.charges_eq pay j]
  exact ⟨le_max_right _ _, rfl, le_max_right _ _⟩

/-- Pay the scalar ranks at the pitch already fixed on this same list. -/
theorem PricedMenu.seed_depth {w : SeedMenu q}
    (pay : M.PricedMenu w.menu w.floor w.probe d) (ν : Request (2 * f.π.a) a.d)
    (j : ℕ) :
    v.regime.C ≤ d.T₀ j ∧ w.bounds.scalarRadius ≤ d.T₀ j ∧
      (w.menu.list.jets : ℝ) ≤ d.T₀ j := by
  have ht := pay.scalar_floor (w.select ν).1 () j
  exact ⟨(le_max_left _ _).trans ht, max_le_iff.mp ((le_max_right _ _).trans ht)⟩

open RoleSlots.Orders Scales PriceBounds

set_option maxHeartbeats 400000 in
/-- Each of the two non-clock ramp positions in either list has
this mesh. On the arc use the ordinary height, and in the common
packet use its majorant `commonHeight`. -/
theorem PricedMenu.seed_mesh {w : SeedMenu q}
    (pay : M.PricedMenu w.menu w.floor w.probe d) (j : ℕ)
    {I : Type} [Fintype I] (em es : ℕ+) (ord : I → ℕ)
    {k H : ℝ} (hk : 1 ≤ k) (hH : ordinary a.r.window.toBand k ≤ H)
    (hb : ∀ i, (2 : ℝ) ^ ord i ≤ k ∨ (ord i : ℝ) ≤ ordinary a.r.window.toBand k)
    (hM : bandCharge a.r.window.toBand ≤ w.bounds.band j) :
    Real.log ((withTime em es d.r₀ ord).mesh : ℕ) ≤ (d.rates j).mesh * H := by
  obtain ⟨ht, hm⟩ := BothLists.mesh_eq pay j
  rw [ht, hm]
  have h := issued_mesh em es 0 ord hk hH hb hM
  rw [Nat.cast_zero] at h
  exact h

section Receiver

open Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry ValuedAction

/-- Use the product of the installed left gate and reset as `first`.
The last gate and transfer act on the same active register. The missing
input `gates` is the schedule price bound for those three actual gates,
at the receiver coefficient already fixed in `ScheduleBounds`. Its
conclusion supplies the gate premise of `LeafRows.shared_cover` or
`LeafRows.frozen_cover` at the price used by `ListTerms.plan`. -/
theorem PricedMenu.seed_receiver {w : SeedMenu q}
    (pay : M.PricedMenu w.menu w.floor w.probe d) (j : ℕ)
    [HasFullValueGroup] {W : ValuedEnvironment ℕ} {Z : Type} {R S : Z → Reg ℕ}
    (first : ∀ t, ValuedAction.Gate W (R t))
    (last transfer : ∀ t, ValuedAction.Gate W (S t)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (gates : ∀ t, ∃ a b c : ℝ,
      WireDecay.Within (first t) a ∧ WireDecay.Within (last t) b ∧
      WireDecay.Within (transfer t) c ∧ a + (c + b) ≤ ρ * w.bounds.receiver j) :
    ∀ t, ∃ a b c : ℝ,
      WireDecay.Within (first t) a ∧ WireDecay.Within (last t) b ∧
      WireDecay.Within (transfer t) c ∧ a + (c + b) ≤ ρ * (d.w j).K := by
  intro t
  obtain ⟨a, b, c, ha, hb, hc, cost⟩ := gates t
  exact ⟨a, b, c, ha, hb, hc, cost.trans
    (mul_le_mul_of_nonneg_left (pay.seed_charges j).2.2 hρ)⟩

end Receiver

/-- Both invoice indices can be read before any replica, on the very
books used on the admitted packet. -/
theorem PricedMenu.seed_choices {w : SeedMenu q}
    (pay : M.PricedMenu w.menu w.floor w.probe d) :
    ∃ tags : Request (2 * f.π.a) a.d → Choices st.formats tf, HEq tags w.choose ∧
      ∀ j g i hi packet ν y, d.pick j g i hi packet ν y = tags ν ∧
        d.five j g i hi packet ν y = (d.books j).templates (ν, tags ν) :=
  BothLists.fixed_formats pay w.choose w.pick

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
