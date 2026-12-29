import SectionConjecture.LogBound.TorusSelection.CommonInverse
import SectionConjecture.LogBound.TorusSelection.MenuPrice
import SectionConjecture.LogBound.MarkedCharts.ClockOrder

/-!
# Common-list charges for the chosen pool

Trchoice 34–60 and 89–104. Use the actual inverse price at the
divided point and the pool selected for this order. The number of
seats is already fixed. No level, ticket or label has been selected.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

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

local instance instPriceLiftLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instPriceLiftFacts : Arena.Facts := Arena.Facts.holds

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

namespace ModelCert

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "arcSol" => Sol r.P.zeroPoint cover

variable (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
  (menu : PriceMenu q)

/-- The inverse at the origin is already a sum over the full fibre.
Use one place in the finite table to pay that sum on the arc. -/
private def withOrigin {I : Type} (fee : I → ℝ) (origin : ℝ) (x : I) : ℝ :=
  if x = Classical.choice (show Nonempty I from ⟨x⟩) then max (fee x) origin else fee x

private theorem withOrigin_le {I : Type} (fee : I → ℝ) (origin : ℝ) (x : I) :
    fee x ≤ withOrigin fee origin x := by
  unfold withOrigin
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem le_withOrigin {I : Type} (fee : I → ℝ) (origin : ℝ) (x : I) :
    fee x ≤ withOrigin (fun a => max 0 (fee a)) origin x :=
  (le_max_right 0 (fee x)).trans (withOrigin_le (fun a => max 0 (fee a)) origin x)

private theorem withOrigin_slot {I : Type} (fee : I → ℝ) (origin : ℝ) (h : Nonempty I) :
    ∃ x, origin ≤ withOrigin fee origin x := by
  refine ⟨Classical.choice h, ?_⟩
  unfold withOrigin
  simp only [↓reduceIte]
  exact le_max_right _ _

/-- Reset the lift row after learning the size of the reservation.
The amount counts the chosen pool and the displacement once per
seed and original lift. The two format lists are unchanged. -/
def atCount (v : BudgetAt z) (N : ℕ) : PriceMenu q :=
  let A := menu.list
  let pool := (M.site.product_both N A.bottom.val A.jets menu.depth v.regime.C
    (F.clock_order N A.bottom.val)).choose
  let c := Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D)
  let geom := max 0 A.geom
  let fee (a : ϑ × arcSol) : ℝ :=
    max 0 ((M.site.common_inverse q).choose a.1 + (pool : ℝ) + (c + 4) + geom + 4)
  let origin := M.site.clock_inverse.choose + (pool : ℝ) + (c + 4) + geom + 4
  { menu with list := { A with
      geom := geom
      lifts := ϑ × arcSol
      labels := inferInstance
      amount := withOrigin fee origin
      nonneg := fun x => (le_max_left _ _).trans (withOrigin_le fee origin x) } }

variable (cert : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
local notation "issued" => M.atCount menu v cert.quote.reservation.count
variable [∀ t, Finite (Jᵣ t)]
/-- The exact cost test of the common displacement estimate. -/
theorem atCount_cost (x : ϑ × arcSol) :
    let A := M.onProduct cert (issued).list menu.depth
      (F.clock_order cert.quote.reservation.count menu.list.bottom.val)
      M.seed_discs.choose M.seed_discs.choose_spec.1
    (M.site.common_inverse q).choose x.1 + (A.pool : ℝ) +
      (Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D) + 4) +
      A.geom + 4 ≤ A.amount x := by
  intro A
  let c := Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D)
  exact le_withOrigin (fun a : ϑ × arcSol =>
    (M.site.common_inverse q).choose a.1 + (A.pool : ℝ) + (c + 4) + A.geom + 4)
    (M.site.clock_inverse.choose + (A.pool : ℝ) + (c + 4) + A.geom + 4) x

/-- At any occupied arc the table pays the whole displacement
coefficient at height one, regardless of the number of readings. -/
theorem atCount_origin (h : Nonempty (ϑ × arcSol)) :
    let A := M.onProduct cert (issued).list menu.depth
      (F.clock_order cert.quote.reservation.count menu.list.bottom.val)
      M.seed_discs.choose M.seed_discs.choose_spec.1
    ∃ x, A.inverse + (A.pool : ℝ) +
      (Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D) + 4) +
      A.geom + 4 ≤ A.amount x :=
  withOrigin_slot _ _ h

/-- The scalar and moving bills are still obtained together. Only their
numerical row for the common point is filled in at the chosen count. -/
theorem price_at_count :
    ∃ (v : BudgetAt z) (st : SourceTerms) (tf : ScalarFormats) (c' : PriceCert v st tf)
      (d : PriceInputs q c'), M.OnMenu (M.atCount menu v c'.quote.reservation.count) d := by
  obtain ⟨v, ⟨c'⟩⟩ := price_cert (SourceTerms.of_frames z menu.frames 6) menu.scalar z
  let m := M.atCount menu v c'.quote.reservation.count
  have clock : ClockBound (F := F) c' m.list :=
    F.clock_order c'.quote.reservation.count menu.list.bottom.val
  obtain ⟨d, hd, _, paid⟩ := M.offer_product c' m.list m.depth clock
    M.seed_discs.choose M.seed_discs.choose_spec.1
  exact ⟨v, _, _, c', d, OnMenu.reserve (M := M) (menu := m) c' clock d hd paid⟩

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
