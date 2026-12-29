import SectionConjecture.LogBound.TorusSelection.OnePool

/-! # The two amounts at the tariff of the original booked pool -/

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

local instance instBookedAmountLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instBookedAmountFacts : Arena.Facts := Arena.Facts.holds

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
  (menu : PriceMenu q) [∀ t, Finite (Jᵣ t)]

/-- The moved lift uses its own inverse and its own ink allowance. -/
def replayAmount (N : ℕ) (x : ϑ × arcSol) : ℝ :=
  (M.site.common_inverse q).choose x.1 + M.commonCoeff menu N x.1

private theorem add_ink {a b c g u r : ℝ} (h : a + b + c + g + 4 + u ≤ r) :
    a + u + b + c + g + 4 ≤ r :=
  le_trans (le_of_eq (by ac_rfl)) h

set_option maxHeartbeats 400000 in
/-- At the very reservation and count of `BothLists.issue_ink`, the
tariff covers a common entry at each original lift and one arc entry.
Use the same clock in the tariff and in the pool witness. -/
theorem issued_amounts (c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
    (N : ℕ) (count : c.quote.reservation.count = N)
    (clock : ClockBound (F := F) c (M.atBoth menu v N (M.commonCoeff menu)).list)
    (j : ℕ) (ne : Nonempty (ϑ × arcSol)) :
    let B := M.onProduct c (M.atBoth menu v N (M.commonCoeff menu)).list menu.depth clock
      M.seed_discs.choose M.seed_discs.choose_spec.1
    let t := M.wireTariff B v j
    let fee := M.replayAmount menu N
    0 ≤ t.geom ∧ 0 ≤ t.inverse ∧ (∀ x, 0 ≤ fee x) ∧
      (∀ x, fee x + t.pool + (Radial.archRate t.prime t.coeff t.L + 4) +
        t.geom + 4 ≤ t.amount x) ∧
      ∃ x, t.inverse + t.pool + (Radial.archRate t.prime t.coeff t.L + 4) +
        t.geom + 4 ≤ t.amount x := by
  subst N
  refine ⟨le_max_left _ _, M.site.clock_inverse.choose_spec.1, fun x =>
    add_nonneg ((M.site.common_inverse q).choose_spec.1 x.1)
      ((M.site.common_ink q c.quote.reservation.count menu.list.bottom.val).choose_spec.1 x.1),
    fun x => add_ink (M.atBoth_cost menu c (M.commonCoeff menu) x),
    M.atBoth_origin menu c (M.commonCoeff menu) ne⟩

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
