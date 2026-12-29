import SectionConjecture.LogBound.TorusSelection.BothLists
import SectionConjecture.LogBound.TorusSelection.CommonInk

/-!
# The common price of the issued seed orders

Trchoice 34–60 and 348–425. For a given menu the number of
seats determines the largest order. The common ink is priced
at that same count before the open list or the label is given.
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

local instance instInkPriceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instInkPriceFacts : Arena.Facts := Arena.Facts.holds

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

/-- The coefficient at each possible count is fixed by the site.
Read this at the count in the price certificate. -/
abbrev commonCoeff (N : ℕ) : ϑ → ℝ :=
  (M.site.common_ink q N menu.list.bottom.val).choose

/-- The input for the price clause of the seed rules. -/
def PricedMenu {st : SourceTerms} {tf : ScalarFormats} {c' : PriceCert v st tf}
    (d : PriceInputs q c') : Prop :=
  M.BothLists (M.atBoth menu v c'.quote.reservation.count (M.commonCoeff menu)) floor probe d

/-- The extra stage test for this price uses the disc on the same model. -/
theorem PricedMenu.discs {st : SourceTerms} {tf : ScalarFormats} {c' : PriceCert v st tf}
    {d : PriceInputs q c'} (h : M.PricedMenu menu floor probe d) :
    ∀ᶠ i in atTop, d.InDiscs M.seed_discs.choose i :=
  BothLists.onMenu h |>.discs

/-- The exact price existential with the two ranks and the moved ink
on the common entry. No ink coefficient is supplied by the caller. -/
theorem price_with_ink :
    ∃ (v : BudgetAt z) (st : SourceTerms) (tf : ScalarFormats) (c' : PriceCert v st tf)
      (d : PriceInputs q c'), M.PricedMenu menu floor probe d :=
  M.price_both menu floor probe (M.commonCoeff menu)

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
