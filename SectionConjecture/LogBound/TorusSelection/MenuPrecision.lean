import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusSelection.PagePrecision

/-!
# The calibrated loss at an admitted price

Trmark 188–211. Recover the reserved recipe by eliminating the price
witness. Both lists use the same fixed floor, even after inclusion of
the common ink cost. No packet or sampled grade is needed for this step.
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
    {cert : PriceCert v st tf} {ins : PriceInputs q cert}

/-- The reservation is the one for this menu, and its bottom level
survives the construction of the price list. -/
theorem OnMenu.preimage_le_top (paid : M.OnMenu menu ins)
    (index : menu.frames.Z) {i loss : ℕ} (hi : 2 ≤ i) (hl : loss ≤ menu.list.bottom.val) :
    (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i := by
  cases paid with
  | reserve _ _ d offered _ =>
    apply d.preimage_le_top index hi
    have h : d.bottom = menu.list.bottom := by
      cases offered
      rfl
    exact h.symm ▸ hl

/-- This is the form used at the H stage. The moving and scalar formats
in the price certificate may remain implicit. -/
theorem PricedMenu.preimage_le_top (paid : M.PricedMenu menu floor probe ins)
    (index : menu.frames.Z) {i loss : ℕ} (hi : 2 ≤ i) (hl : loss ≤ menu.list.bottom.val) :
    (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i :=
  OnMenu.preimage_le_top (BothLists.onMenu paid) index hi hl

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
