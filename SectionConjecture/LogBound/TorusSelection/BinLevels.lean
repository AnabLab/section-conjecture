import SectionConjecture.LogBound.TorusSelection.MenuPrice
import SectionConjecture.LogBound.SeedEstimates.PreparedColumns

/-!
# Issued levels for the adjusted horizontal presentations

Trmark 189–211 and 372–379. The two denominators on each original
presentation are fixed before the reservation. Increase only the
bottom level. The bin may be chosen after the order and the level.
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

variable [Fintype ϑ] {q : WorkingAt z}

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


open Availability FlagGeneration FlagRealization FormalFlags
open SeedEstimates.CircleSeed.GeometricTree.Ordinary HodgeBounds.DiagramBounds Seating
attribute [local instance] Clarity.holds

section Columns
variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P₀ : MarkedSystems.Desk K → Prop}
    {ok : Inputs P₀} {D : Subtype P₀} {ι : Type} [Finite ι]
    {h d r₀ : ι → ℕ} {s : ι → LivePlan ok D}
    {Z : ∀ t, Panel 2 D.1 (PeriodFlags.Ix (h t) (d t) (r₀ t))}
    {G : ∀ t, ModuleFlag K (PeriodFlags.Ix (h t) (d t) (r₀ t))}
    {plan : ∀ t, CentralPlan ok D (Z t) (G t) (s t)}
    (cols : ∀ t, DisplayColumns (plan t))

variable (menu : PriceMenu q)

/-- Keep all positions, prices and choices of the two lists. Pay the
largest precision loss in the finite family of adjusted bases. -/
def PriceMenu.for_columns : PriceMenu q :=
  { menu with list := { menu.list with bottom :=
    (precision_floor (fun t => (cols t).m) (fun t => (cols t).n) menu.list.bottom.val).choose } }

variable [∀ t, Finite (Jᵣ t)]
  {M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q}

/-- The level for both copies of a horizontal ticket in
`Placement.read_level` and for the unadjusted `TablePoint.size`.
No identification of the two lifts is needed. -/
theorem ModelCert.OnMenu.bin_levels {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} {ins : PriceInputs q cert}
    (paid : M.OnMenu (menu.for_columns cols) ins) (i : ℕ)
    {B : Type} {R : B → ℕ → Type} (p : Plan R cert.quote.reservation.count)
    (fit : p.Fits (a.r.round.k i : ℝ)) :
    menu.list.bottom.val ≤ ins.bottom.val ∧
    ∀ j, (p.bin j).r.len ≤ ins.top i ∧
      ∀ t, (p.bin j).r.len + (↑((cols t).m * (cols t).n) : ℤ_[2]).valuation ≤
        ins.top i := by
  have loss := precision_floor (fun t => (cols t).m) (fun t => (cols t).n) menu.list.bottom.val
  have same : ins.bottom = loss.choose := by
    cases paid with
    | reserve _ _ _ offered _ =>
      cases offered
      rfl
  rw [same]
  refine ⟨loss.choose_spec.1, fun j => ⟨?_, fun t => ?_⟩⟩
  · exact ins.top_length i _ 0 (fit j) (Nat.zero_le _)
  · apply ins.top_length i _ _ (fit j)
    rw [same]
    exact loss.choose_spec.2 t

end Columns
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
