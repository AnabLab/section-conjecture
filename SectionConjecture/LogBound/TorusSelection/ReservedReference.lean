import SectionConjecture.LogBound.TorusSelection.MenuPrecision
import SectionConjecture.LogBound.TorusSelection.StagePrices
import SectionConjecture.LogBound.TorusSelection.StageReferences

/-!
# Reserve the precision of the calibration on the H menu

Apply the quote of the moving display at each late index. This gives the
precision at which the geometric registration may be made, before any
choice of packet or embedding on the sample.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


open TorusLevels OAI.NumberTheory.Transcendence.Groups
open SeedEstimates RootedSweep
open scoped Classical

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
  {a₁ : StageAt e} {u : RegisterAt a₁} {z : LocalAt u}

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

variable {w : StageOrder (U := U) (K := K) σ ε Bt src closed a n}
  (cal : StageCalibration w) (bounds : ScheduleBounds)


open Filter

variable [NumberField f.π.F] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
    [IsDomain Bᵣ.ring] [Nontrivial (r.P.Cover Bᵣ.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
    {v : BudgetAt z} {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)
    (paid : M.PricedMenu (stageMenu cal bounds M) (stageFloor cal bounds M)
      (stageProbe cal bounds M) ins)

include paid in
/-- The actual menu pays the loss at every index starting at two. -/
theorem stage_reserved {i : ℕ} (hi : 2 ≤ i) :
    (u.band.preimage (a₁.r.round.k i).sqrt).len + cal.loss ≤ ins.top i :=
  ModelCert.PricedMenu.preimage_le_top paid () hi (stageMenu_loss cal bounds M)

include paid in
/-- Supply the precision to the geometric producer and retain it with the
chosen tuple, using the same readiness proof in both places. -/
theorem stage_produce (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))
    (spec : ∀ j i, M.site.Ready q j i →
      HReading.StageFrames (Ls := Ls) (F := F) ins i → Prop)
    (make : ∀ j, ∀ᶠ i in atTop, ∀ h : M.site.Ready q j i,
      (u.band.preimage (a₁.r.round.k i).sqrt).len + cal.loss ≤ ins.top i →
      ∃ p : HReading.StageFrames (Ls := Ls) (F := F) ins i, p.origin = u₀ ∧ spec j i h p) :
    ∀ j, ∀ᶠ i in atTop, ∀ h : M.site.Ready q j i,
      ∃ p : HReading.StageFrames (Ls := Ls) (F := F) ins i,
        p.origin = u₀ ∧ (u.band.preimage (a₁.r.round.k i).sqrt).len + cal.loss ≤ ins.top i ∧
          spec j i h p := by
  intro j
  filter_upwards [eventually_ge_atTop 2, make j] with i hi issue
  intro h
  have prec := stage_reserved cal bounds M ins paid hi
  obtain ⟨p, hp, cert⟩ := issue h prec
  exact ⟨p, hp, prec, cert⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
