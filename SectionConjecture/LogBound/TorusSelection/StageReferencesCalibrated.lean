import SectionConjecture.LogBound.TorusSelection.CalibratedFibre
import SectionConjecture.LogBound.TorusSelection.AtStageReferences
import SectionConjecture.LogBound.TorusSelection.StageSchedule

/-!
# The calibration of the registered H rows

The finite matching family precedes the embedding used on the sample.
Each late register is constructed on the original sheet and has enough
precision for the comparison at every rebase of that family.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}


attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedBridge AbelianPanel Filter

attribute [local instance] Clarity.holds
variable [Tangent.Current] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K ℂ]
variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

    {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)


set_option quotPrecheck false in
local notation "pl₀" => w.toPlan

variable {r : (pl₀).input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) (algebraMap k ℂ)}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : (pl₀).systems.Realization r}
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty (pl₀).input.Seed]
    [IsDomain (pl₀).B.ring]
    [Module.Finite (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    [Nontrivial (r.P.Cover (pl₀).B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover (pl₀).B.ring)]
    {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}

/-- Both clauses use the point supplied to the stage rules. The first clause
compares embeddings with the actual family of priced windows. The second
clause keeps the issued rows on the original sheet. -/
def StageReferencesCalibrated (u₀ : Sol r.P.zeroPoint (r.P.Cover (pl₀).B.ring))
    (cal : StageCalibration w) (refs : RefChoice a menu floor probe) : Prop :=
  (∃ (ground : w.display.Ed.1.E →+* k) (mark : Option cal.ι → w.display.Ed.1.Mark),
    cal.Covers O w r.P u₀ mark ground) ∧ RefChoice.AtFibre u₀ cal.loss refs


open IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Marking AffinePackets Fibres SmallDivision
open OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
open MarkedSelection MarkedTransfer Division
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite
attribute [local instance] TraceCharts.SpreadSheets.domain SeedRules.finite
attribute [local instance] Packet.ground Packet.tower

set_option quotPrecheck false in
/-- The level of the site and the menus. -/
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val

set_option quotPrecheck false in
/-- The packet menus of all seeds. -/
local notation "Mn" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val


variable (u₀ : Sol r.P.zeroPoint (r.P.Cover (pl₀).B.ring)) (cal : StageCalibration w)
    (spec : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert) (j i : ℕ),
      m.site.Ready q j i →
      HReading.StageFrames (Ls := R.lines) (F := R.family) ins i → Prop)
    (produce : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a menu floor probe m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + cal.loss ≤ ins.top i ∧
            spec m ins j i h p)

set_option maxHeartbeats 400000 in
/-- Use the family of windows fixed on the prescribed fibre. The same
registration that supplies the rows for the page test pays the loss on
the whole family, before any matching rebase is selected. -/
theorem stage_references_calibrated
    (family : ∃ (ground : w.display.Ed.1.E →+* k)
        (mark : Option cal.ι → w.display.Ed.1.Mark), cal.Covers O w r.P u₀ mark ground) :
    StageReferencesCalibrated O w u₀ cal (stageReferences u₀ cal.loss spec produce) :=
  ⟨family, stageReferences_pinned u₀ cal.loss spec produce⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
