import SectionConjecture.LogBound.TorusSelection.StageChoices
import SectionConjecture.LogBound.TorusSelection.StageReferences

/-!
# The H reference choice at the admitted stage

Piece 14 of #5954, following trmark 188–220 and trchoice 407–416.
The geometry is needed only at the prescribed stage. Admission identifies
that stage before any projection from its diagram. For each late pair
the choice retains both the original fibre point and the issued data.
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

section

variable {S : SeedInput B ε} {σ : k →+* ℂ} {Y : SeedSystems S σ}
    {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
    {C : ArcChart l (fun g : e.Y => g.val)} {R : Y.Realization r}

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

variable [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    {a : StageAt e} {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}

/-- At every admitted input, every registered tuple in use projects to the
prescribed fibre point. The loss is reserved before any packet is chosen. -/
def RefChoice.AtFibre (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring)) (loss : ℕ)
    (refs : RefChoice a menu floor probe) : Prop :=
  ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert)
    (valid : StageAdmitted a menu floor probe m ins),
    HReading.References.AtFibre m ins u₀ (refs m ins valid) ∧
    ∀ j i, (refs m ins valid).start j ≤ i → m.site.Ready q j i →
      (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i

variable (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring)) (loss : ℕ)
    (spec : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert) (j i : ℕ),
      m.site.Ready q j i →
      HReading.StageFrames (Ls := R.lines) (F := R.family) ins i → Prop)

/-- The specification is tested on the actual reference in the receipt.
In particular it cannot be discharged by finding another registration over
the same point at the same level. -/
def RefChoice.Satisfies (refs : RefChoice a menu floor probe) : Prop :=
  ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert)
    (valid : StageAdmitted a menu floor probe m ins)
    (j i : ℕ) (hi : (refs m ins valid).start j ≤ i) (h : m.site.Ready q j i),
    spec m ins j i h ((refs m ins valid).reference j i hi h)

variable (produce : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (m : ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats}
      {cert : PriceCert v st tf} (ins : PriceInputs q cert),
      StageAdmitted a menu floor probe m ins →
      ∀ j, ∀ᶠ i in atTop, ∀ h : m.site.Ready q j i,
        ∃ p : HReading.StageFrames (Ls := R.lines) (F := R.family) ins i,
          p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i ∧
            spec m ins j i h p)

/-- A total reference rule on admitted inputs. Only the proof of admission
allows the order at the original stage to be used. -/
def stageReferences : RefChoice a menu floor probe := by
  intro a' u z q v m st tf cert ins valid
  have same : a' = a := valid.1
  subst a'
  exact HReading.stageReferences m ins (spec m ins) u₀ loss (produce m ins) valid

/-- The chosen tuple is the one delivered by the producer, with all
the evidence specified by the producer. -/
theorem stageReferences_spec {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (valid : StageAdmitted a menu floor probe m ins)
    (j i : ℕ) (hi : (stageReferences u₀ loss spec produce m ins valid).start j ≤ i)
    (h : m.site.Ready q j i) :
    spec m ins j i h ((stageReferences u₀ loss spec produce m ins valid).reference j i hi h) :=
  (HReading.stageReferences_spec m ins (spec m ins) u₀ loss (produce m ins) valid j i hi h).2.2

/-- All uses of the selected family retain the same geometric evidence. -/
theorem stageReferences_satisfy :
    RefChoice.Satisfies spec (stageReferences u₀ loss spec produce) := by
  intro u z q v m st tf cert ins valid j i hi h
  exact stageReferences_spec u₀ loss spec produce m ins valid j i hi h

/-- The clause used in the calibrated comparison. -/
theorem stageReferences_pinned :
    RefChoice.AtFibre u₀ loss (stageReferences u₀ loss spec produce) := by
  intro u z q v m st tf cert ins valid
  refine ⟨HReading.stageReferences_atFibre m ins (spec m ins) u₀ loss (produce m ins) valid, ?_⟩
  intro j i hi h
  exact (HReading.stageReferences_spec m ins (spec m ins) u₀ loss (produce m ins) valid j i hi h).2.1

end
end
end SectionConjecture.LogBound.TorusSelection.Coverage
