import SectionConjecture.LogBound.TorusSelection.RecordedDay

/-!
# A common reference on the tail

The producer supplies the marked tuple, diagram, hot openings and slot lists
for each late pair of indices before choosing a packet. The projection
to `References` remembers the very same registered frames. The extra data
remain available to the producer of the assigned page and the comparison
with the calibrated windows.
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

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}
open MarkedDraws AffinePackets.Graph.Extensions TorusExpansion.Interpolation
attribute [local instance] Packet.ground Packet.tower

variable [Algebra f.π.F ℂ] {z : LocalAt u}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Nontrivial (r.P.Cover Bᵣ.ring)]

attribute [local instance] TraceCharts.SpreadSheets.domain
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

variable {st : SourceTerms} {tf : ScalarFormats} {q : WorkingAt z}
    {v : BudgetAt z} {cert : PriceCert v st tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

open SeedLines

namespace HReading

/-- The level depends only on the stage index. -/
abbrev StageFrames (i : ℕ) := Ls.RegisteredFrames F.frames
  (fun _ => ins.top i) ((Ls.family F.frames).orderUpTo (ins.top i))
  (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))

variable (spec : ∀ j i, m₀.site.Ready q j i → StageFrames (Ls := Ls) (F := F) ins i → Prop)
    (make : ∀ j, ∀ᶠ i in atTop, ∀ h : m₀.site.Ready q j i, ∃ p, spec j i h p)

/-- Choose one reference per ready pair, retaining the producer's specification. -/
def referencesOnTail : References m₀ ins where
  start j := (eventually_atTop.1 (make j)).choose
  reference j i hi h := ((eventually_atTop.1 (make j)).choose_spec i hi h).choose

/-- Use the same late bound and readiness proof as the receipt. -/
theorem referencesOnTail_spec (j i : ℕ)
    (hi : (referencesOnTail m₀ ins spec make).start j ≤ i)
    (h : m₀.site.Ready q j i) :
    spec j i h ((referencesOnTail m₀ ins spec make).reference j i hi h) :=
  ((eventually_atTop.1 (make j)).choose_spec i hi h).choose_spec

variable (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))

/-- The level-dependent tuple projects to one specific fibre point.
The finite family of changes of origin is selected separately. -/
def References.AtFibre (refs : References m₀ ins) : Prop :=
  ∀ j i hi h, (refs.reference j i hi h).origin = u₀

/-- The choice retains the prescribed lift from its producer. -/
theorem referencesOnTail_atFibre
    (pins : ∀ j i h p, spec j i h p → p.origin = u₀) :
    References.AtFibre m₀ ins u₀ (referencesOnTail m₀ ins spec make) :=
  fun j i hi h => pins j i h _ (referencesOnTail_spec m₀ ins spec make j i hi h)

section

variable (loss : ℕ) {admitted : Prop}
    (produce : admitted → ∀ j, ∀ᶠ i in atTop, ∀ h : m₀.site.Ready q j i,
      ∃ p : StageFrames (Ls := Ls) (F := F) ins i,
        p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i ∧
          spec j i h p)
    (valid : admitted)

/-- Use the producer on admitted models only. The test on a packet and
the later replay both refer to this selection. -/
def stageReferences : References m₀ ins :=
  referencesOnTail m₀ ins
    (fun j i h p => p.origin = u₀ ∧
      (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i ∧ spec j i h p)
    (produce valid)

/-- Both the reserved precision and the actual certificate are available
at the exact indices and readiness proofs used by the H receipt. -/
theorem stageReferences_spec (j i : ℕ)
    (hi : (stageReferences m₀ ins spec u₀ loss produce valid).start j ≤ i)
    (h : m₀.site.Ready q j i) :
    let p := (stageReferences m₀ ins spec u₀ loss produce valid).reference j i hi h
    p.origin = u₀ ∧ (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i ∧
      spec j i h p :=
  referencesOnTail_spec m₀ ins
    (fun j i h p => p.origin = u₀ ∧
      (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i ∧ spec j i h p)
    (produce valid) j i hi h

/-- The choice of lift is independent of levels, readiness and packets. -/
theorem stageReferences_atFibre :
    References.AtFibre m₀ ins u₀ (stageReferences m₀ ins spec u₀ loss produce valid) :=
  fun j i hi h => (stageReferences_spec m₀ ins spec u₀ loss produce valid j i hi h).1

end

variable {m₀ ins u₀} {refs : References m₀ ins}

/-- Read the same desk coordinate on the original sheet at every level. -/
theorem References.AtFibre.desk (pins : References.AtFibre m₀ ins u₀ refs)
    (j i : ℕ) (hi : refs.start j ≤ i) (h : m₀.site.Ready q j i)
    {A : Type} [CommRing A] (δ : A →+* Bᵣ.ring) (x : A) :
    (refs.reference j i hi h).mark
      (algebraMap Bᵣ.ring (AtSpread.W Ls) (δ x)) =
      σᵣ (r.P.fibreEquiv Bᵣ.ring u₀ (δ x)) := by
  unfold RegisteredFrames.mark
  rw [pins j i hi h]
  exact markAtFibre_apply u₀ (δ x)

/-- The same embedding used at issuance restricts on the base to the
specified stage embedding. -/
theorem References.AtFibre.base (pins : References.AtFibre m₀ ins u₀ refs)
    (j i : ℕ) (hi : refs.start j ≤ i) (h : m₀.site.Ready q j i)
    (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp (refs.reference j i hi h).embedding = σᵣ) :
    σ₀.comp (refs.reference j i hi h).fibre = σᵣ.comp u₀.toRingHom := by
  unfold RegisteredFrames.fibre
  rw [← RingHom.comp_assoc, hσ, pins j i hi h]

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
