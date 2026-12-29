import SectionConjecture.LogBound.TorusSelection.PacketOrders

/-!
# The two ordered sheets and their prescribed Taylor lifts

Read the prescribed arc and common lifts at each original ordinal with
one registered instruction before any event pairing is selected.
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

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] [Nontrivial (r.P.Cover Bᵣ.ring)]
  [IsDomain Bᵣ.ring] [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]

attribute [local instance] TraceCharts.SpreadSheets.domain
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite


variable {st : SourceTerms} {tf : ScalarFormats} {q : WorkingAt z}
    {v : BudgetAt z} {cert : PriceCert v st tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

open PreparedPlan PreparedPlan.DirectCommon

open TorusExpansion.Interpolation PriceChange.RoleSlots SeedLines SeedLines.AtOrder
open MovingGates SeedEstimates.ArchSlice VolumeComparison Puiseux
open HodgeBounds.FourierGates
attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

namespace HReading

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T₀ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {η : ℝ} {n j₀ : ℕ}
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}
    (b₁ : IssuedBelts pl hi P T₀ η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt)

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

/-- The original arc sheet, through its label embedding. -/
def sheetLeft (l : P.Label)
    (pos : Fin (marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).marks) :=
  let marks := (marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
  (Ce l).ext.toQ.comp (marks.marked pos).2.toRingHom

/-- The Taylor lift at that same arc ordinal. -/
def liftLeft (l : P.Label)
    (pos : Fin (marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).marks) :=
  let marks := (marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
  let o := packetLeft m₀ Ce pts l (marks.lift pos)
  (arcLift (C := r) (u := fun y : e.Y => y.val) (ν := m₀.site.S.b)
    (B := m₀.site.patch) (right := m₀.site.right.r ∘ m₀.site.right.coord)
    m₀.site.right.etale (Ce l).ext.toQ o)

/-- The original common sheet, through its label embedding. -/
def sheetRight (l : P.Label)
    (pos : Fin (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).marks) :=
  orderedSheet (A := Localization.Away r.P.d) (k := k) (N := (r.P.Cover Bᵣ.ring))
    (D := AtOrder.joint Ls F.frames (fun _ => ins.top i)
      ((Ls.family F.frames).orderUpTo (ins.top i))
      (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl)))
    (Γ := (packetPair m₀ Ce pts l).Γ (packetIndex m₀ Ce pts l))
    (AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (pts.2.2.1 l)))
    (Ce l).ext.toQ (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l) pos

/-- The centre chosen before the event, for every lift of this label. -/
def originalRight (l : P.Label) :
    Sol (AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (pts.2.2.1 l)))
      (r.P.Cover Bᵣ.ring) → Pullback.Cover m₀.site.patch.plus.toRingHom
        (r.P.Cover Bᵣ.ring) →+* qbar :=
  (pts.2.2.2.1 l).choose

/-- The common point, read at the same label before the pairing changes. -/
def centreRight (l : P.Label)
    (pos : Fin (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).marks) :=
  pts.1.toRingEquiv.toRingHom.comp (originalRight m₀ Ce pts l
    (packetRight m₀ Ce pts l ((marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).lift pos)))

/-- The Taylor lift at that same common ordinal. -/
def liftRight (l : P.Label)
    (pos : Fin (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt)
      m₀ ins ξc Ce pts l).marks) :=
  (commonLift (C := r) (u := fun y : e.Y => y.val) (ν := m₀.site.S.b)
    (B := m₀.site.patch) (right := m₀.site.right.r ∘ m₀.site.right.coord)
    m₀.site.right.etale
    (centreRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l pos))

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
