import SectionConjecture.LogBound.PriceChange.OriginalTable
import SectionConjecture.LogBound.TorusSelection.PacketDays
import SectionConjecture.LogBound.TorusLevels.IssuedBelts
import SectionConjecture.LogBound.TraceCharts.FixedReference
import SectionConjecture.LogBound.TraceCharts.OrderedReading
import SectionConjecture.LogBound.PriceChange.TicketPorts
import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder

/-!
# What the two H banks record at the packet

Trmark 189–220 and trmean 191–273. The two lists use the same walk,
reference and normalization. Keep their orders at the given packet
points, before a later event chooses a pairing. Store the window as
well as the marking of each physical row.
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

/-- Project the prescribed pairing once from the recorded points.
Both orders use its original enumerations. -/
def packetPair (l : P.Label) : LiftPairing (S := Localization.Away r.P.d) (r.P.Cover Bᵣ.ring) k :=
  pts.2.2.2.2.2.1 l

/-- The original pairing index at the indicated label. -/
def packetIndex (l : P.Label) : ℕ := pts.2.2.2.2.2.2.1 l

/-- Read the original arc lift at a pairing index. -/
def packetLeft (l : P.Label) :
    (packetPair m₀ Ce pts l).Γ (packetIndex m₀ Ce pts l) ≃ Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring) :=
  pts.2.2.2.2.2.2.2.1 l

/-- Read the original common lift at the same pairing index. -/
def packetRight (l : P.Label) :
    (packetPair m₀ Ce pts l).Γ (packetIndex m₀ Ce pts l) ≃ Sol
      (AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (pts.2.2.1 l)))
      (r.P.Cover Bᵣ.ring) :=
  pts.2.2.2.2.2.2.2.2.1 l

/-- The original leading order, independent of the window length. -/
def marksLeft (l : P.Label) :=
  issueOrder Ls (fun _ _ => F.frames) (fun _ _ _ => ins.top i)
    (fun _ _ => (Ls.family F.frames).orderUpTo (ins.top i))
    (fun _ _ => Ls.dvd_orderUpTo F.frames (fun _ => ins.top i)
      (top := ins.top i) (fun _ => le_rfl))
    (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
    ξc rq alt (packetPair m₀ Ce pts l) (fun _ => 0) (one_lt_two.trans_le (P.two (q.w j).w))
    (packetIndex m₀ Ce pts l) (packetLeft m₀ Ce pts l)

/-- The original inside order, independent of the window length. -/
def marksRight (l : P.Label) :=
  issueOrder Ls (fun _ _ => F.frames) (fun _ _ _ => ins.top i)
    (fun _ _ => (Ls.family F.frames).orderUpTo (ins.top i))
    (fun _ _ => Ls.dvd_orderUpTo F.frames (fun _ => ins.top i)
      (top := ins.top i) (fun _ => le_rfl))
    (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
    ξc rq alt (packetPair m₀ Ce pts l) (fun _ => 0) (one_lt_two.trans_le (P.two (q.w j).w))
    (packetIndex m₀ Ce pts l) (packetRight m₀ Ce pts l)

/-- The prescribed numbering on the arc list for a window of length `w`. -/
def windowsLeft (l : P.Label) (w : ℕ) :=
  issueWindows Ls (fun _ _ => F.frames) (fun _ _ _ => ins.top i)
    (fun _ _ => (Ls.family F.frames).orderUpTo (ins.top i))
    (fun _ _ => Ls.dvd_orderUpTo F.frames (fun _ => ins.top i)
      (top := ins.top i) (fun _ => le_rfl))
    (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
    ξc rq alt (packetPair m₀ Ce pts l) (fun _ => 0) (one_lt_two.trans_le (P.two (q.w j).w))
    (packetIndex m₀ Ce pts l) w (packetLeft m₀ Ce pts l)

/-- The prescribed numbering on the common list for a window of length `w`. -/
def windowsRight (l : P.Label) (w : ℕ) :=
  issueWindows Ls (fun _ _ => F.frames) (fun _ _ _ => ins.top i)
    (fun _ _ => (Ls.family F.frames).orderUpTo (ins.top i))
    (fun _ _ => Ls.dvd_orderUpTo F.frames (fun _ => ins.top i)
      (top := ins.top i) (fun _ => le_rfl))
    (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
    ξc rq alt (packetPair m₀ Ce pts l) (fun _ => 0) (one_lt_two.trans_le (P.two (q.w j).w))
    (packetIndex m₀ Ce pts l) w (packetRight m₀ Ce pts l)

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

/-- Two order maps preserving the last coordinate. A physical label can
have different numbers of marks on its two lists. -/
structure LabelOrders {L : Type} (N count w : ℕ)
    (A B : L → Type) (marksA marksB : L → ℕ)
    (firstRows : ∀ l, Fin N ≃ A l × Fin w)
    (secondRows : ∀ l, Fin N ≃ B l × Fin w)
    (firstOrder : ∀ l, Fin count ≃ Fin (marksA l) × Fin w)
    (secondOrder : ∀ l, Fin count ≃ Fin (marksB l) × Fin w) where
  size : N = count
  arc : ∀ l, A l ≃ Fin (marksA l)
  common : ∀ l, B l ≃ Fin (marksB l)
  first : ∀ l i,
    (arc l (firstRows l i).1, (firstRows l i).2) = firstOrder l (finCongr size i)
  second : ∀ l i,
    (common l (secondRows l i).1, (secondRows l i).2) = secondOrder l (finCongr size i)

set_option maxHeartbeats 400000 in
/-- The two ordinal maps on the original labels of the packet. Each map
preserves the fastest coordinate, even when two tickets have equal tags. -/
abbrev InOrder :=
  LabelOrders (L := P.Label)
    ((pl.plan.issuedCounts P hi (pl.calendar i hi) (T₀.instructions 0)).len n j₀ rq alt)
    (sheetCount Ls F.frames (fun _ => ins.top i) ((Ls.family F.frames).orderUpTo (ins.top i))
      (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i)
        (fun _ => le_rfl)) b₁.w₀) b₁.w₀
    (fun l => (b₁.lead l).A) (fun l => (b₁.inside l).A)
    (fun l => (marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l).marks)
    (fun l => (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l).marks)
    (fun l => (b₁.lead l).order) (fun l => (b₁.inside l).order)
    (fun l => windowsLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l b₁.w₀)
    (fun l => windowsRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l b₁.w₀)

/-- The prescribed arc inputs with the change of embedding of the receipt. -/
def packetArcInputs :=
  (arcInputs m₀.site.Y (a.r.level i) (a.r.round.k i) (E₀ := ⊤)
    (fun _ => IntermediateField.mem_top)
    (b₁.axes.ord.extra (Δ := (Division.Slots e.Y e.Y f.π.a)))
    (b₁.axes.ord.common ∘ (wire (Δ := (Division.Slots e.Y e.Y f.π.a))))
    none (designated m₀.site.S.b)
    (fun j : m₀.site.S.b.J => Sum.inr (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))
    (b' := wireAxes)
    (fun j : m₀.site.S.b.J => wire_free (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))).transport
      pts.1.toRingEquiv.toRingHom

/-- The prescribed common inputs on the unpermuted list. -/
def packetCommonInputs :=
  Axes.common (d := wireAxes) (⊤ : IntermediateField ℚ qbar)
    (b₁.axes.ord.common ∘ (wire (Δ := (Division.Slots e.Y e.Y f.π.a))))
    (fun j : m₀.site.S.b.J => Sum.inr (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))
    (fun j : m₀.site.S.b.J => wire_free (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
