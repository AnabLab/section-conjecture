import SectionConjecture.LogBound.TorusSelection.OrderedSeats
import SectionConjecture.LogBound.TorusLevels.IssuedPanel

/-!
# The ordinary records of an admitted packet

Trchoice 348–425 and trsync 100–176. The selection of the two
menus, all lifts and their marks comes before the delay and length.
The source of the ordinary banks provides the records, delay and
offsets here. The rules retain the same records in the design.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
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

attribute [local instance] SeedRules.finite
attribute [local instance] Tangent.Edge.current
open PreparedPlan PreparedPlan.DirectCommon
open OrdinaryReceipt

namespace OrdinaryReceipt

open PreparedPlan PreparedPlan.DirectCommon Filter
open PriceChange CatalogueLevels Construction ProductDisks PassiveWindows
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open TorusExpansion.Interpolation

variable {q : WorkingAt z} {v : BudgetAt z} (Fp : FramePages.{0}) {tf : ScalarFormats}
    {cert : PriceCert v (SourceTerms.of_frames z Fp 6) tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)
    {N : ℕ} {det : Fp.Z → ℕ} (large : ∀ z b, Fp.N z b ≤ N ∧ Fp.bound z b ≤ det z)
    (hmax : ℕ)
    (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    {lifts : ℕ+}

local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀
local notation "acc₀" => ProductDisks.Book.accuracy
  (PassiveWindows.allowance (z.δ / 100) cap₀ / 4 / 2) (5 * Request.count (2 * f.π.a) a.d)

section

variable {j i : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (c : pl.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)

set_option maxHeartbeats 400000 in
/-- At the centres, levels and joint points of this packet choose the
four ordinary lists at once. Each time bound applies to the extension
of that same list, for the calendar of the packet. -/
def IssuedOrdinary : Prop :=
  ∃ (ws : ℕ) (reserved : Request (2 * f.π.a) a.d → pl.plan.Active →
      ∀ τ : LogBound.Test, τ ≠ LogBound.Test.H → P.Label →
        SeedEstimates.ArchSlice.EntryPrograms ((ws ^ 2 : ℕ) : ℝ) cert.quote.reservation.J acc₀ →
          Prop)
    (x : c.IssuedEntries ((ws ^ 2 : ℕ) : ℝ) cert.quote.reservation.J acc₀ F.frames
      (fun _ _ _ => ins.top i) reserved),
    WithBills m₀ ins ξc Ce pts Fp cert.quote.reservation
      (fun ν y _ _ _ => (ins.pick j pl.plan i hi P ν y).1.1) large hmax x cert.bills
      (fun ν y => (ins.pick j pl.plan i hi P ν y).1.2) ∧
    ∃ offsets : ℕ → Request (2 * f.π.a) a.d → pl.plan.Active →
      LogBound.Test → P.Label → ℝ × ℝ,
      (∀ j₀ ν y τ lab, 0 ≤ (offsets j₀ ν y τ lab).1 ∧ 0 ≤ (offsets j₀ ν y τ lab).2) ∧
      ∀ j₀ ν y τ (hτ : τ ≠ LogBound.Test.H) (lab : P.Label), ∀ᶠ n in atTop,
        ∀ hn : c.counts.start j₀ ≤ n,
          Nonempty (DayRates (x.ext n j₀ hn ν y τ hτ lab) (OperandPairs.orders hn y)
            pl.plan.env.F (commonHeight (q.w j).w P) y.1.exponent c.cost.growth
            (offsets j₀ ν y τ lab).1 (offsets j₀ ν y τ lab).2)

end

variable (R : SeedRules r C Ls F Menus) (hin : R.inputs m₀ ins)

set_option maxHeartbeats 400000 in
/-- Projection at the admitted stage. The issued records retained
in the rules include the two receipt parameters and the very same
price input. -/
def RecordsAt : Prop :=
  ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i (hi : b.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) Ce pts c o g,
    R.seatedOk m₀ ins hin j b i hi P Ce pts c o g → AtMenu m₀ R.ξc Ce pts g Fp ins large hmax

set_option maxHeartbeats 400000 in
/-- The construction at every admitted packet. Use the books and the
receipt points at the given centres. One delay precedes all four tests,
and all the extensions in a test use the same issued entries. -/
def IssueOnPackets (size : ℕ+) (extra : ℕ → ℕ → Prop) : Prop :=
  ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ i (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ extra j i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
    ∃ delayO : ℕ → ℕ, ∀ delay, delayO ≤ delay → ∀ cost
      (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) size i hi P a.d),
      SeedIssued F w₀ (ins.books j) G₁ b hi P (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc cost delay c →
      IssuedOrdinary Fp m₀ ins large hmax ξc Ce pts c

end OrdinaryReceipt
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
