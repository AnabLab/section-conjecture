import SectionConjecture.LogBound.TorusSelection.MakeDesign
import SectionConjecture.LogBound.TorusLevels.HDelay

/-!
# Registering H days at the receipt points of a seed packet

The reference lifts, centres and common points are fixed before the H delay.
The day at a given request and alternative carries both payments and the
trace bound of the prepared price. The registered predicate remembers that
same day, also when the ordinary side increases the delay.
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

set_option maxHeartbeats 400000 in
/-- Data retained on each day, with precisely the centres and the points
of the receipt for this packet. -/
abbrev DayRecord :=
  ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (_ : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T : Prescriptions (2 * f.π.a) a.d b.plan.Active} {η n j₀ ν alt},
    HDay b hi P T η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt → Prop

variable (lifts : ℕ+) (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀]
    (record : DayRecord m₀ ins)

set_option maxHeartbeats 400000 in
/-- The field of the seed rules read by the H consumer. A call to it
recovers the record on the actual two registered banks of the day. -/
def recordedBanks (j : ℕ) (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) (i : ℕ)
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (_ : c.Ordinary) (h : c.HBlocks (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value V₀) : Prop :=
  h.Keeps (record j b i hi P Ce pts)

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (extra : ℕ → ℕ → Prop)

set_option maxHeartbeats 400000 in
/-- The remaining daily construction on the booked spread. The two offsets
of a label are chosen before the tail of lengths and the price of the
schedule. The common order here covers all the factors at the chosen top. -/
def PacketDays : Prop :=
  ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ i (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ extra j i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
      let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
      let T := (spread.generic.table lifts).prescription
      ∀ j₀ ν alt, ∃ off : P.Label → ℝ × ℝ, ∀ᶠ n in atTop,
        ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∃ day : HDay b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt,
            record j b i hi P Ce pts day ∧
            BanksCover e.g.roof (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
              day.lead day.inside
              (ins.R j) ins.hC ins.hc (ins.Emax j b.plan.env.F) ∧
            ∀ ℓ, day.Paid hn (G₁ i) ℓ (off ℓ)

set_option maxHeartbeats 400000 in
omit [Nonempty ϑ] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] in
/-- Apply the prepared trace and the daily estimates at the exact points
passed to the registered design, for every increase in its delay. -/
theorem PacketDays.banks (days : PacketDays m₀ ins lifts record ξc extra) :
    HBanks m₀.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      ξc lifts ins.r₀ V₀ extra (recordedBanks m₀ ins lifts V₀ record) := by
  intro j w₀ G₁ b packet prepared i hi ready accurate P Ce pts
  have tail := days j w₀ G₁ b packet prepared i hi ready accurate P Ce pts
  obtain ⟨_, _, _, htrace, _⟩ := prepared
  let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
    (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
  obtain ⟨d, h⟩ := hblocks_of_days (a := b) (hi := hi) (P := P) (lifts := lifts)
    (η := z.δ / 100) (growth := G₁ i)
    (keep := record j b i hi P Ce pts) (V₀ := V₀) (Y := e.g.roof) spread ins.hC ins.hc
    (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num)) htrace tail
  refine ⟨d, ?_⟩
  intro delay hd cost c issued o
  exact h c (issued.2.1.symm ▸ hd) issued.1 issued.2.2.1 issued.2.2.2.2.1 o.1

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
