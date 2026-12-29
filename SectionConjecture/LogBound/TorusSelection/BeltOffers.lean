import SectionConjecture.LogBound.TorusSelection.ArcPrototype
import SectionConjecture.LogBound.TorusSelection.TraceNeighbourhood
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusLevels.IssuedCharges
import SectionConjecture.LogBound.MarkedCentres.OrderedSeedTrace

/-!
# H estimates on the two issued lists

Trmark 437–479, trmean 191–273. The scalar program, jet and walk bounds
precede the length threshold in the ordered trace comparison. The three
offsets also precede the threshold. They are allowed to depend on the
packet and label. Neither the offsets nor the scalar program is chosen
again when increasing the delay.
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

open InternalSheets Schanuel Presentation Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice
open scoped Grid Alphabet
attribute [local instance] beltGateSky

/-- The data on which the analytic threshold in `ordered_seed_trace`
depends, after the open, label family and alternative have been fixed. -/
structure BeforeLength (κ : ℝ) where
  length : ℕ
  jets : ℕ
  J : ℝ
  α : ℝ
  η : ℝ
  program : SeedEstimates.Program κ η J α

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (refs : References m₀ ins)

variable {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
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

local notation "scale₁" => (a.r.round.k i : ℝ)
set_option quotPrecheck false in
local notation "order₁" => (Ls.family F.frames).orderUpTo (ins.top i)
local notation "room₁" => pl.plan.env.F

set_option maxHeartbeats 400000 in
/-- Check the actual scalar pool, moving recipe and two depths of the
day. The jet and walk bounds are simultaneous over the fixed sources. -/
def Controlled (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (d : BeforeLength scale₁) : Prop :=
  (⟨b₁.η', b₁.J₀, b₁.α₀, b₁.s₀⟩ : Σ η J α : ℝ, SeedEstimates.Program scale₁ η J α) =
    ⟨d.η, d.J, d.α, d.program⟩ ∧
  (∀ t, (rc.sources t).l ≤ d.length ∧ (rc.sources t).jets ≤ d.jets) ∧
  Ready (a.r.round.k i) b₁.v.m b₁.v.p ∧
  b₁.η = Flags.Amplitude.dyadic alt.1.val.val.2.2 ∧
  b₁.axes.ord.em.val = (order₁).val ∧
  b₁.axes.dep.Sm.val = v.regime.C * scale₁ ∧
  b₁.axes.dep.delta.val = ins.C ∧ b₁.axes.dep.error.val = ins.C ∧
  (∀ τ : qbar →+* ℂ, b₁.s₀.P.w.s (Emb.ofCompleted none τ) ≤ b₁.axes.dep.Ss.val) ∧
  (∃ family : ∀ z, SeedEstimates.CuspPath.Family b₁.s₀.P b₁.s₀.o b₁.s₀.d
        (SeedEstimates.band b₁.s₀.ι b₁.s₀.p z),
      b₁.s₀.mesh = SeedEstimates.tateMesh family ∧ ↑b₁.s₀.o.2.1 ⊆ Set.range b₁.s₀.φ) ∧
  ∃ (m : ℕ) (rate : ℝ),
    ((T₀.instructions 0).design n j₀ rq alt .H).pair.letters ≤ m ∧
    (m : ℝ) + 2 ≤ room₁ ∧
    DiagramBounds.size b₁.v.budget.invoice.recipe.pile *
      movingRate m₀.seed_discs.choose v.regime.C (d.jets + 1) d.length + room₁ ≤ rate ∧
    rowControl room₁ (rowRate m rate) ≤ ins.Emax j room₁

variable (lifts : ℕ+)

set_option maxHeartbeats 400000 in
/-- The trace comparison needed at this stage. Its scale cutoff precedes
the packet and program. Its length cutoff follows the scalar program,
but precedes the moving readings and any choice of strike or direction. -/
def TraceAt (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
      let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
      let T := (spread.generic.table lifts).prescription
      ∀ j₀ ν alt (d : BeforeLength (a.r.round.k i : ℝ)), ∀ᶠ n in atTop,
        rawStart b hi P T j₀ ≤ n →
        ∀ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
          (rc : Receipt m₀ ins ξc Ce pts bs refs),
          Controlled m₀ ins ξc refs Ce pts bs rc d →
          BanksCover e.g.roof (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
            bs.day.lead bs.day.inside (ins.R j) ins.hC ins.hc (ins.Emax j b.plan.env.F)

set_option maxHeartbeats 400000 in
/-- The producer uses the registered reference ticket and the plan's
normalized tables to construct both belts. The packet prices pay their
ordered lists through `IssuedBelts.Charges`. For every raw length in
the tail the bills, order maps and fitted readings are for one pair of
lists. In particular the same offsets must work for all these lengths. -/
def OffersAt (install : PageTest m₀ ins ξc refs) (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
      let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
      let T := (spread.generic.table lifts).prescription
      ∃ arcs : Prototypes m₀ ins ξc Ce pts refs install b hi,
      ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
        ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∃ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac ∧ Restricts m₀ ins ξc Ce pts bs refs (arcs.arc ν alt) rc ac ∧
            Controlled m₀ ins ξc refs Ce pts bs rc d ∧
            ∀ ℓ, Nonempty (bs.Charges hn ℓ (G₁ i) (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))

set_option maxHeartbeats 400000 in
/-- **The trace at the registered packet.** Reserved: worker-1.
Apply `compact_accepted` using `small` at each working open. Use the
site's origin prices at its own prime cutoff for the arc and the common
half of `frame_estimates` on that compact. Intersect the eventual scale bounds
of `ModelCert.reads` and `pair_local_shots` before fixing a packet.
Use `ordered_seed_trace` at the scalar program of `d`, then transfer the
two compiled lists by `ofBelts_cover`. The equality of the lengths is
`rc.order.size`. On the inside the points must be `href.choose`, before
the permutation in the event. -/
theorem trace_at_packet [∀ t, Nonempty (Jᵣ t)] (small : m₀.CompactAt)
    (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ) (probe : ℕ)
    (priced : m₀.PricedMenu menu floor probe ins) :
    ∀ j, ∀ᶠ i in atTop, TraceAt m₀ ins ξc refs lifts j i := by
  sorry

set_option maxHeartbeats 400000 in
/-- The packet producer fixes all prototypes before applying the delay
lemma, and retains the same family after increasing the delay. The
ordinary bank and the cost of the schedule are quantified afterwards. -/
theorem packet_days (install : PageTest m₀ ins ξc refs) (V₀ : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ V₀] {extra : ℕ → ℕ → Prop}
    (ready : ∀ j i, extra j i → ins.InDiscs m₀.seed_discs.choose i ∧
      TraceAt m₀ ins ξc refs lifts j i ∧ OffersAt m₀ ins ξc refs lifts install j i) :
    HBanks m₀.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      ξc lifts ins.r₀ V₀ extra (recordedOrder m₀ ins ξc refs install lifts V₀) := by
  intro j w₀ G₁ b packet prepared i hi stage accurate P Ce pts
  obtain ⟨disc, trace, offer⟩ := ready j i stage.2
  have early := And.intro stage.1 disc
  specialize trace w₀ G₁ b packet prepared hi early accurate P Ce pts
  obtain ⟨arcs, days⟩ := offer w₀ G₁ b packet prepared hi early accurate P Ce pts
  obtain ⟨_, _, _, htrace, _⟩ := prepared
  let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
    (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
  suffices tail : ∀ j₀ ν alt, ∃ off : P.Label → ℝ × ℝ, ∀ᶠ n in atTop,
      ∀ hn : rawStart b hi P (spread.generic.table lifts).prescription j₀ ≤ n,
        ∃ day : HDay b hi P (spread.generic.table lifts).prescription (z.δ / 100)
            (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt,
          recordOrder m₀ ins ξc Ce pts refs install arcs day ∧
          BanksCover e.g.roof (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
            day.lead day.inside (ins.R j) ins.hC ins.hc (ins.Emax j b.plan.env.F) ∧
          ∀ ℓ, day.Paid hn (G₁ i) ℓ (off ℓ) by
    obtain ⟨d, h⟩ := hblocks_of_days (a := b) (hi := hi) (P := P) (lifts := lifts)
      (η := z.δ / 100) (growth := G₁ i)
      (keep := recordOrder m₀ ins ξc Ce pts refs install arcs) (V₀ := V₀) (Y := e.g.roof)
      spread ins.hC ins.hc (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num)) htrace tail
    refine ⟨d, ?_⟩
    intro delay hd cost c issued o
    obtain ⟨h, keep, slices⟩ :=
      h c (issued.2.1.symm ▸ hd) issued.1 issued.2.2.1 issued.2.2.2.2.1 o.1
    exact ⟨h, ⟨arcs, keep⟩, slices⟩
  intro j₀ ν alt
  obtain ⟨d, U₁, U₂, U₃, issued⟩ := days j₀ ν alt
  refine ⟨fun ℓ => (U₁ ℓ, U₂ ℓ + U₃ ℓ), ?_⟩
  filter_upwards [issued, trace j₀ ν alt d] with n make cover hn
  obtain ⟨bs, rc, ac, page, stable, limits, charges⟩ := make hn
  refine ⟨bs.day, ⟨bs, rc, ac, rfl, page, stable⟩, cover hn bs rc limits, fun ℓ => ?_⟩
  exact bs.paid hn ℓ (G₁ i) (U₁ ℓ) (U₂ ℓ) (U₃ ℓ) (charges ℓ).some

set_option maxHeartbeats 400000 in
/-- Apply the H part of `SeedSite.choices` with the very same centres
and points in the banks and their retained data. The final preparation
can intersect this stage condition with the one for the ordinary banks. -/
theorem banks [∀ t, Nonempty (Jᵣ t)] (install : PageTest m₀ ins ξc refs)
    (V₀ : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ V₀] (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ)
    (probe : ℕ) (priced : m₀.PricedMenu menu floor probe ins) (small : m₀.CompactAt)
    (make : ∀ j, ∀ᶠ i in atTop, OffersAt m₀ ins ξc refs lifts install j i) :
    ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
      HBanks m₀.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        ξc lifts ins.r₀ V₀ extra (recordedOrder m₀ ins ξc refs install lifts V₀) := by
  have trace := trace_at_packet m₀ ins ξc refs lifts small menu floor probe priced
  choose limit h using fun j =>
    eventually_atTop.1 (priced.discs.and ((trace j).and (make j)))
  refine ⟨limit, fun extra late => ?_⟩
  exact packet_days m₀ ins ξc refs lifts install V₀ fun j i hi => h j i (late j i hi)

set_option maxHeartbeats 400000 in
/-- The rules have fields even on inputs outside the price menu. On
admitted inputs one reference supplies every occurrence of the record,
since the witness of admission is a proof. The extra stage test may be
strengthened again for the ordinary banks before applying this result. -/
theorem banks_for_rules [∀ t, Nonempty (Jᵣ t)] (V₀ : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ V₀] (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ)
    (probe : ℕ) (priced : m₀.PricedMenu menu floor probe ins) (small : m₀.CompactAt)
    {admit : Prop} (good : admit) (select : admit → References m₀ ins)
    (checkPage : ∀ valid : admit, PageTest m₀ ins ξc (select valid))
    (make : ∀ j, ∀ᶠ i in atTop,
      OffersAt m₀ ins ξc (select good) lifts (checkPage good) j i) :
    ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
      HBanks m₀.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        ξc lifts ins.r₀ V₀ extra (fun j b i hi P Ce pts c o h =>
          ∀ valid : admit, recordedOrder m₀ ins ξc (select valid)
            (checkPage valid) lifts V₀ j b i hi P Ce pts c o h) := by
  obtain ⟨limit, build⟩ :=
    banks m₀ ins ξc (select good) lifts (checkPage good) V₀ menu floor probe priced small make
  refine ⟨limit, fun extra late j w₀ G₁ b packet prepared i hi stage accurate P Ce pts => ?_⟩
  obtain ⟨delayH, blocks⟩ :=
    build extra late j w₀ G₁ b packet prepared i hi stage accurate P Ce pts
  refine ⟨delayH, fun delay hd cost c issued o => ?_⟩
  obtain ⟨h, keep, slices⟩ := blocks delay hd cost c issued o
  exact ⟨h, fun _ => keep, slices⟩

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
