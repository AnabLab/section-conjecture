import SectionConjecture.LogBound.TorusSelection.PhysicalIssue

/-!
# Realize and pay an H issue on the same tail

Both producers work with the actual marked centres. The one choosing the
programs can vary the windows after fixing the physical order. The one
paying the lists must give offsets independent of the length. Intersect
their tails before choosing the format used in the experiment.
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
    (refs : References m₀ ins)

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

set_option maxHeartbeats 400000 in
/-- Geometry and invoice data read by the numerical estimates. The
two programs, label orders, marks, charts and terminal actions are
those of the day being paid. The bound can depend on the preselected
scalar program and the jet and length limits. -/
abbrev PaymentTest (Fare : ℝ → Type 1) :=
  ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T η n j₀ ν alt} (bs : IssuedBelts b hi P T η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt),
      Receipt m₀ ins ξc Ce pts bs refs → ArcActions m₀ ins bs →
        rawStart b hi P T j₀ ≤ n → BeforeLength (a.r.round.k i : ℝ) →
        (P.Label → Fare (a.r.round.k i : ℝ)) → Prop

variable (lifts : ℕ+) (install : PageTest m₀ ins ξc refs)
    {Fare : ℝ → Type 1} (invoice : PaymentTest m₀ ins ξc refs Fare)

set_option maxHeartbeats 400000 in
/-- Reserved for section-worker. Build both lists at the displayed
plan with the data for their invoice. Fix all the physical issues before any replica.
Each day retains the same particular page, receipt and terminal action
for registration and for payment. -/
def IssueAt (j i : ℕ) : Prop :=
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
      ∃ fixed : ∀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
          PhysicalAt m₀ ins ξc (pl := b) (hi := hi) (rq := ν) (alt := alt) Ce pts,
      ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ))
        (prices : P.Label → Fare (a.r.round.k i : ℝ)),
        ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∃ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac ∧
            physical m₀ ins ξc Ce pts bs refs rc ac = fixed ν alt ∧
            Controlled m₀ ins ξc refs Ce pts bs rc d ∧
            invoice Ce pts bs rc ac hn d prices

set_option maxHeartbeats 400000 in
/-- Reserved for worker-3. Give one allowance for each of the three
charges on a label, uniform over all sufficiently late realizations
of the given physical issue with those invoices. -/
def PaymentAt (j i : ℕ) : Prop :=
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
      ∀ j₀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active)
        (chosen : PhysicalAt m₀ ins ξc (pl := b) (hi := hi) (rq := ν) (alt := alt) Ce pts)
        (d : BeforeLength (a.r.round.k i : ℝ)) (prices : P.Label → Fare (a.r.round.k i : ℝ)),
        ∃ U₁ U₂ U₃ : P.Label → ℝ,
        ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∀ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac →
            physical m₀ ins ξc Ce pts bs refs rc ac = chosen →
            Controlled m₀ ins ξc refs Ce pts bs rc d →
            invoice Ce pts bs rc ac hn d prices →
            ∀ ℓ, Nonempty (bs.Charges hn ℓ (G₁ i) (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))

omit [NumberField f.π.F] [Nonempty ϑ] in
set_option maxHeartbeats 400000 in
/-- **The physical offers from an issue and its payment, at one packet, request and
alternative.** This is the step of `physical_offers` after these are fixed.

The tables and margins of the issue (`T₁`, `η₁`), of the payment (`T₂`, `η₂`) and of the
offers (`T₃`, `η₃`) are separate variables with equations between them, for the reason
given at `offers_of_fixed` in `PhysicalIssue.lean`: at the packet the equations hold by
`rfl`, and every other comparison there is between equal terms. -/
private theorem physical_offers_of_fixed {j : ℕ}
    {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime} {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T₁ T₂ T₃ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} (hT : T₁ = T₃) (hT' : T₂ = T₃)
    {η₁ η₂ η₃ : ℝ} (hη : η₁ = η₃) (hη' : η₂ = η₃) {growth : ℝ}
    {j₀ : ℕ} {ν : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}
    (chosen : PhysicalAt m₀ ins ξc (pl := pl) (hi := hi) (rq := ν) (alt := alt) Ce pts)
    (realize : ∃ (d : BeforeLength (a.r.round.k i : ℝ))
        (prices : P.Label → Fare (a.r.round.k i : ℝ)),
      ∀ᶠ n in atTop, ∀ hn : rawStart pl hi P T₁ j₀ ≤ n,
        ∃ (bs : IssuedBelts pl hi P T₁ η₁ (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
          (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
          install Ce pts bs rc ac ∧
          physical m₀ ins ξc Ce pts bs refs rc ac = chosen ∧
          Controlled m₀ ins ξc refs Ce pts bs rc d ∧
          invoice Ce pts bs rc ac hn d prices)
    (price : ∀ (d : BeforeLength (a.r.round.k i : ℝ))
        (prices : P.Label → Fare (a.r.round.k i : ℝ)), ∃ U₁ U₂ U₃ : P.Label → ℝ,
      ∀ᶠ n in atTop, ∀ hn : rawStart pl hi P T₂ j₀ ≤ n,
        ∀ (bs : IssuedBelts pl hi P T₂ η₂ (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
          (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
          install Ce pts bs rc ac →
          physical m₀ ins ξc Ce pts bs refs rc ac = chosen →
          Controlled m₀ ins ξc refs Ce pts bs rc d →
          invoice Ce pts bs rc ac hn d prices →
          ∀ ℓ, Nonempty (bs.Charges hn ℓ growth (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))) :
    ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
      ∀ᶠ n in atTop, ∀ hn : rawStart pl hi P T₃ j₀ ≤ n,
        ∃ (bs : IssuedBelts pl hi P T₃ η₃ (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
          (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
          install Ce pts bs rc ac ∧
          physical m₀ ins ξc Ce pts bs refs rc ac = chosen ∧
          Controlled m₀ ins ξc refs Ce pts bs rc d ∧
          ∀ ℓ, Nonempty (bs.Charges hn ℓ growth (U₁ ℓ) (U₂ ℓ) (U₃ ℓ)) := by
  subst hT hη
  subst hT' hη'
  obtain ⟨d, prices, tail⟩ := realize
  have paid := price d prices
  obtain ⟨U₁, U₂, U₃, pay⟩ := paid
  refine ⟨d, U₁, U₂, U₃, ?_⟩
  filter_upwards [tail, pay] with n day costs hn
  have issued := day hn
  obtain ⟨bs, rc, ac, page, eq, ctrl, bill⟩ := issued
  exact ⟨bs, rc, ac, page, eq, ctrl, costs hn bs rc ac page eq ctrl bill⟩

omit [NumberField f.π.F] [Nonempty ϑ] in
set_option maxHeartbeats 400000 in
/-- The offsets are chosen before using either realization at a length. -/
theorem physical_offers {j i : ℕ}
    (make : IssueAt m₀ ins ξc refs lifts install invoice j i)
    (price : PaymentAt m₀ ins ξc refs lifts install invoice j i) :
    PhysicalOffersAt m₀ ins ξc refs lifts install j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts
  have made := make w₀ G₁ b packet prepared hi stage accurate P Ce pts
  obtain ⟨fixed, realize⟩ := made
  have priced := price w₀ G₁ b packet prepared hi stage accurate P Ce pts
  refine ⟨fixed, ?_⟩
  intro j₀ ν alt
  -- The table and the margin of each of the three sides are found by unification.
  refine physical_offers_of_fixed m₀ ins ξc refs install invoice Ce pts ?_ ?_ ?_ ?_
    (fixed ν alt) (realize j₀ ν alt) (priced j₀ ν alt (fixed ν alt))
  all_goals rfl

set_option maxHeartbeats 400000 in
/-- Use one eventual cutoff on the scale for each working open. -/
theorem offers_on_tail
    (make : ∀ j, ∀ᶠ i in atTop, IssueAt m₀ ins ξc refs lifts install invoice j i)
    (price : ∀ j, ∀ᶠ i in atTop, PaymentAt m₀ ins ξc refs lifts install invoice j i) :
    ∀ j, ∀ᶠ i in atTop, OffersAt m₀ ins ξc refs lifts install j i := by
  intro j
  filter_upwards [make j, price j] with i issue costs
  exact offers_of_physical m₀ ins ξc refs lifts install
    (physical_offers m₀ ins ξc refs lifts install invoice issue costs)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
