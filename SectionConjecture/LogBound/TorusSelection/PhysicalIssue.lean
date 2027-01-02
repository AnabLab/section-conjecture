import SectionConjecture.LogBound.TorusSelection.BeltOffers

/-!
# Choose the planted order from a uniform physical issue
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

local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a
local notation "levels₁" => (fun _ : ϑ => ins.top i)
local notation "ordA" l:max =>
  marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

variable (refs : References m₀ ins)

set_option maxHeartbeats 400000 in
/-- Any two realizations of one physical order restrict to each other,
including all repeats, even with different replica lengths. -/
theorem restricts_of_physical (root : ArcPrototype m₀ ins ξc (hi := hi) Ce pts refs rq alt)
    (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁)
    (same : physical m₀ ins ξc Ce pts b₁ refs rc ac =
      physical m₀ ins ξc Ce pts root.belts refs root.receipt root.actions) :
    Restricts m₀ ins ξc Ce pts b₁ refs root rc ac := by
  exact PhysicalIssue.agrees_of_eq same

set_option maxHeartbeats 400000 in
/-- The belt producer fixes the physical data once. At each replica
it issues the two lists, in the original order, with its own digits and
terminal units. A single receipt both pays and realizes the fixed data.
The registered table at each mark is part of this equality. -/
def PhysicalOffersAt (lifts : ℕ+) (install : PageTest m₀ ins ξc refs) (j i : ℕ) : Prop :=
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
      ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
        ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∃ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac ∧
            physical m₀ ins ξc Ce pts bs refs rc ac = fixed ν alt ∧
            Controlled m₀ ins ξc refs Ce pts bs rc d ∧
            ∀ ℓ, Nonempty (bs.Charges hn ℓ (G₁ i) (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))

/-- Belts, a receipt and actions with a property give a representative with that property,
whatever the three families. `offers_of_fixed` uses it for an `ArcPrototype`, so that the
families are read off the prototype and not written again. -/
theorem Representative.exists_of {T : Type*} {B : ℕ → ℕ → T → Type*}
    {R : ∀ {j n t}, B j n t → Type*} {A : ∀ {j n t}, B j n t → Type*}
    (Q : ∀ {j n t} (b : B j n t), R b → A b → Prop) {j n : ℕ} {t : T}
    (h : ∃ (b : B j n t) (r : R b) (a : A b), Q b r a) :
    ∃ root : Representative T B R A, Q root.belts root.receipt root.actions :=
  let ⟨b, r, a, hq⟩ := h
  ⟨⟨j, n, t, b, r, a⟩, hq⟩

omit [NumberField f.π.F] [Nonempty ϑ] in
set_option maxHeartbeats 400000 in
/-- An installed realization of a physical issue at the margin `η₁` is one at any equal
margin `η₂`. The two margins are variables, so that the step from the margin of
`PhysicalOffersAt` to the one of `ArcPrototype` is a substitution. Both are `z.δ / 100`. -/
private theorem issued_of_margin (install : PageTest m₀ ins ξc refs) {η₁ η₂ : ℝ} (h : η₁ = η₂)
    {T₁ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {n₁ j₁ : ℕ}
    {ν : Request (2 * f.π.a) a.d} {y : pl.plan.Active}
    {fixed : PhysicalAt m₀ ins ξc (pl := pl) (hi := hi) (rq := ν) (alt := y) Ce pts}
    (use : ∃ (bs : IssuedBelts pl hi P T₁ η₁ (Division.Slots e.Y e.Y f.π.a) ins.r₀
          (TorusLevels.ruleCharge m₀.site.Q).value n₁ j₁ ν y)
        (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
        install Ce pts bs rc ac ∧ physical m₀ ins ξc Ce pts bs refs rc ac = fixed) :
    ∃ (bs : IssuedBelts pl hi P T₁ η₂ (Division.Slots e.Y e.Y f.π.a) ins.r₀
          (TorusLevels.ruleCharge m₀.site.Q).value n₁ j₁ ν y)
        (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
        install Ce pts bs rc ac ∧ physical m₀ ins ξc Ce pts bs refs rc ac = fixed := by
  subst h
  exact use

set_option maxHeartbeats 400000 in
/-- **The offers from one fixed physical issue, at one packet.** This is the step of
`offers_of_physical` after the packet, the centres and the points are fixed.

The table and the margin of the issue (`T₁`, `η₁`) and those of the offers (`T₂`, `η₂`) are
separate variables, with `T₁ = T₂` and `η₁ = η₂ = z.δ / 100`. At the packet they are the same
expressions, but `PhysicalOffersAt`, `OffersAt` and `ArcPrototype` each carry their own
auxiliary proofs inside them. Stated on variables, every comparison at the packet is between
equal terms, and the three equations hold by `rfl`. -/
private theorem offers_of_fixed (install : PageTest m₀ ins ξc refs)
    {T₁ T₂ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} (hT : T₁ = T₂)
    {η₁ η₂ : ℝ} (hη : η₁ = η₂) (margin : η₁ = z.δ / 100) {growth : ℝ}
    (fixed : ∀ (ν : Request (2 * f.π.a) a.d) (alt : pl.plan.Active),
      PhysicalAt m₀ ins ξc (pl := pl) (hi := hi) (rq := ν) (alt := alt) Ce pts)
    (realize : ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
      ∀ᶠ n in atTop, ∀ hn : rawStart pl hi P T₁ j₀ ≤ n,
        ∃ (bs : IssuedBelts pl hi P T₁ η₁ (Division.Slots e.Y e.Y f.π.a) ins.r₀
            (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
          (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
          install Ce pts bs rc ac ∧
          physical m₀ ins ξc Ce pts bs refs rc ac = fixed ν alt ∧
          Controlled m₀ ins ξc refs Ce pts bs rc d ∧
          ∀ ℓ, Nonempty (bs.Charges hn ℓ growth (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))) :
    ∃ arcs : Prototypes m₀ ins ξc Ce pts refs install pl hi,
      ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
        ∀ᶠ n in atTop, ∀ hn : rawStart pl hi P T₂ j₀ ≤ n,
          ∃ (bs : IssuedBelts pl hi P T₂ η₂ (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac ∧
            Restricts m₀ ins ξc Ce pts bs refs (arcs.arc ν alt) rc ac ∧
            Controlled m₀ ins ξc refs Ce pts bs rc d ∧
            ∀ ℓ, Nonempty (bs.Charges hn ℓ growth (U₁ ℓ) (U₂ ℓ) (U₃ ℓ)) := by
  classical
  subst hT hη
  -- Each fact is named before it is taken apart (see `packet_days`).
  have exists_rep : ∀ ν alt, ∃ root : ArcPrototype m₀ ins ξc
        (pl := pl) (hi := hi) Ce pts refs ν alt,
      install Ce pts root.belts root.receipt root.actions ∧
      physical m₀ ins ξc Ce pts root.belts refs root.receipt root.actions = fixed ν alt := by
    intro ν alt
    have first := realize 0 ν alt
    obtain ⟨_, _, _, _, tail⟩ := first
    have late := (tail.and (eventually_ge_atTop (rawStart pl hi P T₁ 0))).exists
    obtain ⟨n, use, hn⟩ := late
    have used := use hn
    obtain ⟨bs, rc, ac, page, eq, _⟩ := used
    -- The margin of the prototype is found by unification, and `margin` identifies it.
    refine Representative.exists_of (j := 0) (n := n) (t := T₁)
      (Q := fun {_ _ _} b r a => install Ce pts b r a ∧
        physical m₀ ins ξc Ce pts b refs r a = fixed ν alt) ?_
    refine issued_of_margin m₀ ins ξc Ce pts refs install ?_ ⟨bs, rc, ac, page, eq⟩
    exact margin
  choose arc page same using exists_rep
  refine ⟨⟨arc, ⟨page⟩⟩, ?_⟩
  intro j₀ ν alt
  have later := realize j₀ ν alt
  obtain ⟨d, U₁, U₂, U₃, tail⟩ := later
  refine ⟨d, U₁, U₂, U₃, ?_⟩
  filter_upwards [tail] with n use hn
  have used := use hn
  obtain ⟨bs, rc, ac, checkPage, eq, paid⟩ := used
  have restricted := restricts_of_physical m₀ ins ξc Ce pts bs refs (arc ν alt) rc ac
      (eq.trans (same ν alt).symm)
  exact ⟨bs, rc, ac, checkPage, restricted, paid⟩

set_option maxHeartbeats 400000 in
/-- Choose a format for the planted reading at level zero. Every new
replica then agrees at each marked ordinal by the projection of its
physical issue, independently of the number of terminal windows. -/
theorem offers_of_physical (lifts : ℕ+) (install : PageTest m₀ ins ξc refs)
    {j i : ℕ} (issue : PhysicalOffersAt m₀ ins ξc refs lifts install j i) :
    OffersAt m₀ ins ξc refs lifts install j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts
  have issued := issue w₀ G₁ b packet prepared hi stage accurate P Ce pts
  obtain ⟨fixed, realize⟩ := issued
  -- The table and the margin of each side are found by unification.
  refine offers_of_fixed m₀ ins ξc Ce pts refs install ?_ ?_ ?_ fixed realize
  all_goals rfl

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
