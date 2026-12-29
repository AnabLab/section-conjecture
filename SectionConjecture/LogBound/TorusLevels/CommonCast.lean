import SectionConjecture.LogBound.TorusLevels.RequestTrials

/-!
# Cast all marked copies on one successful replica

Trsync 100–131 and 160–176. Intersect the restrictions on the season
and on the replica separately. Copying retains all the physical tests,
including those whose lifts are later discarded.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Counterexample.Coordinates.Prepared
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres PriceRows Scales
attribute [local instance] Packet.ground Packet.tower

open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance commonCastLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples Schanuel Schanuel.Presentation Schanuel.Pairing

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Construction.Regime}
    {a : PreparedPlan r E B t w z₀} {hi : a.plan.threshold ≤ i}
    {P : Packet r E D B U.W t i w.w.q} (v : a.Entries i hi P d Y)

open PricePlan PricePlan.WindowPrograms Volume Flags RecoveredTables Prescribed.Strikes
attribute [local instance] PricePlan.WindowPrograms.finite

variable {N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (a.plan.params i P) Y N}
  {hr : v.programs.rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud (v.programs.rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  (hsel : StrictMono sel) (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))

open Construction Flags Schanuel.ThermalPrice
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open Planning Realization ProductDisks PassiveWindows Plant.Readings MarkedWindows MeasuredFlags
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance commonCastSky : InterpolationSystem := recovery.sky
local instance commonCastRecenter : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

local instance commonCastSound : Presentation.Sound := Presentation.Sound.holds
local instance commonCastValuation : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable
  (alt : Request (2 * f.π.a) d → a.plan.Active)
  (I : Request (2 * f.π.a) d → LogBound.Test → Type)
  (tails : ∀ ν z, I ν z → Decay) (hη : 0 < η) (herr : a.plan.error = η ^ 2 / 12)
  (ht : ∀ ν z t, (tails ν z t).start ≤ a.plan.cutoff ∧
    (tails ν z t).bound a.plan.cutoff ^ 2 ≤ 2 * a.plan.error)
  (ψ : v.programs.Matching pool cloud)
  {z : Construction.Regime} {θ : ∀ l, Thermal (VolumeComparison.tick (sel (u.index l)))}
  {depth : Request (2 * f.π.a) d → LogBound.Test → ℝ}
  {n : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {κ : ℕ → ℕ} {i₀ : ℕ} {B₀ : ℝ}
  {X : Request (2 * f.π.a) d → LogBound.Test → Γ i₀ → ℝ}
  {sam : ThermalSamples.Sample (((κ i₀) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) θ}
  [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
  {p₀ : Plant sam.c z (Book.accuracy (PassiveWindows.allowance η B₀ / 4 / 2)
    (5 * Request.count (2 * f.π.a) d)) (Γ i₀) n}

  (R : Plant.Readings sam p₀ depth X (allowance η B₀))
  (P₀ : ℕ → Flags.Presentation) (t₀ : ℝ)

variable (ok : ∀ m, Positions (w := z) (k := κ) (Γ := Γ)
        (n := n) (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m) → Prop)

local notation "RQ" => Request (2 * f.π.a) d

set_option maxHeartbeats 400000 in
/-- Give the common cast condition for the trial. After fixing a successful
replica it applies to every prepared chart satisfying the condition, with
one set of receiver lists and all requests available together. -/
theorem Entries.RequestTrials.simultaneous
    (h : Entries.RequestTrials v (hr := hr) (κ := κ) (i₀ := i₀) (Γ := Γ) (u := u)
      hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok) :
  ∃ (tests : ∀ ν j x y, {t : Physical.CentreTest (p₀.seed ν j x y) (allowance η B₀) (X ν j x) //
        t.y = R.target ν j x y})
    (receivers : ∀ m, Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok m)),
    ∃ extra : (fest p₀.I p₀.M).Cast → Prop, (∀ᶠ b in p₀.I.season.L, extra b) ∧
      ∀ᶠ m in atTop, u.success m → ∀ (s : Positions (w := z) (k := κ) (Γ := Γ)
          (n := n) (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m))
        (b₁ : Charts (p₀ := p₀) (m := m)), ok m s → extra b₁.cast →
        Prepared (R.usingTests tests) s b₁ → ∀ ν,
          Entries.AtRequest v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ m s b₁
            (receivers m) ν := by
  obtain ⟨tests, receivers, all⟩ := h
  choose extra large on_replica using all
  refine ⟨tests, receivers, fun b => ∀ ν, extra ν b, Filter.eventually_all.2 large, ?_⟩
  filter_upwards [Filter.eventually_all.2 on_replica] with m family
  intro good s b ready restrictions full ν
  exact family ν good s b ready (restrictions ν) full

set_option maxHeartbeats 400000 in
/-- Fill one family of phases with the choices made at each request. On this family
every request reads the actual cells, with the same receiver lists. -/
theorem Entries.RequestTrials.live
    (h : Entries.RequestTrials v (hr := hr) (κ := κ) (i₀ := i₀) (Γ := Γ) (u := u)
      hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok) :
    Entries.LiveTrial v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok := by
  obtain ⟨tests, receivers, extra, season, all⟩ :=
    Entries.RequestTrials.simultaneous v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok h
  refine ⟨tests, extra, season, ?_⟩
  filter_upwards [all] with m read good s b ready restrictions full
  choose φ reads using read good s b ready restrictions full
  refine Entries.fixed_phase v hsel hsq alt I tails hη herr ht ψ R P₀ t₀ m s b
    (fun c => φ c.1 c.2) (receivers m) ?_
  intro strikes₀ j₀ small hok ρ fixed c₀ fits keys c v₀ chosen ν
  exact reads ν (fun c => φ c.1 c.2) (fun _ => rfl) j₀ small hok ρ fixed c₀ fits keys c v₀ chosen

set_option maxHeartbeats 400000 in
/-- Choose the cast at the successful replica before taking positions or
phases. Every copied ordinal still has the paid installation with the
same physical reference and targets, with no good-lift restriction. -/
theorem Entries.RequestTrials.one_cast
    (h : Entries.RequestTrials v (hr := hr) (κ := κ) (i₀ := i₀) (Γ := Γ) (u := u)
      hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok) :
  ∃ (tests : ∀ ν j x y, {t : Physical.CentreTest (p₀.seed ν j x y) (allowance η B₀) (X ν j x) //
        t.y = R.target ν j x y})
    (receivers : ∀ m, Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok m)),
    ∀ᶠ m in atTop, u.success m → ∃ b : Charts (p₀ := p₀) (m := m),
      b.cast.n = m + 3 ∧ ∀ s : Positions (w := z) (k := κ) (Γ := Γ) (n := n)
        (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m),
      let V := R.usingTests tests
      Prepared V s b ∧
      (∀ φ c (j : Fin (copied V s b φ c).m),
        let x := copiedSlot V s b φ c j
        let seed := p₀.seed c.1 c.2 x.1 x.2
        let test := V.test c.1 c.2 x.1 x.2
        let chart := (copied V s b φ c).v j
        chart.R = signal (((κ i₀) ^ 2 : ℕ) : ℝ) (m + 3) ∧
          BoundaryCosts.Cost.Paid chart
            (Book.accuracy (allowance η B₀ / 4 / 2) (5 * Request.count (2 * f.π.a) d)) ∧
          ∃ z : Physical.Installed chart m (allowance η B₀) (X c.1 c.2 x.1),
            z.ref = JointCast.warm (fest p₀.I p₀.M) (fest p₀.I seed.M')
              seed.d seed.d' b.cast.n test.expr ∧
            z.x = (fest p₀.I p₀.M).target seed.d seed.J b.cast (seed.y 0) ∧
            z.y = (fest p₀.I seed.M').target seed.d' seed.J b.cast (V.target c.1 c.2 x.1 x.2) ∧
            z.z = (fest p₀.I seed.M').target seed.d' seed.J' b.cast seed.y') ∧
      (ok m s → ∀ ν, Entries.AtRequest v (hr := hr) hsel hsq alt I tails hη herr ht
        ψ R P₀ t₀ m s b (receivers m) ν) := by
  obtain ⟨tests, receivers, extra, season, all⟩ :=
    Entries.RequestTrials.simultaneous v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok h
  have cast := Plant.Readings.prepare (Y := a.plan.Active) (Γ := Γ) (i := i₀)
    (k := κ) (a := sam) (u := u) (R.usingTests tests) season
  refine ⟨tests, receivers, ?_⟩
  filter_upwards [cast, all] with m paid readAt
  intro successful
  obtain ⟨b, restrictions, installed⟩ := paid
  refine ⟨b, b.height, ?_⟩
  intro s V
  have full : Prepared V s b := installed alt _ s
  exact ⟨full, fun φ c j => Prepared.on_copy V s b φ full c j,
    fun good => readAt successful s b good restrictions full⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
