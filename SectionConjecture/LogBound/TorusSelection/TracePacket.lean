import SectionConjecture.LogBound.TorusSelection.BeltOffers
import SectionConjecture.LogBound.MarkedCentres.OrderedSeedTraceAt
import SectionConjecture.LogBound.TorusLevels.HDayCover
import SectionConjecture.LogBound.TorusCharts.CentreDegree
import SectionConjecture.LogBound.TorusSelection.SiteFrames

/-!
# The H trace at a packet: the application of the ordered trace comparison

Trperiod 982–1013, trmark 437–483, trmean 190–268 and 316–323. Work in progress for
`HReading.trace_at_packet` (part of #2920): the statement `TraceAt` at one stage from
`MarkedCentres.ordered_seed_trace`. When it is finished it moves into `BeltOffers.lean`,
before `trace_at_packet`.

`trace_at` applies `MarkedCentres.ordered_seed_trace_at` completely: every argument that is
data is given, and the statement follows from the proof obligations marked `sorry`. In the
order of the choices:

* before the length: the discs of the model at `L₀ = ins.c₀ * κ ^ σ` (`ModelCert.seed_discs`),
  the two strict inequalities of `InDiscs` at the admitted mode (`ProgramMode.admitted`), the
  compact of `compact_accepted` with the frame estimates at `site.ord`
  (`SeedSite.frame_estimates`), the site data `S.b`, `patch`, `right`, `pe`, the prime `p`, and
  the program, jets and length of `d`; this gives the tail in the length `n`;
* at a day: the fields of the belts, with the program, the page height (`rc.height`) and the
  amplitude of `Controlled` substituted; `HDay.ofBelts_cover` for the conclusion, with the depth
  `ins.C`; then the tail in stages `e1` to `e12`.

Three things about the form, all for the time it takes to compare these terms:

* the orders `marksLeft`, `marksRight` and the points `originalRight` are passed without a
  `fun l =>`, and the base maps and the index types are left to unification: a lambda that is
  passed explicitly stays applied in the later types, and comparing such a term with a field of
  the packet points does not return;
* the common points are passed in the recorded form `packetRight l o`, which
  `ordered_seed_trace_at` allows, and the common lifts are written on exactly these points;
* the number of rows is `rc.order.size`, again through `ordered_seed_trace_at`.

What is open, each a `by sorry` in the stage where it is used:

1. the two thresholds of `CommonAxes.observation_disk` (stage `e5`) and the cutoff of
   `SeedLines.pair_local_shots` (stage `e9`). They make the stage `i` late and belong in the
   statement as hypotheses, like `reads`. The cutoff of the shots mentions the frame estimates,
   so the compact and the constants of `SeedSite.frame_estimates` have to be named outside the
   proof;
2. the branch depths `hsA`, `hcA`, `hsB`, `hcB` (stage `e12`) and the two row equations (the
   last line), all from `rc.rows`: at a label take
   `readA a ((rc.order.arc a).symm ⟨0, (marksLeft …).marks.pos⟩)` for the depths and
   `readA a i` for the row. With these filled in as
   `have r := readA a i; obtain ⟨_, paid, _, _, eq⟩ := r; exact ⟨paid, eq⟩` the proof passes
   the limit of 400,000 heartbeats: it uses about 250,000 without them. So they need a lemma of
   their own, stated for `bs` and `rc` without taking the belts apart. If the comparison of the
   recorded row (`sheetLeft`, `liftLeft`, `packetArcInputs`) with the row of the trace
   comparison (`orderedSheet`, `la`, `Axes.arc … |>.transport`) does not return there either,
   the tickets and the inputs become variables of `ordered_seed_trace_at` with equations, as
   the common points already are.

Heartbeats at the steps, in thousands (of 400): 24 before the first application, 27 for taking
the belts and `Controlled` apart, 45 for the three substitutions, 15 for `choose` on the rows,
90 for the stages `e1` to `e12`, 17 for `rw [hR j]`.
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

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (refs : References m₀ ins)

variable (lifts : ℕ+)

attribute [local instance] Requirements.fin

set_option maxHeartbeats 400000 in
/-- **The trace at one stage** (trmean 190–268), work in progress: see the head of the file. -/
theorem trace_at [∀ t, Nonempty (Jᵣ t)] (small : m₀.CompactAt)
    (hR : ∀ j, ins.R j = ((m₀.site.requirements.prependCut m₀.U).prependCut m₀.V).region q j)
    {N₂ : ℕ} {P₂ B₂ t₂ : ℝ}
    (hN₂ : Fintype.card (m₀.site.S.b.J ⊕ m₀.site.S.b.J) ≤ N₂)
    (hP₂ : m₀.site.A.growth + m₀.site.Q.rule.D ≤ P₂) (hP₂' : 0 ≤ P₂)
    (hB₂ : 0 < B₂) (hB1 : B₂ ≤ 1) (hBC : B₂ ≤ v.regime.C) (hBi : B₂ ≤ ins.C)
    (hBt : B₂ ≤ (TorusLevels.ruleCharge m₀.site.Q).value)
    (ht₂ : 0 < t₂) (ht1 : t₂ ≤ 1) (htl : t₂ ≤ a.r.window.toBand.lower)
    (hts : t₂ ≤ 1 - a.r.window.toBand.δ) (j i : ℕ)
    (reads : m₀.site.Dp.ReadsBoth l.T m₀.site.S.b m₀.site.patch m₀.site.right m₀.site.pe
      (r.P.Cover Bᵣ.ring) ((m₀.site.requirements.prependCut m₀.U).prependCut m₀.V).cuts
      (x.positive.trans_le f.dimension) (q.w j).w.c ⟨p, Fact.out⟩ m₀.site.ord N₂ P₂ B₂ t₂
      (a.r.round.k i)) :
    TraceAt m₀ ins ξc refs lifts j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T j₀ ν alt d
  obtain ⟨len, jets, J, α, η', prog⟩ := d
  have fin : FiniteDimensional Kᵣ Lᵣ := Bᵣ.finiteDimensional
  have hH := m₀.seed_discs.choose_spec.1
  have hP := m₀.seed_discs.choose_spec.2.choose_spec.1
  have hL : 0 ≤ ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent :=
    mul_nonneg ins.hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have discs := m₀.seed_discs.choose_spec.2.choose_spec.2 _ hL
  obtain ⟨disc, hb⟩ := discs
  have anchor : P.Label := fun _ => 0
  have adm := alt.1.admitted
  have size : (1 : ℝ) ≤ a.r.round.k i := by exact_mod_cast P.size.le
  have below := stage.2 _ _ adm
  have hK : m₀.seed_discs.choose * (1 + ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent) <
      v.regime.C * (a.r.round.k i : ℝ) := below.2
  have hl : ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent ≤ (a.r.round.k i : ℝ) := by
    have hσ : alt.1.exponent ≤ 1 := by
      have := adm.2.2
      have := a.r.window.toBand.positive
      unfold Scales.Band.δ at *
      linarith
    have pow : (a.r.round.k i : ℝ) ^ alt.1.exponent ≤ (a.r.round.k i : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le size hσ
    have one : ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent ≤
        m₀.seed_discs.choose * (1 + ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent) := by
      nlinarith [hH, hL]
    exact (one.trans below.1.le).trans pow
  have hC : 0 ≤ v.regime.C := v.regime.depth.le
  have both : (((m₀.site.requirements.prependCut m₀.U).prependCut m₀.V).region q j).ContainsBoth
      (ins.C * (a.r.round.k i : ℝ)) (ins.c₀ * (a.r.round.k i : ℝ) ^ alt.1.exponent) := by
    obtain ⟨_, _, _, _, _, _, _, _, hprep⟩ := prepared
    have h := (hprep i hi).2.2.2 _ _ adm
    rw [hR j] at h
    exact h
  let : Algebra f.π.F m₀.site.patch.A :=
    ((algebraMap k m₀.site.patch.A).comp f.π.incl).toAlgebra
  have cpt := compact_accepted (l := l) (f := f) m₀.site.patch.left m₀.site.patch.right
    m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring) m₀.site.patch.atOrigin m₀.site.patch.pointL
    m₀.site.patch.pointR m₀.site.imm
  have hKc := cpt.choose_spec.1
  have frameE := m₀.site.frame_estimates (SeedFrames.bottomProduct F.frames 1).pos hKc
    (freeze (X := m₀.site.S.b.J) (I := m₀.site.S.b.J))
  obtain ⟨D₁, L₃, hD₁, hL₃, frame⟩ := frameE
  have := m₀.site.Q.ground.finite
  have trace := MarkedCentres.ordered_seed_trace_at (q.w j).w Ce Ls F.frames (fun _ => ins.top i)
    ((Ls.family F.frames).orderUpTo (ins.top i))
    (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))
    m₀.site.Dp ((m₀.site.requirements.prependCut m₀.U).prependCut m₀.V).cuts
    (x.positive.trans_le f.dimension) none m₀.target (le_refl 1) disc (fun _ => ins.top_pos i)
    (pts.2.2.2.2.2.2.2.2.2 anchor) (ν := m₀.site.S.b) (patch := m₀.site.patch)
    (rightData := m₀.site.right) (e₀ := m₀.site.pe) (p' := ⟨p, Fact.out⟩) (c₂ := m₀.site.ord)
    (N₂ := N₂) (P₂ := P₂) (B₂ := B₂) (t₂ := t₂) hP hH hL hK hb hl hC le_rfl jets len prog
  filter_upwards [trace] with n enough
  intro hn bs rc ctl
  obtain ⟨B₀, ι₁, J₀, α₀, ηb, ηb', vb, s₀, mb, M, w₀, d₀, R₀, m₁, m₂, hm, hm', t₁, C₂, ζ,
    r₁, fit, F₀, q₂, hc₂, K₂, hz, D₀, hw, axes, design, lead, inside, arc, common⟩ := bs
  obtain ⟨hprog, hsrc, hready, hη, hord, hSm, hdelta, herror, hSs, hfam, m, rate, hletters, hroom, hrate, hrow⟩ := ctl
  cases hprog
  have height := rc.height.down
  subst height
  subst hη
  have hC : 0 < axes.dep.delta.val := hdelta ▸ ins.hC
  have day := HDay.ofBelts_cover (Y := e.g.roof) b hi P T (z.δ / 100) n j₀ ν alt axes
    design lead inside arc common (div_pos z.hδ (by norm_num)) (ins.R j)
    (c₀ := ins.c₀) (rate := rate) (Emax := ins.Emax j b.plan.env.F) (count := m) hC ins.hc hrow
  have transport : ∀ (C' : ℝ) (_ : C' = ins.C) (hC' : 0 < C'),
      BanksCover e.g.roof (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
        (HDay.ofBelts b hi P T (z.δ / 100) n j₀ ν alt axes design lead inside arc common).lead
        (HDay.ofBelts b hi P T (z.δ / 100) n j₀ ν alt axes design lead inside arc common).inside
        (ins.R j) hC' ins.hc (ins.Emax j b.plan.env.F) →
      BanksCover e.g.roof (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
        (HDay.ofBelts b hi P T (z.δ / 100) n j₀ ν alt axes design lead inside arc common).lead
        (HDay.ofBelts b hi P T (z.δ / 100) n j₀ ν alt axes design lead inside arc common).inside
        (ins.R j) ins.hC ins.hc (ins.Emax j b.plan.env.F) := by
    rintro C' rfl hC' H
    exact H
  apply transport _ hdelta hC
  apply day
  intro q₁ A₁ dir gates first second price
  obtain ⟨family, hmesh, hown⟩ := hfam
  choose σA σB θA θB brA brB emA emB readA readB using rc.rows.down
  have hy : (b.plan.modes P hi).orders.start ≤ n := (PriceRows.ProgramModes.ready hn).1
  have hε := Placements.fixedMargin_pos (show 0 < z.δ / 100 from div_pos z.hδ (by norm_num))
    (P.two (q.w j).w) j₀
  have e1 := enough (b.plan.modes P hi) alt.1 hy j₀ vb rc.sources
    (refs.reference j i rc.late.down rc.ready.down).fixedInstruction.rule.shift hsrc hready
    (w₀ := w₀) rc.order.size M d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw (env := b.plan.env) (q₁ := q₁)
    (M₁ := b.plan.cutoff) (A₁ := A₁)
    (ε := Placements.fixedMargin (a.r.round.k i) (z.δ / 100) j₀)
  have e2 := e1 hε dir gates price e.g.roof rate hrate lead inside
    (Δ := Division.Slots e.Y e.Y f.π.a) (layout := axes.layout) (wind := axes.wind)
    (shift := axes.shift) (ord := axes.ord) (dep := axes.dep) (σ₀ := alt.1.exponent)
  have e3 := e2 (fun ℓ => (arc ℓ).view) (fun ℓ => (common ℓ).view)
  have e4 := e3 ⟨fun t => Sum.inl (m₀.site.S.b.index (m₀.site.pe.symm t)), fun _ _ h =>
    m₀.site.pe.symm.injective (m₀.site.S.b.injective (Sum.inl_injective h))⟩ anchor below.1 hSm
    hord hSs
  have hU : (q.w j).U ⊆ TraceRows.good (Cut.divisors m₀.site.Dp.q
      ((m₀.site.requirements.prependCut m₀.U).prependCut m₀.V).cuts
      (x.positive.trans_le f.dimension)).M := (m₀.holds.2.2 j).2
  have e5 := e4 m₀.site.Q.ground.F m₀.contains_seeds hU (by sorry) (by sorry)
    (by rw [hdelta]; exact both) (C₃ := axes.dep.delta.val) (c₀ := ins.c₀)
  have e6 := e5 hC ins.hc (m₀ := m) (by rw [design]; exact hletters) hroom family hmesh hown
    first second
  have e8 := e6 reads m₀.site.imm m₀.site.Q.rule (RationalRows.weight Complexity.lie)
    m₀.site.A.expansion.chart (m₀.site.Y.targets (a.r.level i)) ⊤
    (fun _ => IntermediateField.mem_top) (designated (ρ := e.Y) (f := f) m₀.site.S.b)
    ⌊(a.r.round.k i : ℝ) ^ 2⌋₊ (fun j => .inl (.inl (m₀.site.S.b.index j)))
    m₀.site.A.growth_nonneg ((Fintype.card_le_of_injective _ Sum.inl_injective).trans hN₂) hP₂
    (OverSpread.pair_zero (C := r) m₀.site.patch)
    (compact := cpt.choose) (D₁ := D₁) (L₃ := L₃) (c₃ := m₀.site.ord)
    (odd := (SeedFrames.bottomProduct F.frames 1).val)
  have e9 := e8 ((Ls.family F.frames).orderUpTo_dvd_two_pow (ins.top i)) frame le_rfl hL₃ hP₂'
    hD₁ hB₂ ht₂ (by sorry) hN₂ (Nat.floor_le (sq_nonneg _)) hB1 (hts.trans adm.2.1) ht1
    (by rw [hSm]; exact mul_le_mul_of_nonneg_right hBC (zero_le_one.trans size))
    (by rw [hdelta]; exact hBi) (by rw [axes.time]; exact hBt)
    (by rw [axes.exponent]; exact htl.trans adm.1.1) (by rw [herror]; exact hBi) pts.1
  have e10 := e9 (fun j => Sum.inr (Sum.inl (m₀.site.S.b.index j)))
    (fun j => congrArg (fun t => (Sum.inr (Sum.inl (m₀.site.S.b.index t)) :
      Bool ⊕ Division.Slots e.Y e.Y f.π.a)) (m₀.site.pe.symm_apply_apply j).symm)
    (fun _ => wire_free _)
  have e11 := e10 (fun ℓ => (arc ℓ).leadPort) (fun _ _ => rfl)
    (fun ℓ x => (arc ℓ).degree (.inl x)) (fun ℓ x => (arc ℓ).depth (.inl x)) _
    (marksLeft (pl := b) (hi := hi) (rq := ν) (alt := alt) m₀ ins ξc Ce pts)
    (marksRight (pl := b) (hi := hi) (rq := ν) (alt := alt) m₀ ins ξc Ce pts)
    rc.order.arc rc.order.common
    (fun l => (packetLeft m₀ Ce pts l).symm.trans (packetRight m₀ Ce pts l))
    (originalRight m₀ Ce pts) (fun l o => (pts.2.2.2.1 l).choose_spec.1 o)
    (fun l o => (pts.2.2.2.1 l).choose_spec.2.1 o) (fun l o => (pts.2.2.2.1 l).choose_spec.2.2 o)
    (fun l o => pts.1.toRingEquiv.toRingHom.comp
      (originalRight m₀ Ce pts l (packetRight m₀ Ce pts l o)))
    (by
      intro l o
      have h : packetRight m₀ Ce pts l =
          (marksRight (pl := b) (hi := hi) (rq := ν) (alt := alt) m₀ ins ξc Ce pts l).base := rfl
      have h' := congrArg (fun e : (packetPair m₀ Ce pts l).Γ (packetIndex m₀ Ce pts l) ≃ _ =>
        pts.1.toRingEquiv.toRingHom.comp (originalRight m₀ Ce pts l (e o))) h
      exact h')
  have e12 := e11
    (fun l τ acc o => cpt.choose_spec.2.choose_spec.2 (q.w j).U (small j) (Ce l) pts.1 τ acc
      (fun o => originalRight m₀ Ce pts l (packetRight m₀ Ce pts l o))
      (fun o => (pts.2.2.2.1 l).choose_spec.1 _) (fun o => (pts.2.2.2.1 l).choose_spec.2.1 _) o)
    (fun l o => arcLift (C := r) (u := fun y : e.Y => y.val) (ν := m₀.site.S.b)
      (B := m₀.site.patch) (right := m₀.site.right.r ∘ m₀.site.right.coord)
      m₀.site.right.etale (Ce l).ext.toQ (packetLeft m₀ Ce pts l o))
    (fun l o => commonLift (C := r) (u := fun y : e.Y => y.val) (ν := m₀.site.S.b)
      (B := m₀.site.patch) (right := m₀.site.right.r ∘ m₀.site.right.coord)
      m₀.site.right.etale (pts.1.toRingEquiv.toRingHom.comp
        (originalRight m₀ Ce pts l (packetRight m₀ Ce pts l o))))
    brA brB σA σB θA θB
    (fun ℓ t => by cases t <;> exact (arc ℓ).moving _)
    (fun ℓ t => by cases t <;> exact (common ℓ).moving _)
    (by sorry) (by sorry) (by sorry) (by sorry)
    emA emB
  rw [hR j]
  exact e12 (by sorry) (by sorry)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
