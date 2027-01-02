import SectionConjecture.LogBound.TorusSelection.BeltOffers
import SectionConjecture.LogBound.TorusLevels.HDayCover
import SectionConjecture.LogBound.TorusCharts.CentreDegree
import SectionConjecture.LogBound.TorusSelection.SiteFrames

/-!
# The H trace at a packet: the application of the ordered trace comparison

Trperiod 982–1013, trmark 437–483, trmean 190–268 and 316–323. Work in progress for
`HReading.trace_at_packet` (part of #2920): the statement `TraceAt` at one stage from
`MarkedCentres.ordered_seed_trace`. When it is finished it moves into `BeltOffers.lean`,
before `trace_at_packet`.

What `trace_at` does so far, in the order of the choices:

* before the length: the discs of the model at `L₀ = ins.c₀ * κ ^ σ` (`ModelCert.seed_discs`),
  the two strict inequalities of `InDiscs` at the admitted mode (`ProgramMode.admitted`), which
  give `hK` and `L₀ ≤ κ`, the site data `S.b`, `patch`, `right`, `pe`, the prime `p`, the order
  `site.ord`, and the program, jets and length of `d`; this gives the tail in the length `n`;
* at a day: the fields of the belts, with the program of `Controlled` identified with that of
  `d`; `HDay.ofBelts_cover` for the conclusion, with the depth `ins.C` of `Controlled`.

What is open, each marked in the proof:

1. the constants `N₂`, `P₂`, `B₂`, `t₂`, fixed before the packet, and the cutoffs in the scale
   (`ModelCert.reads`, `SeedLines.pair_local_shots`, `CommonAxes.observation_disk`); these make
   the stage `i` late, so the result will take them as a hypothesis on `i`;
2. the application of the tail at the day: the orders, lifts and points of the receipt, the two
   row equations from `rc.rows`, the frame estimates (`SeedSite.frame_estimates`, at
   `site.ord`) and the compact of `compact_accepted`. Three places need a transport:
   `bs.m₀ = j₀ + 3` (`rc.height`), the number of rows (`rc.order.size`), and the slots
   `Sum.inl (S.b.index j)` of the recorded inputs against `ix (pe j)` in the comparison.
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
theorem trace_at (j i : ℕ) : TraceAt m₀ ins ξc refs lifts j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T j₀ ν alt d
  obtain ⟨len, jets, J, α, η', prog⟩ := d
  have N₂ : ℕ := sorry
  have P₂ : ℝ := sorry
  have B₂ : ℝ := sorry
  have t₂ : ℝ := sorry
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
  have trace := MarkedCentres.ordered_seed_trace (q.w j).w Ce Ls F.frames (fun _ => ins.top i)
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
  sorry

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
