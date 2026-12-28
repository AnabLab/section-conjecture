import SectionConjecture.LogBound.TorusSelection.TraceDiscs
import SectionConjecture.LogBound.TorusSelection.ReservedTrace
import SectionConjecture.LogBound.SeedEstimates.ChartLimits
import SectionConjecture.LogBound.CostedLists.WireMenu
import SectionConjecture.LogBound.TorusLevels.IssuedReceiver

/-!
# The issued frames and trace on a model

The moving and scalar alphabets are fixed before the joint reservation.
The coefficient of the time axis and the trace region come from this
model. One stage suffices for the two strict disc inequalities.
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
variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
attribute [local instance] ListTerms.finite ListTerms.tails

variable [Fintype ϑ] [NumberField f.π.F] {q : WorkingAt z}


open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The chart names and their capacities, in the index order of the frame covers. -/
structure FrameList (P : FramePages.{0}) where
  name : ∀ z, (Σ b, (P.frames z b).Tag) → Type
  routes : ∀ z j, ShearRoutes (P.formats.block z j).gen (name z j)
  size : ∀ z, (Σ b, (P.frames z b).Tag) → ℝ
  threshold : ℕ

variable {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

/-- Fixed data of the two chart substitutions and of the menu, before
choosing temperature floors for the grids. -/
structure PriceList (q : WorkingAt z) (P : FramePages.{0}) (t : ScalarFormats) where
  frames : FrameList P
  length : ℕ
  jets : ℕ
  coeff : ℕ
  dimension : ℕ
  expansion : ℝ
  hL : 0 ≤ expansion
  joint : ℝ
  origin : ℝ
  hK : 0 ≤ origin
  depth : ℝ
  hd : 0 < depth
  disc : ℝ
  hH : 1 ≤ disc
  lower : ℕ → ℝ
  format : ℕ → ℝ
  terminal : ℕ → ℝ
  receiver : ℕ → ℝ
  bottom : ℕ+
  band : ℕ → ℝ
  paths : Type
  [steps : Fintype paths]
  shape : paths → PadicSchanuel.Polylogarithm.Shape
  ramp : paths → ℕ
  register : paths → Type
  [width : ∀ j, Fintype (register j)]
  lifts : Type
  [labels : Fintype lifts]
  amount : lifts → ℝ
  nonneg : ∀ x, 0 ≤ amount x
  pool : ℕ
  inverse : ℝ
  geom : ℝ
  pick : ∀ j (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ), g.threshold ≤ i →
    Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q → Request (2 * f.π.a) a.d → g.Active → Choices P.formats t

attribute [instance] PriceList.steps PriceList.width PriceList.labels

namespace ModelCert

variable (M : ModelCert r C Ls F Menus C₀ q) (A : PriceList q P t)
  (cert : PriceCert v (SourceTerms.of_frames z P 6) t)

/-- One archimedean bound for every seed in the cover. -/
def routeBound : ℝ := ∑ i, M.site.pD i

omit [NumberField f.π.F] in
theorem route_le (i : ϑ) : M.site.pD i ≤ M.routeBound :=
  Finset.single_le_sum (f := M.site.pD) (fun j _ => M.site.hpD j) (Finset.mem_univ i)

/-- The actual digit rule, time charge and measured pitch determine
the tariff. No receiver mark enters its definition. -/
def tariff (v : BudgetAt z) : WireLimits :=
  WireLimits.forCharts M.site.Q.rule a.r.window.toBand A.coeff A.dimension A.length A.jets
    A.hL A.hK (show 0 ≤ max M.routeBound A.joint from
      le_max_of_le_left (Finset.sum_nonneg fun i _ => M.site.hpD i))
    v.regime.depth.le (ruleCharge M.site.Q).pos A.hd A.hd

/-- Charge each pure coordinate once, keep the displacement and the
clock separate, and use a single pool and order for both charts. -/
def table (v : BudgetAt z) (j : ℕ) : PacketTable Unit A.paths (Option (A.paths ⊕ Option Empty)) :=
  PacketTable.wireMenu ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D)
    A.shape A.ramp A.register A.amount v.regime.C A.depth (ruleCharge M.site.Q).value
    v.regime.depth A.hd (ruleCharge M.site.Q).pos 0 (A.band j) A.pool A.inverse A.geom
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)

/-- The height for each list is the only choice left after collecting
the demands from both families. -/
def listed (T₀ : ℕ → ℝ) : PriceInputs q cert :=
  M.inputs cert T₀ A.format A.terminal A.receiver (fun j => (M.table A v j).rates)
    0 A.bottom (M.tariff A v)
    (cert.traceControl (fun _ => A.disc) (fun _ => A.jets) (fun _ => A.length))
    A.depth (1 / (2 * A.disc)) A.hd (cert.trace_discs A.hH).1 A.pick

/-- Only a reservation on the two fixed format lists gives these prices.
The quantified books are the ones on the actual limits and paid floors. -/
inductive Offered : ∀ {s : SourceTerms} {t' : ScalarFormats}
    {c' : PriceCert v s t'}, PriceInputs q c' → Prop where
  | reserve (c' : PriceCert v (SourceTerms.of_frames z P 6) t)
      (T₀ : ℕ → ℝ)
      (paid : P.ReservedRates A.frames.routes A.frames.size A.frames.threshold
        c'.quote.reservation (M.tariff A v) T₀)
      (extra : ∀ j, A.lower j ≤ T₀ j) :
      Offered (M.listed A c' T₀)

omit [NumberField f.π.F] in
/-- The grid and scalar floors are chosen on the same reservation. -/
theorem offer : ∃ d : PriceInputs q cert, M.Offered A d := by
  obtain ⟨w, T₀, paid, eq, extra⟩ := P.reserve_prices A.frames.routes A.frames.size
    A.frames.threshold cert.quote.reservation (fun _ _ _ => M.tariff A v) A.lower
  subst w
  exact ⟨_, .reserve cert T₀ paid extra⟩

omit [NumberField f.π.F] in
/-- The regular charge in the resulting table counts the scheduled
steps of the scalar shape, independently of the day. -/
theorem listed_regular (T₀ : ℕ → ℝ) (j : ℕ) (b : A.paths) (κ : ℝ) :
    let d := (Fintype.card (A.shape b).Q : ℝ)
    ((M.listed A cert T₀).rates j).Covers κ (d * (70 * (d + 1))) :=
  PacketTable.wire_regular ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D)
    A.shape A.ramp A.register A.amount v.regime.C A.depth (ruleCharge M.site.Q).value
    v.regime.depth A.hd (ruleCharge M.site.Q).pos 0 (A.band j) A.pool A.inverse A.geom
    (fun _ => 0) (fun _ => 0) (fun _ : Empty => 0) (fun _ => 0) b κ

end ModelCert

/-- The two tests in the H trace that use strict inequalities. The
coefficient belongs to the issued table, including the time axis. -/
def PriceInputs.InDiscs {s : SourceTerms} {t' : ScalarFormats}
    {c' : PriceCert v s t'} (d : PriceInputs q c') (H : ℝ) (i : ℕ) : Prop :=
  ∀ α σ, a.r.window.admits α σ →
    let κ := (a.r.round.k i : ℝ)
    H * (1 + d.c₀ * κ ^ σ) < κ ^ σ ∧
    H * (1 + d.c₀ * κ ^ σ) < v.regime.C * κ

variable {M : ModelCert r C Ls F Menus C₀ q} {A : PriceList q P t}

omit [NumberField f.π.F] in
/-- This part of the stage condition for `seed_make` holds before
the registered day, simultaneously at every depth. -/
theorem ModelCert.Offered.discs {s : SourceTerms} {t' : ScalarFormats}
    {c' : PriceCert v s t'} {d : PriceInputs q c'} (h : M.Offered A d) :
    ∀ᶠ i in atTop, d.InDiscs A.disc i := by
  cases h with
  | reserve c' T₀ paid extra => exact (c'.trace_discs A.hH).2

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
