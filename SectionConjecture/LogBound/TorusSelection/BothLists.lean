import SectionConjecture.LogBound.TorusSelection.BinLevels
import SectionConjecture.LogBound.SeedEstimates.BothRates
import SectionConjecture.LogBound.TorusSelection.LiftPrices

/-!
# The scalar depth in the price of a seed design

Trchoice 348–425. Keep the chosen common fibre, the disc radius,
and both invoices when admitting the simultaneous rank bound. The
scalar demand is computed at the speed of this same grid.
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

local instance instJointPriceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instJointPriceFacts : Arena.Facts := Arena.Facts.holds

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

namespace ModelCert

variable (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
  (menu : PriceMenu q) [∀ t, Finite (Jᵣ t)]
  (floor : menu.scalar.Z → ℝ) (probe : ℕ)

local notation "movingTerms" => SourceTerms.of_frames z menu.frames 6

/-- Add the ink cost at the moved common point to the entry on the
same seed and original lift. The coefficient `V N t` is uniform over
the labels and sheets, with N the actual seat count. -/
def atBoth (v : BudgetAt z) (N : ℕ) (V : ℕ → ϑ → ℝ) : PriceMenu q :=
  let m := M.atCount menu v N
  { m with list := { m.list with
      amount := fun x => m.list.amount x + max 0 (V N x.1)
      nonneg := fun x => add_nonneg (m.list.nonneg x) (le_max_left ..) } }

/-- The origin pool, the common inverse and the common ink have
separate charges. The original geometric term remains unchanged. -/
theorem atBoth_cost (c' : PriceCert v (movingTerms) menu.scalar) (V : ℕ → ϑ → ℝ)
    (x : ϑ × Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring)) :
    let N := c'.quote.reservation.count
    let A := M.onProduct c' (M.atBoth menu v N V).list menu.depth
      (F.clock_order N menu.list.bottom.val)
      M.seed_discs.choose M.seed_discs.choose_spec.1
    (M.site.common_inverse q).choose x.1 + (A.pool : ℝ) +
      (Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D) + 4) +
      A.geom + 4 + V N x.1 ≤ A.amount x :=
  add_le_add (M.atCount_cost menu c' x) (le_max_right _ _)

/-- Reserve the origin contribution once on a nonempty original
fibre. Adding the moved ink to the table preserves that reservation. -/
theorem atBoth_origin (c' : PriceCert v (movingTerms) menu.scalar) (V : ℕ → ϑ → ℝ)
    (h : Nonempty (ϑ × Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))) :
    let N := c'.quote.reservation.count
    let A := M.onProduct c' (M.atBoth menu v N V).list menu.depth
      (F.clock_order N menu.list.bottom.val)
      M.seed_discs.choose M.seed_discs.choose_spec.1
    ∃ x, A.inverse + (A.pool : ℝ) +
      (Radial.archRate ⟨p, Fact.out⟩ A.coeff (A.expansion + M.site.Q.rule.D) + 4) +
      A.geom + 4 ≤ A.amount x := by
  obtain ⟨x, hx⟩ := M.atCount_origin menu c' h
  exact ⟨x, hx.trans (le_add_of_nonneg_right (le_max_left 0 (V c'.quote.reservation.count x.1)))⟩

/-- The prepared price with a common rank for the two lists.
The scalar probe order is bounded before a point is observed. -/
inductive BothLists : ∀ {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf}, PriceInputs q cert → Prop where
  | book (cert : PriceCert v (movingTerms) menu.scalar)
      (clock : ClockBound (F := F) cert menu.list)
      (T₀ : ℕ → ℝ)
      (paid : menu.frames.ReservedRates menu.list.frames.routes menu.list.frames.size
        menu.list.frames.threshold cert.quote.reservation
        (M.tariff (M.onProduct cert menu.list menu.depth clock M.seed_discs.choose
          M.seed_discs.choose_spec.1) v) T₀)
      (large : ∀ j, menu.list.lower j ≤ T₀ j)
      (ranks : probe ≤ paid.rank ∧ ∀ z, menu.scalar.rankBound z ≤ paid.rank)
      (width : ∀ j z, menu.scalar.tourDepth paid.rates.rates.speed floor z ≤ T₀ j)
      (covered :
        let A := M.onProduct cert menu.list menu.depth clock M.seed_discs.choose
          M.seed_discs.choose_spec.1
        M.PaidPool cert A menu.depth (M.listed A cert T₀)) :
      BothLists (M.listed (M.onProduct cert menu.list menu.depth clock
        M.seed_discs.choose M.seed_discs.choose_spec.1) cert T₀)

variable {M menu floor probe} {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} {d : PriceInputs q cert}

omit [NumberField f.π.F] in
/-- Recover the original packet and pool specification. -/
theorem BothLists.onMenu (h : M.BothLists menu floor probe d) : M.OnMenu menu d := by
  cases h with
  | book c clock T paid large _ _ covered =>
    exact .reserve c clock _ (.reserve c T paid large) covered

omit [NumberField f.π.F] in
/-- When the two desk indices are fixed per request, carrying the
menu through the rank and pool estimates retains that same map.
The active key still determines the ticket and the raw occurrence. -/
theorem BothLists.fixed_formats (h : M.BothLists menu floor probe d)
    (choose : Request (2 * f.π.a) a.d → Choices menu.frames.formats menu.scalar)
    (fixed : ∀ j g i hi packet ν y, menu.list.pick j g i hi packet ν y = choose ν) :
    ∃ tags : Request (2 * f.π.a) a.d → Choices st.formats tf, HEq tags choose ∧
      ∀ j g i hi packet ν y, d.pick j g i hi packet ν y = tags ν ∧
        d.five j g i hi packet ν y = (d.books j).templates (ν, tags ν) := by
  have same : ∃ tags : Request (2 * f.π.a) a.d → Choices st.formats tf, HEq tags choose ∧
      ∀ j g i hi packet ν y, d.pick j g i hi packet ν y = tags ν := by
    cases h
    exact ⟨choose, HEq.rfl, fixed⟩
  obtain ⟨tags, ht, pick⟩ := same
  refine ⟨tags, ht, fun j g i hi packet ν y => ⟨pick j g i hi packet ν y, ?_⟩⟩
  exact congrArg (fun l => (d.books j).templates (ν, l)) (pick j g i hi packet ν y)

omit [NumberField f.π.F] in
/-- The payment used in the retained ordinary bank and in its terminal
test. The number of pure steps counts just the coordinates of the
installed layout. -/
theorem BothLists.terminal (h : M.BothLists menu floor probe d) (j : ℕ)
    (b : menu.list.paths) {κ g : ℝ} (price : (d.rates j).Paid κ g) :
    let n := (Fintype.card (menu.list.shape b).Q : ℝ)
    let Cr := 70 * (n + 1)
    (d.rates j).Covers κ (n * Cr) ∧ n * Cr ≤ g ∧ n ≤ g ∧
      120 * (d.rates j).ceiling * (1 + n) ≤ κ ^ 8 := by
  have cov : (d.rates j).Covers κ ((Fintype.card (menu.list.shape b).Q : ℝ) *
      (70 * (Fintype.card (menu.list.shape b).Q + 1 : ℝ))) := by
    cases h with
    | book c' clock T _ _ _ _ _ =>
      exact M.listed_regular (M.onProduct c' menu.list menu.depth clock
        M.seed_discs.choose M.seed_discs.choose_spec.1) c' T j b κ
  have hCr : 1 ≤ 70 * (Fintype.card (menu.list.shape b).Q + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (menu.list.shape b).Q)]
  exact ⟨cov, price.copies hCr cov⟩

omit [NumberField f.π.F] in
/-- Increase the grid rank before the demands are imposed. The
charge for the pool and the chosen level do not depend on the new
height allowance. -/
theorem OnMenu.both (h : M.OnMenu menu d) (floor : menu.scalar.Z → ℝ) (probe : ℕ) :
    ∃ d' : PriceInputs q cert, M.BothLists menu floor probe d' := by
  cases h with
  | reserve c clock d offered covered =>
    cases offered with
    | reserve c T paid large =>
      obtain ⟨T', b, le, _, _, _, h₁, h₂, hw⟩ := paid.both menu.scalar floor probe
      exact ⟨_, .book c clock T' b (fun j => (large j).trans (le j)) ⟨h₁, h₂⟩ hw covered⟩

section

open Availability FlagGeneration FlagRealization FormalFlags
open SeedEstimates.CircleSeed.GeometricTree.Ordinary HodgeBounds.DiagramBounds Seating
attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P₀ : MarkedSystems.Desk K → Prop}
    {ok : Inputs P₀} {D : Subtype P₀} {ι : Type} [Finite ι]
    {h₀ d₀ r₀ : ι → ℕ} {s : ι → LivePlan ok D}
    {Z : ∀ t, Panel 2 D.1 (PeriodFlags.Ix (h₀ t) (d₀ t) (r₀ t))}
    {G₀ : ∀ t, ModuleFlag K (PeriodFlags.Ix (h₀ t) (d₀ t) (r₀ t))}
    {plan : ∀ t, CentralPlan ok D (Z t) (G₀ t) (s t)}
    (cols : ∀ t, DisplayColumns (plan t))

/-- Changing the common charge at the final seat count preserves
the levels of all bins. Apply this to either of the two lists. -/
theorem BothLists.at_count_levels (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ)
    (probe : ℕ) (V : ℕ → ϑ → ℝ) (paid : M.BothLists
      (M.atBoth (menu.for_columns cols) v cert.quote.reservation.count V) floor probe d)
    (i : ℕ) {B : Type} {R : B → ℕ → Type} (p : Plan R cert.quote.reservation.count)
    (fit : p.Fits (a.r.round.k i : ℝ)) :
    menu.list.bottom.val ≤ d.bottom.val ∧
    ∀ j, (p.bin j).r.len ≤ d.top i ∧
      ∀ t, (p.bin j).r.len + (↑((cols t).m * (cols t).n) : ℤ_[2]).valuation ≤ d.top i := by
  let m := M.atBoth (menu.for_columns cols) v cert.quote.reservation.count V
  let before := { m with list := { m.list with bottom := menu.list.bottom } }
  exact OnMenu.bin_levels cols before paid.onMenu i p fit

end

variable (M menu floor probe)

omit [NumberField f.π.F] in
private theorem priced_rows (c' : PriceCert v (movingTerms) menu.scalar) :
    ∃ d : PriceInputs q c', M.BothLists menu floor probe d := by
  have clock : ClockBound (F := F) c' menu.list :=
    F.clock_order c'.quote.reservation.count menu.list.bottom.val
  obtain ⟨d, hd, _, paid⟩ := M.offer_product c' menu.list menu.depth clock
    M.seed_discs.choose M.seed_discs.choose_spec.1
  have h : M.OnMenu menu d := .reserve c' clock d hd paid
  exact h.both floor probe

set_option maxHeartbeats 400000 in
/-- The exact existential of the two price lists with the number
of lifts charged at the actual count. The speed used for the scalar
rows is fixed by the same grid as the moving price. -/
theorem price_both (V : ℕ → ϑ → ℝ) :
    ∃ (v : BudgetAt z) (st : SourceTerms) (tf : ScalarFormats) (c' : PriceCert v st tf)
      (d : PriceInputs q c'),
      M.BothLists (M.atBoth menu v c'.quote.reservation.count V) floor probe d := by
  obtain ⟨v, ⟨c'⟩⟩ := price_cert (movingTerms) menu.scalar z
  let m := M.atBoth menu v c'.quote.reservation.count V
  exact ⟨v, _, _, c', M.priced_rows m floor probe c'⟩

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
