import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.CostedLists.WireTariff

/-!
# One origin pool and tariff for a booked packet

Choose the ink for every lift together, at the original order. The scalar
program uses this pool. The common list may use fresh ink at a moved
point, with any one of these original wires as its anchor.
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

variable [Fintype ϑ] {q : WorkingAt z}

open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instBookedInkLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instBookedInkFacts : Arena.Facts := Arena.Facts.holds

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

namespace ModelCert

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "arcSol" => Sol r.P.zeroPoint cover
local notation "p₀" => Fractions.lift r.P.d l.T.origin (isUnit_iff_ne_zero.mpr r.P.regular)
local notation "X₀" t => seedSpread Ls F t
local notation "W₀" t => SeedLine.seedCoords (Ls.line t) (F.frames t) 1

variable (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
  (cert : PriceCert v (SourceTerms.of_frames z P 6) t)
  (A : PriceList q P t) (depth : ℕ)



/-- The tariff on the same paths and lifts as the registered price. -/
def wireTariff (v : BudgetAt z) (j : ℕ) : WireTariff where
  prime := ⟨p, Fact.out⟩
  coeff := A.coeff
  L := A.expansion + M.site.Q.rule.D
  hL := add_nonneg A.hL M.site.Q.rule.nonneg
  paths := A.paths
  shape := A.shape
  ramp := A.ramp
  register := A.register
  lifts := A.lifts
  amount := A.amount
  nonneg := A.nonneg
  cusp := v.regime.C
  delta := A.depth
  time := (ruleCharge M.site.Q).value
  hc := v.regime.depth
  hd := A.hd
  ht := (ruleCharge M.site.Q).pos
  bands := A.band j
  pool := A.pool
  inverse := A.inverse
  geom := A.geom

variable {st : SourceTerms} {tf : ScalarFormats} {c' : PriceCert v st tf}
  (d : PriceInputs q c')

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Both estimates use the pool of the scalar program. The price per
wire and the comparison with the pool also refer to the very same ink. -/
structure OriginInk (i : ℕ) (χ : k →+* qbar) where
  pool : Pool
  ink : ∀ t, arcSol → Ink (W₀ t).Var
  order : pool.e = F.orderUpTo (d.top i)
  tax : pool.tax ≤ 10 * (A.jets + 1)
  arch : ∀ τ : qbar →+* ℂ, pool.w.s (Emb.ofCompleted none τ) ≤ A.joint
  charged : ∀ j, pool.Charged depth (1 + Real.log (a.r.round.k i))
    (M.wireTariff A v j).pool
  heights : ∀ X : ℝ, 1 ≤ X →
    min (PriceBounds.ordinary a.r.window.toBand (a.r.round.k i))
      (1 + Real.log (a.r.round.k i)) ≤ X → pool.Charged depth X A.pool
  origin : ∀ t ξ, PairPriced M.site.patch cover p₀ (OverSpread.pair_zero (C := r.atSeed t) M.site.patch)
    (M.site.right.r ∘ M.site.right.coord) χ ξ M.site.R₀'
    (min z.δ (M.site.S.b.uniform_eq e.gen ℂ_[p]).choose)
    (W₀ t) (Ls.coverBase t) (ink t)
  anchor : ∀ t x ξ, (ink t x).s ξ ≤ pool.w.z ξ
  routes : ∀ t,
    let top := d.top i
    let e₀ := F.orderUpTo top
    let he : Nat.card (GL (F.frames t).I (ZMod (2 ^ top))) ∣ e₀.val :=
      Ls.dvd_orderUpTo F.frames (fun _ => top) (fun _ => le_rfl) t
    10 * (A.jets + 1) ≤ pool.tax ∧ ∀ x,
      let M := ((X₀ t).levelAt χ x (Ls.line t).cusp_mem ((F.frames t).level top)
        ((F.frames t).reduces le_rfl (d.top_pos i))).withOrder e₀ he
      ∀ {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
        (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (ink t x) ((X₀ t).route js sh) γ

variable {M A d depth}

/-- At height one plus the logarithm the common charge is available
even if the ordinary height is smaller. -/
theorem PaidPool.at_origin {d₀ : PriceInputs q cert} (h : M.PaidPool cert A depth d₀)
    (i : ℕ) (hk : 1 ≤ (a.r.round.k i : ℝ)) (χ : k →+* qbar) :
    Nonempty (M.OriginInk A depth d₀ i χ) := by
  obtain ⟨pool, ink, order, tax, arch, fees, pairs, routes⟩ := h.2 i hk χ
  have hlog := Real.log_nonneg hk
  refine ⟨⟨pool, ink, order, tax, arch, fun _ =>
    fees _ (le_add_of_nonneg_right hlog) (min_le_right ..), fees, pairs,
    fun t x => ((routes t).2 x).1, fun t => ?_⟩⟩
  exact ⟨(routes t).1, fun x => ((routes t).2 x).2⟩

variable [∀ t, Finite (Jᵣ t)] {menu : PriceMenu q} {floor : menu.scalar.Z → ℝ} {probe : ℕ}

set_option maxHeartbeats 400000 in
/-- Specialize the book once, before any root, arc, or replicated
measurement. Retain the entire reservation and its issued inputs,
including the scalar bill. The tariff gives the rates on every working
open and the count fixes the common displacement. -/
theorem BothLists.issue_ink (h : M.BothLists menu floor probe d) :
    ∃ (c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
        (clock : ClockBound (F := F) c menu.list),
      let B := M.onProduct c menu.list menu.depth clock M.seed_discs.choose
        M.seed_discs.choose_spec.1
      (∃ T₀ : ℕ → ℝ,
        (⟨_, _, c, M.listed B c T₀⟩ :
          Σ s : SourceTerms, Σ t : ScalarFormats, Σ b : PriceCert v s t, PriceInputs q b) =
          ⟨_, _, c', d⟩) ∧
      c.quote.reservation.count = c'.quote.reservation.count ∧
      (∀ j, d.rates j = (M.wireTariff B v j).table.rates) ∧
      ∀ i : ℕ, 1 ≤ (a.r.round.k i : ℝ) → ∀ χ : k →+* qbar,
        Nonempty (M.OriginInk B menu.depth d i χ) := by
  cases h with
  | book c clock T paid large ranks width covered =>
    exact ⟨c, clock, ⟨T, rfl⟩, rfl, fun _ => rfl, PaidPool.at_origin c covered⟩

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
