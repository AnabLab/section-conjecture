import SectionConjecture.LogBound.TorusSelection.PriceProduct
import SectionConjecture.LogBound.TorusSelection.ModelDiscs

/-!
# The price predicate for the registered seed design

The menu of actual pages precedes the regime. A certificate names the
issued reservation and the charged product at that reservation's order.
The additional condition on stages reads the radius of the same model.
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

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  {v : BudgetAt z} {P : FramePages.{0}} {t : ScalarFormats}

/-- The moving and scalar formats and the numerical data known when
the working opens are chosen. The product order and disc constant are
filled in by the corresponding model after pricing the reservation. -/
structure PriceMenu (q : WorkingAt z) where
  frames : FramePages.{0}
  scalar : ScalarFormats
  list : PriceList q frames scalar
  depth : ℕ

namespace ModelCert

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "arcSol" => Sol r.P.zeroPoint cover
local notation "p₀" => Fractions.lift r.P.d l.T.origin (isUnit_iff_ne_zero.mpr r.P.regular)
local notation "X₀" t => seedSpread Ls F t
local notation "W₀" t => SeedLine.seedCoords (Ls.line t) (F.frames t) 1

variable (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
  (cert : PriceCert v (SourceTerms.of_frames z P 6) t)
  (A : PriceList q P t) (depth : ℕ)


/-- At each height and coefficient embedding there is one ink table
and one pool for all the seeds and all their ordered routes. -/
def PaidPool (d : PriceInputs q cert) : Prop :=
  0 ≤ A.joint ∧
      ∀ i : ℕ, let κ := (a.r.round.k i : ℝ)
      1 ≤ κ → let top := d.top i
      let e₀ := F.orderUpTo top
      ∀ χ : k →+* qbar,
      ∃ (p₁ : Pool) (w : ∀ t, arcSol → Ink (W₀ t).Var),
        p₁.e = e₀ ∧ p₁.tax ≤ 10 * (A.jets + 1) ∧
        (∀ τ : qbar →+* ℂ, p₁.w.s (Emb.ofCompleted none τ) ≤ A.joint) ∧
        (∀ X : ℝ, 1 ≤ X →
          min (PriceBounds.ordinary a.r.window.toBand κ) (1 + Real.log κ) ≤ X →
          p₁.Charged depth X A.pool) ∧
        (∀ t ξ, PairPriced M.site.patch cover p₀ (OverSpread.pair_zero (C := r.atSeed t) M.site.patch)
          (M.site.right.r ∘ M.site.right.coord) χ ξ M.site.R₀' (min z.δ (M.site.S.b.uniform_eq e.gen ℂ_[p]).choose)
          (W₀ t) (Ls.coverBase t) (w t)) ∧
        ∀ t, let he : Nat.card (GL (F.frames t).I (ZMod (2 ^ top))) ∣ e₀.val :=
          Ls.dvd_orderUpTo F.frames (fun _ => top) (fun _ => le_rfl) t
        10 * (A.jets + 1) ≤ p₁.tax ∧ ∀ x,
          (∀ v, (w t x).s v ≤ p₁.w.z v) ∧
          let M := ((X₀ t).levelAt χ x (Ls.line t).cusp_mem ((F.frames t).level top)
            ((F.frames t).reduces le_rfl (d.top_pos i))).withOrder e₀ he
          ∀ {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
            (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (w t x) ((X₀ t).route js sh) γ

variable [∀ t, Finite (Jᵣ t)] (menu : PriceMenu q)

local notation "movingTerms" => SourceTerms.of_frames z menu.frames 6
local notation "modelRadius" => M.seed_discs.choose

/-- Admitted prices in the rules of the registered design. The witness
is indexed by the actual inputs of the preparation, so the scalar and
moving invoices belong to the very same price certificate. -/
inductive OnMenu : ∀ {st : SourceTerms} {tf : ScalarFormats}
    {c' : PriceCert v st tf}, PriceInputs q c' → Prop where
  | reserve (c' : PriceCert v (movingTerms) menu.scalar)
      (clock : ClockBound (F := F) c' menu.list)
      (d : PriceInputs q c')
      (offered : M.Offered (M.onProduct c' menu.list menu.depth clock
        (modelRadius) M.seed_discs.choose_spec.1) d)
      (covered : M.PaidPool c' (M.onProduct c' menu.list menu.depth clock
        (modelRadius) M.seed_discs.choose_spec.1) menu.depth d) :
      OnMenu d

/-- A model with a fixed menu supplies the existential price in the
registered design. The logarithmic estimate is used only after the
number of seats is known. -/
theorem price_from_menu
    (order : ∀ N bottom : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∀ κ : ℝ, 1 ≤ κ →
      let top := bottom + ⌈(N : ℝ) * Real.log κ⌉₊
      Real.log ((F.orderUpTo top).val : ℝ) ≤ b * (1 + Real.log κ)) :
    ∃ (v : BudgetAt z) (st : SourceTerms) (tf : ScalarFormats) (c' : PriceCert v st tf)
      (d : PriceInputs q c'), M.OnMenu menu d := by
  obtain ⟨v, ⟨c'⟩⟩ := price_cert (movingTerms) menu.scalar z
  have clock : ClockBound (F := F) c' menu.list :=
    order c'.quote.reservation.count menu.list.bottom.val
  obtain ⟨d, hd, _, paid⟩ := M.offer_product c' menu.list menu.depth clock (modelRadius)
    M.seed_discs.choose_spec.1
  exact ⟨v, _, _, c', d, .reserve c' clock d hd paid⟩

variable {M menu}

/-- The extra stage condition for each prepared list. The test is
uniform in the depth exponents admitted at that stage. -/
theorem OnMenu.discs {st : SourceTerms} {tf : ScalarFormats} {c' : PriceCert v st tf}
    {d : PriceInputs q c'} (h : M.OnMenu menu d) :
    ∀ᶠ i in atTop, d.InDiscs (modelRadius) i := by
  cases h with
  | reserve c' clock d offered covered => exact offered.discs

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
