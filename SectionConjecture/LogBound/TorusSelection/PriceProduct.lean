import SectionConjecture.LogBound.TorusSelection.OfferedPrices
import SectionConjecture.LogBound.TorusSelection.ProductPool
import SectionConjecture.LogBound.TorusSelection.SiteClock

/-!
# Pricing the issued seed orders on the model

Trchoice 49–104 and 348–425. Select the common order bound and the
allowance for its inverse before taking the time cutoffs. At each
stage the order is calculated from the seat count of this very bill.
One embedding supplies the whole family of scalar programs.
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

local notation "N" => cert.quote.reservation.count

/-- The logarithmic bound at unit height is the one needed for the
time axis. Both the floor and the number of seats are already fixed. -/
def ClockBound : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ κ : ℝ, 1 ≤ κ →
    let top := A.bottom.val + ⌈((N) : ℝ) * Real.log κ⌉₊
    Real.log ((F.orderUpTo top).val : ℝ) ≤ b * (1 + Real.log κ)

variable (clock : ClockBound (F := F) cert A)

local notation "supply" => M.site.product_both (N) A.bottom.val A.jets depth v.regime.C clock

/-- All three bounds are fixed before the first degree and observation.
The disc constant is that of the installed model. -/
def onProduct (H : ℝ) (hH : 1 ≤ H) : PriceList q P t :=
  { A with
    disc := H
    hH := hH
    pool := (supply).choose
    joint := (supply).choose_spec.choose
    inverse := M.site.clock_inverse.choose }

variable (H : ℝ) (hH : 1 ≤ H)
local notation "terms" => M.onProduct cert A depth clock H hH

omit [NumberField f.π.F] in
/-- The chosen pool is charged at both heights. In particular every
clock position can use the same ink as the ordinary page. -/
theorem offer_product :
    ∃ d : PriceInputs q cert, M.Offered (terms) d ∧
      (∀ᶠ i in atTop, d.InDiscs H i) ∧ 0 ≤ (terms).joint ∧
      ∀ i : ℕ, let κ := (a.r.round.k i : ℝ)
      1 ≤ κ → let top := d.top i
      let e₀ := F.orderUpTo top
      ∀ χ : k →+* qbar,
      ∃ (p₁ : Pool) (w : ∀ t, arcSol → Ink (W₀ t).Var),
        p₁.e = e₀ ∧ p₁.tax ≤ 10 * (A.jets + 1) ∧
        (∀ τ : qbar →+* ℂ, p₁.w.s (Emb.ofCompleted none τ) ≤ (terms).joint) ∧
        (∀ X : ℝ, 1 ≤ X →
          min (PriceBounds.ordinary a.r.window.toBand κ) (1 + Real.log κ) ≤ X →
          p₁.Charged depth X (terms).pool) ∧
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
            (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (w t x) ((X₀ t).route js sh) γ := by
  obtain ⟨d, hd⟩ := M.offer (terms) cert
  refine ⟨d, hd, hd.discs, (supply).choose_spec.choose_spec.1, ?_⟩
  cases hd with
  | reserve c' T₀ paid extra =>
    intro i κ hκ top e₀ χ
    exact (supply).choose_spec.choose_spec.2 κ hκ
      ((M.listed (terms) cert T₀).top_pos i) χ

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
