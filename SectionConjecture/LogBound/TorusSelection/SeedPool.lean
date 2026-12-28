import SectionConjecture.LogBound.TorusSelection.LocalSite
import SectionConjecture.LogBound.TorusExpansion.SeedAssembly
import SectionConjecture.LogBound.MarkedCharts.OrderHeight
import SectionConjecture.LogBound.TraceCharts.SeedGraph
import SectionConjecture.LogBound.PriceChange.OrderedPool

/-!
# Scalar pool bounds on the issued product of seed lines

Trchoice 89–104 and 348–425. The fixed seat count and loss of precision
give a common order before the observation. Each seed pays for the full
origin fibre at this order, with its own bottom price. The same ink works
at every receiver place and every marking.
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
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation

variable {z : LocalAt u}
  {C : ArcChart l (fun g : e.Y => g.val)} {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]

open MovingGates SeedEstimates VolumeComparison Puiseux

attribute [local instance] JointPlan.Centres.fibreFintype

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "arcSol" => Sol r.P.zeroPoint cover
local notation "p₀" => Fractions.lift r.P.d l.T.origin (isUnit_iff_ne_zero.mpr r.P.regular)
local notation "X₀" t => seedSpread Ls F t
local notation "W₀" t => SeedLine.seedCoords (Ls.line t) (F.frames t) 1

set_option maxHeartbeats 400000 in
/-- For a given height bound on the order, fix the cost and local slope before
the stage. The marks of all its routes use the very same ink on each
lift. The order includes the systems of all the other seeds, including
those unused in the selected prescription. -/
theorem SeedSite.pool_rates_at
    (s : SeedSite r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val z)
    (N bottom : ℕ) (jets depth : ϑ → ℕ) (pitch : ℝ) (h : ℝ → ℝ) (A : ℝ)
    (logHeight : ∀ κ : ℝ, 1 ≤ κ →
      let top := bottom + ⌈(N : ℝ) * Real.log κ⌉₊
      ∀ H : ℝ, h κ ≤ H → Real.log ((F.orderUpTo top).val : ℝ) ≤ A * H) :
    ∃ (R : ϑ → ℕ) (D : ϑ → ℝ), (∀ t, 0 ≤ D t) ∧
    ∀ κ : ℝ, 1 ≤ κ →
    let top := bottom + ⌈(N : ℝ) * Real.log κ⌉₊
    let e₀ := F.orderUpTo top
    ∀ (levels : ϑ → ℕ) (hb : ∀ t, 1 ≤ levels t) (ht : ∀ t, levels t ≤ top)
        (χ : k →+* qbar) (t : ϑ),
    let he : Nat.card (GL (F.frames t).I (ZMod (2 ^ levels t))) ∣ e₀.val :=
      Ls.dvd_orderUpTo F.frames levels ht t
    ∃ w : arcSol → Ink (W₀ t).Var,
      (∀ ξ, PairPriced s.patch cover p₀ (OverSpread.pair_zero (C := r.atSeed t) s.patch)
        (s.right.r ∘ s.right.coord) χ ξ s.R₀' (min z.δ (s.S.b.uniform_eq e.gen ℂ_[p]).choose)
        (W₀ t) (Ls.coverBase t) w) ∧
      (∀ x, let M := ((X₀ t).levelAt χ x (Ls.line t).cusp_mem ((F.frames t).level (levels t))
          ((F.frames t).reduces le_rfl (hb t))).withOrder e₀ he
        ∀ {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
          (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (w x) ((X₀ t).route js sh) γ) ∧
      ∀ j ≤ jets t, ∀ d ≤ depth t,
        let pool := (Ink.fibre w).cuspPool e₀ j
        branchBound pitch pool.tax d ≤ branchBound pitch (10 * (jets t + 1)) (depth t) ∧
        (∀ τ : qbar →+* ℂ, pool.w.s (Emb.ofCompleted none τ) ≤ D t) ∧
        ∀ H : ℝ, 1 ≤ H → h κ ≤ H →
          pool.Charged d H (R t) := by
  choose R D hD price using fun t =>
    letI : Fintype (Sol (r.atSeed t).P.zeroPoint ((r.atSeed t).P.Cover Bᵣ.ring)) :=
      (inferInstance : Fintype arcSol)
    (X₀ t).ordered_pool (s.j t) (Ls.line t).cusp_mem (s.pF t) (s.hpK t)
      A (s.pD t) pitch (jets t) (depth t)
  refine ⟨R, D, hD, ?_⟩
  intro κ hκ top e₀ levels hb ht χ t he
  let T := (F.frames t).level (levels t)
  have hT := (F.frames t).reduces le_rfl (hb t)
  obtain ⟨w, hw, both⟩ := s.prices t χ T hT e₀ he (F.orderUpTo_dvd_two_pow top)
  refine ⟨w, hw, fun x => (both x).2.1, ?_⟩
  intro j hj d hd
  obtain ⟨tax, localBound, cost⟩ :=
    price t χ T hT e₀ he w (fun x => (both x).1) (fun x => (both x).2.2.1) j hj d hd
  exact ⟨tax, localBound, fun H hH ho => cost H hH (logHeight κ hκ H ho)⟩

set_option maxHeartbeats 400000 in
/-- The cost, branch bound and local slope for a seed are fixed before
the stage. The marks of all its routes use the very same ink on each
lift. The order includes the systems of all the other seeds, including
those unused in the selected prescription. -/
theorem SeedSite.pool_rates
    (s : SeedSite r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val z)
    (N bottom : ℕ) (jets depth : ϑ → ℕ) (pitch : ℝ) :
    ∃ (R : ϑ → ℕ) (D : ϑ → ℝ), (∀ t, 0 ≤ D t) ∧
    ∀ κ : ℝ, 1 ≤ κ →
    let top := bottom + ⌈(N : ℝ) * Real.log κ⌉₊
    let e₀ := F.orderUpTo top
    ∀ (levels : ϑ → ℕ) (hb : ∀ t, 1 ≤ levels t) (ht : ∀ t, levels t ≤ top)
        (χ : k →+* qbar) (t : ϑ),
    let he : Nat.card (GL (F.frames t).I (ZMod (2 ^ levels t))) ∣ e₀.val :=
      Ls.dvd_orderUpTo F.frames levels ht t
    ∃ w : arcSol → Ink (W₀ t).Var,
      (∀ ξ, PairPriced s.patch cover p₀ (OverSpread.pair_zero (C := r.atSeed t) s.patch)
        (s.right.r ∘ s.right.coord) χ ξ s.R₀' (min z.δ (s.S.b.uniform_eq e.gen ℂ_[p]).choose)
        (W₀ t) (Ls.coverBase t) w) ∧
      (∀ x, let M := ((X₀ t).levelAt χ x (Ls.line t).cusp_mem ((F.frames t).level (levels t))
          ((F.frames t).reduces le_rfl (hb t))).withOrder e₀ he
        ∀ {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
          (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (w x) ((X₀ t).route js sh) γ) ∧
      ∀ j ≤ jets t, ∀ d ≤ depth t,
        let pool := (Ink.fibre w).cuspPool e₀ j
        branchBound pitch pool.tax d ≤ branchBound pitch (10 * (jets t + 1)) (depth t) ∧
        (∀ τ : qbar →+* ℂ, pool.w.s (Emb.ofCompleted none τ) ≤ D t) ∧
        ∀ H : ℝ, 1 ≤ H → PriceBounds.ordinary a.r.window.toBand κ ≤ H →
          pool.Charged d H (R t) := by
  obtain ⟨A, _, logHeight⟩ := F.order_height a.r.window.toBand N bottom
  exact s.pool_rates_at N bottom jets depth pitch (PriceBounds.ordinary a.r.window.toBand)
    A fun κ hκ => (logHeight κ hκ).2

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
