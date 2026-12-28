import SectionConjecture.LogBound.TorusSelection.SeedPool
import SectionConjecture.LogBound.PriceChange.JointScalarPool

/-!
# The scalar pool of a whole seed product

Trchoice 89–104 and 348–425. Sum the prices over the fixed set of
seed lines. Each term already includes all origin lifts, so every
repetition in the wire list uses the same allowance. The maximum
tax is bounded before choosing the tensor bands.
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

open Transport Adapter

set_option maxHeartbeats 500000 in
/-- Each seed has the common level. Both the price and the slope
bound are fixed before the scale, level and embedding are chosen.
No nonemptiness hypothesis on the family is required. -/
theorem SeedSite.product_pool
    (s : SeedSite r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val z)
    (N bottom jets depth : ℕ) (pitch : ℝ) :
    ∃ (R : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ κ : ℝ, 1 ≤ κ →
    let top := bottom + ⌈(N : ℝ) * Real.log κ⌉₊
    let e₀ := F.orderUpTo top
    ∀ (ht : 1 ≤ top) (χ : k →+* qbar),
    ∃ (p₁ : Pool) (w : ∀ t, arcSol → Ink (W₀ t).Var),
      p₁.e = e₀ ∧ p₁.tax ≤ 10 * (jets + 1) ∧
      (∀ τ : qbar →+* ℂ, p₁.w.s (Emb.ofCompleted none τ) ≤ D) ∧
      (∀ H : ℝ, 1 ≤ H → PriceBounds.ordinary a.r.window.toBand κ ≤ H →
        p₁.Charged depth H R) ∧
      ∀ t, let he : Nat.card (GL (F.frames t).I (ZMod (2 ^ top))) ∣ e₀.val :=
        Ls.dvd_orderUpTo F.frames (fun _ => top) (fun _ => le_rfl) t
      10 * (jets + 1) ≤ p₁.tax ∧ ∀ x,
        (∀ v, (w t x).s v ≤ p₁.w.z v) ∧
        let M := ((X₀ t).levelAt χ x (Ls.line t).cusp_mem ((F.frames t).level top)
          ((F.frames t).reduces le_rfl ht)).withOrder e₀ he
        ∀ {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
          (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit (w t x) ((X₀ t).route js sh) γ := by
  obtain ⟨R, D, hD, price⟩ := s.pool_rates N bottom (fun _ => jets) (fun _ => depth) pitch
  refine ⟨(∑ t, R t) + 1, (∑ t, D t) + 1, add_nonneg (Finset.sum_nonneg
    (fun t _ => hD t)) zero_le_one, ?_⟩
  intro κ hκ top e₀ ht χ
  choose w _points lit cost using price κ hκ (fun _ => top) (fun _ => ht) (fun _ => le_rfl) χ
  let P := fun t => (Ink.fibre (w t)).cuspPool e₀ jets
  obtain ⟨p₁, he, tax, paid, loc, fee⟩ := joint_scalar_pool e₀ P
  refine ⟨p₁, w, he, ?_, ?_, ?_, ?_⟩
  · rw [tax]
    exact Finset.sup_le fun _ _ => le_rfl
  · intro τ
    exact (loc _).trans (add_le_add (Finset.sum_le_sum fun t _ =>
      (cost t jets le_rfl depth le_rfl).2.1 τ) le_rfl)
  · exact fun H hH ho => fee depth H R hH fun t => (cost t jets le_rfl depth le_rfl).2.2 H hH ho
  intro t he₀
  refine ⟨?_, fun x => ⟨fun v => (Ink.le_fibre (w t) x v).trans (paid t v), lit t x⟩⟩
  rw [tax]
  exact Finset.le_sup (f := fun i => (P i).tax) (Finset.mem_univ t)

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
