import SectionConjecture.LogBound.TorusSelection.SeedPool
import SectionConjecture.LogBound.LocalSplitting.ClockInverse

/-!
# The inverse part of the moving clock majorant on a seed site

Trchoice 49–60. The mixed chart of the site fixes all the algebraic
origin lifts. Include every seed once over this fibre and use the
same embedding for the two lists of the observed packet.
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

variable {C₀ : ℕ} (s : SeedSite r C Ls F Menus C₀ z)
local notation "vars" => s.S.b.J ⊕ s.S.b.J
local notation "orig" => OverSpread.pair_zero (C := r) s.patch
local notation "argsR" => s.right.r ∘ s.right.coord
local notation "args" => Sum.elim (s.patch.left ∘ (fun y : e.Y => y.val) ∘ s.S.b.index) (argsR)

set_option maxHeartbeats 400000 in
/-- One algebraic inverse majorant at the chosen origin. It covers
every lift of every seed before the level or the marking is given. -/
theorem SeedSite.clock_inverse :
    let := coverAlgebra s.patch cover (argsR)
    have := r.P.etale Bᵣ.ring
    have := Pullback.cover_etale s.patch.plus.toRingHom cover (args) s.right.etale
    ∃ U : ℝ, 0 ≤ U ∧ ∀ χ : k →+* qbar,
      ∃ B : CompositeHeights.Airy qbar, Emb.Budget B.val U ∧
        ∀ t (x : arcSol) (l' : Lift k (arcCentre s.patch cover p₀ (orig) χ x)
          (some : (vars) → Option (vars))) v,
          (l'.feasible (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))).lowest v ≤ B v := by
  intro alg het he
  let root (x : arcSol) := ((Pullback.fibre s.patch.plus.toRingHom s.patch.atOrigin (orig)).symm x).toRingHom
  choose U hU bound using fun t => Lift.origin_budget (k := k) (W₀ t)
    (bottomMap s.patch cover (Ls.coverBase t)) (some : (vars) → Option (vars)) root
  refine ⟨∑ t, U t, Finset.sum_nonneg (fun t _ => hU t), fun χ => ?_⟩
  choose A hA le using fun t => bound t χ
  let B := CompositeHeights.Airy.joint Finset.univ A
  refine ⟨B, ⟨B.light, B.nonneg, ?_⟩, fun t x l' v =>
    (le t x l' v).trans (CompositeHeights.Airy.le_joint Finset.univ A v (Finset.mem_univ t))⟩
  change Emb.mean qbar (fun v => ∑ t, (A t).val v) ≤ _
  rw [Emb.mean_sum Finset.univ (fun t => (A t).val)]
  exact Finset.sum_le_sum fun t _ => (hA t).cost

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
