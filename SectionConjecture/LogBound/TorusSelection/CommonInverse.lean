import SectionConjecture.LogBound.TorusSelection.SeedPool
import SectionConjecture.LogBound.LocalSplitting.InverseHeight
import SectionConjecture.LogBound.OrdinarySamples.DividedHeight

/-!
# Common inverse prices at the actual divided packet

Trchoice 34–60. Fix the height coefficients with the seed lines and
the open list. A later label can use any common lift over its divided
point, including after a change of embedding.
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

open CostedLists

variable [NumberField f.π.F] [Algebra f.π.F ℂ] (q : WorkingAt z)

local notation "ringC" => Pullback.Cover s.patch.plus.toRingHom cover
local notation "inc" => algebraMap s.patch.A ringC

set_option maxHeartbeats 400000 in
/-- Each seed is paid once per lift. The same coefficient works for
all labels, levels, observations and base changes at this site. -/
theorem SeedSite.common_inverse :
    let := coverAlgebra s.patch cover (argsR)
    have := r.P.etale Bᵣ.ring
    have := Pullback.cover_etale s.patch.plus.toRingHom cover (args) s.right.etale
    ∃ U : ϑ → ℝ, (∀ t, 0 ≤ U t) ∧
      ∀ (j i : ℕ) (P : Packet a.r q.E q.D z.B
        (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
        {b : P.Label} (d : MarkedCentres.Centre P b q.Hl)
        (χ : k →+* qbar) (y : ringC →+* qbar),
        y.comp ((inc).comp s.patch.left.toRingHom) =
          χ.comp (d.g.q (a.r.level i)).toRingHom →
        y.comp ((inc).comp s.patch.right.toRingHom) = χ.comp l.T.origin.toRingHom →
        ∀ (t : ϑ) (g : qbar →+* qbar)
          (x : Lift k (g.comp y) (some : (vars) → Option (vars))),
          Emb.Budget (x.feasible (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))).lowest.val
            (U t * (1 + Real.log (a.r.round.k i)) * commonHeight (q.w j).w P) := by
  intro alg het he
  have divided := OrdinarySamples.divided_height (u := fun y : e.Y => y.val)
    (z := fun y : e.Y => y.val) (T := e.T) (α := e.A.rate) (e := e.A.exponent)
    a.r (Nat.le_add_left e.A.exponent e.A.rate.exponent) q.Hl
  let L := divided.choose
  have hL : 1 ≤ L := divided.choose_spec.1
  have costs := fun t : ϑ =>
    s.patch.inverse_height cover (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))
      (some : (vars) → Option (vars))
  let C := fun t => (costs t).choose
  have hC : ∀ t, 1 ≤ C t := fun t => (costs t).choose_spec.1
  refine ⟨fun t => C t * L, fun t => (zero_le_one.trans
    (one_le_mul_of_one_le_of_one_le (hC t) hL)), ?_⟩
  intro j i P b d χ y left right t g x
  have hl := congrArg (fun h => g.comp h) left
  have hr := congrArg (fun h => g.comp h) right
  apply ((costs t).choose_spec.2 (g.comp χ) (d.g.q (a.r.level i)) (g.comp y) hl hr x).mono
  have bound := divided.choose_spec.2 (q.w j).w P d s.S.b.index
  have h0 : 0 ≤ C t := zero_le_one.trans (hC t)
  apply le_trans (mul_le_mul_of_nonneg_left bound h0)
  rw [← mul_assoc, mul_right_comm (C t * L)]
  have h₁ : 0 ≤ 1 + affineHeight (d.g.q (a.r.level i) ∘ (fun y : e.Y => y.val) ∘ s.S.b.index) :=
    add_nonneg zero_le_one (affineHeight_nonneg _)
  have h₂ := mul_nonneg h0 (h₁.trans bound)
  rw [← mul_assoc] at h₂
  exact le_mul_of_one_le_right h₂ (le_add_of_nonneg_right (Real.log_nonneg P.size.le))

set_option maxHeartbeats 400000 in
/-- Reindex the actual inverse slopes by seed and original lift. The
label supplies the left and right equations before the rows are read.
Changing the levels or the route does not require a new index. -/
theorem SeedSite.common_table
    {Ω : Type} (pair : arcSol ≃ Ω)
    {j i : ℕ} (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    {b : P.Label} (d : MarkedCentres.Centre P b q.Hl)
    (χ : k →+* qbar) (pt : Ω → ringC →+* qbar)
    (left : ∀ o, (pt o).comp ((inc).comp s.patch.left.toRingHom) =
      χ.comp (d.g.q (a.r.level i)).toRingHom)
    (right : ∀ o, (pt o).comp ((inc).comp s.patch.right.toRingHom) =
      χ.comp l.T.origin.toRingHom) :
    let := coverAlgebra s.patch cover (argsR)
    have := r.P.etale Bᵣ.ring
    have := Pullback.cover_etale s.patch.plus.toRingHom cover (args) s.right.etale
    ∀ (g : qbar →+* qbar)
      (L : ∀ o, Lift k (g.comp (pt o)) (some : (vars) → Option (vars))),
      ∃ inv : ϑ × arcSol → CompositeHeights.Airy qbar,
        (∀ x, Emb.Budget (inv x).val
          ((s.common_inverse q).choose x.1 * (1 + Real.log (a.r.round.k i)) *
            commonHeight (q.w j).w P)) ∧
        ∀ t o, inv (t, pair.symm o) =
          ((L o).feasible (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))).lowest := by
  intro alg het he g L
  refine ⟨fun x => ((L (pair x.2)).feasible (W₀ x.1)
    (bottomMap s.patch cover (Ls.coverBase x.1))).lowest, ?_, ?_⟩
  · intro x
    exact (s.common_inverse q).choose_spec.2 j i P d χ (pt (pair x.2))
      (left _) (right _) x.1 g (L _)
  · intro t o
    exact congrArg (fun y => ((L y).feasible (W₀ t)
      (bottomMap s.patch cover (Ls.coverBase t))).lowest) (pair.apply_symm_apply o)

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
