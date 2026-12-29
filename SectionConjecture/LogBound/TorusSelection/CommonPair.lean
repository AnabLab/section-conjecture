import SectionConjecture.LogBound.TorusSelection.CommonInverse
import SectionConjecture.LogBound.TorusSelection.CommonInk
import SectionConjecture.LogBound.LocalSplitting.FrozenInverse

/-!
# The two prices on the same common fibre

Trchoice 34–60. Use the reference equivalence to address the fixed menu
of lifts. At each lift choose the ink before reading the translated wires.
The inverse on the common axes costs at most the reserved inverse with
every axis active. Neither bound depends on the physical permutation.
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
local notation "X₀" t => seedSpread Ls F t
local notation "W₀" t => SeedLine.seedCoords (Ls.line t) (F.frames t) 1

variable {C₀ : ℕ} (s : SeedSite r C Ls F Menus C₀ z)
local notation "vars" => s.S.b.J ⊕ s.S.b.J
local notation "argsR" => s.right.r ∘ s.right.coord
local notation "args" => Sum.elim (s.patch.left ∘ (fun y : e.Y => y.val) ∘ s.S.b.index) (argsR)

open CostedLists

variable [NumberField f.π.F] [Algebra f.π.F ℂ] (q : WorkingAt z)

local notation "ringC" => Pullback.Cover s.patch.plus.toRingHom cover
local notation "inc" => algebraMap s.patch.A ringC

variable [Fintype ϑ]

set_option linter.unusedVariables false in
/-- The part of the statement of `SeedSite.common_pair` after `χ`: for points `pt` that meet `χ`
on the left and on the right of the patch, there is one ink and one inverse for each seed and
common point. It is a definition so that the type of the theorem stays short: writing the
`.olean` scans the type of every public theorem, and this part took minutes there. -/
def SeedSite.CommonPair (N bottom : ℕ)
    {Ω : Type} (pair : arcSol ≃ Ω)
    {j i : ℕ} (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    {b : P.Label} (d : MarkedCentres.Centre P b q.Hl)
    (χ : k →+* qbar) : Prop :=
  ∀ (pt : Ω → ringC →+* qbar)
    (left : ∀ o, (pt o).comp ((inc).comp s.patch.left.toRingHom) =
      χ.comp (d.g.q (a.r.level i)).toRingHom)
    (right : ∀ o, (pt o).comp ((inc).comp s.patch.right.toRingHom) =
      χ.comp l.T.origin.toRingHom),
    let := coverAlgebra s.patch cover (argsR)
    have := r.P.etale Bᵣ.ring
    have := Pullback.cover_etale s.patch.plus.toRingHom cover (args) s.right.etale
    ∀ (g : qbar →+* qbar)
      (L : ∀ o, Lift k (g.comp (pt o)) (freeze : (vars) → Option s.S.b.J))
      (levels : ϑ → ℕ) (hl : ∀ t, 1 ≤ levels t) (e₀ : ℕ+)
      (he : ∀ t, Nat.card (GL (F.frames t).I (ZMod (2 ^ levels t))) ∣ e₀.val),
      e₀.val ≤ (F.orderUpTo (bottom + ⌈(N : ℝ) * Real.log (a.r.round.k i)⌉₊)).val →
      ∃ (inv : ϑ × arcSol → CompositeHeights.Airy qbar)
        (w : ∀ (t : ϑ), Ω → Ink (W₀ t).Var),
        (∀ x, Emb.Budget (inv x).val
          ((s.common_inverse q).choose x.1 * (1 + Real.log (a.r.round.k i)) *
            commonHeight (q.w j).w P)) ∧
        (∀ x : ϑ × arcSol, Emb.Budget (w x.1 (pair x.2)).s.val
          ((s.common_ink q N bottom).choose x.1 * (1 + Real.log (a.r.round.k i)) *
            commonHeight (q.w j).w P)) ∧
        ∀ t o, inv (t, pair.symm o) =
          ((L o).feasible (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))).lowest ∧
          ∀ {n : ℕ} {Y : Type} (js : Fin (n + 1) → Jᵣ t) (sh : Fin (n + 1) → Equiv.Perm Y)
            (γ : ((X₀ t).route js sh).Markings
              ((Ls.line t).seedMarked (F := F.frames t) (e := e₀) (he t) le_rfl (hl t)
                ((g.comp (pt o)).comp
                  ((Pullback.fromCover s.patch.plus.toRingHom cover).comp (Ls.coverBase t))))
              (W₀ t)),
            Lit (w t o) ((X₀ t).route js sh) γ

set_option maxHeartbeats 400000 in
/-- There is one ink and one inverse for each seed and common point.
All tickets over a given point use the same two entries, even when
the diagram visits a vertex more than once. -/
theorem SeedSite.common_pair (N bottom : ℕ)
    {Ω : Type} (pair : arcSol ≃ Ω)
    {j i : ℕ} (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    {b : P.Label} (d : MarkedCentres.Centre P b q.Hl)
    (χ : k →+* qbar) :
    s.CommonPair q N bottom pair P d χ := by
  intro pt left right alg het he' g L levels hl e₀ he horder
  let full (o : Ω) := Classical.choice
    (exists_lift (k := k) (g.comp (pt o)) (some : (vars) → Option (vars)))
  let inv := fun x : ϑ × arcSol =>
    ((L (pair x.2)).feasible (W₀ x.1) (bottomMap s.patch cover (Ls.coverBase x.1))).lowest
  have hbudget (x : ϑ × arcSol) : Emb.Budget (inv x).val
      ((s.common_inverse q).choose x.1 * (1 + Real.log (a.r.round.k i)) *
        commonHeight (q.w j).w P) := by
    have hcap := (s.common_inverse q).choose_spec.2 j i P d χ (pt (pair x.2))
      (left _) (right _) x.1 g (full (pair x.2))
    exact hcap.of_le (inv x).nonneg (Lift.lowest_freeze_le (full (pair x.2)) (L (pair x.2))
      (W₀ x.1) (bottomMap s.patch cover (Ls.coverBase x.1)))
  have hinv (t : ϑ) (o : Ω) : inv (t, pair.symm o) =
      ((L o).feasible (W₀ t) (bottomMap s.patch cover (Ls.coverBase t))).lowest :=
    congrArg (fun y => ((L y).feasible (W₀ t)
      (bottomMap s.patch cover (Ls.coverBase t))).lowest) (pair.apply_symm_apply o)
  have pick (t : ϑ) (o : Ω) :=
    (s.common_ink q N bottom).choose_spec.2 j i P d χ (pt o) (left o) (right o) t g
      ((Ls.line t).seedMarked (F := F.frames t) (e := e₀) (he t) le_rfl (hl t)
        ((g.comp (pt o)).comp
          ((Pullback.fromCover s.patch.plus.toRingHom cover).comp (Ls.coverBase t))))
      rfl (he t) horder
  exact ⟨inv, fun t o => (pick t o).choose, hbudget,
    fun x => (pick x.1 (pair x.2)).choose_spec.1,
    fun t o => ⟨hinv t o, (pick t o).choose_spec.2⟩⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
