import SectionConjecture.LogBound.MarkedCatalogue.CommonFits
import SectionConjecture.LogBound.TorusSelection.SeedPool
import SectionConjecture.LogBound.OrdinarySamples.DividedHeight
import SectionConjecture.LogBound.LocalSplitting.DividedRoute
import SectionConjecture.LogBound.MarkedCharts.ClockOrder
import SectionConjecture.LogBound.TraceCharts.DiagramPrice

/-!
# One price for all routes at a moved common point

Trchoice 34–60 and trmark 119–141. The common point lies above
the divided label. A single traversal containing every vertex
pays for all routes before selecting the markings of a sheet.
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
local notation "X₀" t => seedSpread Ls F t
local notation "W₀" t => SeedLine.seedCoords (Ls.line t) (F.frames t) 1

variable {C₀ : ℕ} (s : SeedSite r C Ls F Menus C₀ z)

open CostedLists

variable [NumberField f.π.F] [Algebra f.π.F ℂ] (q : WorkingAt z)

local notation "ringC" => Pullback.Cover s.patch.plus.toRingHom cover
local notation "inc" => algebraMap s.patch.A ringC

variable [Fintype ϑ]
set_option quotPrecheck false in
local notation "bottom₀" t => (Ls.line t).M.D.bottom (Ls.line t).M.line (Ls.line t).M.cusp
  ((F.frames t).level 1)

private theorem ink_cost {K C L B X H T A E : ℝ}
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hA : A ≤ L * H) (hE : E ≤ B * X)
    (hT : T ≤ C * A + 2 * E) :
    K * T ≤ K * (C * L + 2 * B) * X * H := by
  have h₁ := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hC)
  have h₂ := le_mul_of_one_le_right (show 0 ≤ C * L * H by positivity) hX
  have h₃ := le_mul_of_one_le_right (show 0 ≤ B * X by positivity) hH
  rw [mul_assoc K _ X, mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
  linarith only [h₁, h₂, h₃, hE, hT]

set_option quotPrecheck false in
local notation "route₀" t => (X₀ t).route (s.j t) (fun _ => Equiv.refl Unit)

set_option maxHeartbeats 400000 in
/-- The coefficient is chosen before every packet. The ink itself can
depend on the common point and level, and works for all the routes. -/
theorem SeedSite.common_ink (N bottom : ℕ) :
    ∃ V : ϑ → ℝ, (∀ t, 0 ≤ V t) ∧
      ∀ (j i : ℕ) (P : Packet a.r q.E q.D z.B
        (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
        {b : P.Label} (d : MarkedCentres.Centre P b q.Hl)
        (χ : k →+* qbar) (y : ringC →+* qbar),
        y.comp ((inc).comp s.patch.left.toRingHom) =
          χ.comp (d.g.q (a.r.level i)).toRingHom →
        y.comp ((inc).comp s.patch.right.toRingHom) = χ.comp l.T.origin.toRingHom →
        ∀ (t : ϑ) (g : qbar →+* qbar) (M : MarkedChart (bottom₀ t)),
        M.q = (g.comp y).comp (bottomMap s.patch cover (Ls.coverBase t)) →
        Nat.card M.G ∣ M.e.val →
        M.e.val ≤ (F.orderUpTo (bottom + ⌈(N : ℝ) * Real.log (a.r.round.k i)⌉₊)).val →
        ∃ w : Ink (W₀ t).Var,
          Emb.Budget w.s.val (V t * (1 + Real.log (a.r.round.k i)) * commonHeight (q.w j).w P) ∧
          ∀ {n : ℕ} {Y : Type} (js : Fin (n + 1) → Jᵣ t) (sh : Fin (n + 1) → Equiv.Perm Y)
            (γ : ((X₀ t).route js sh).Markings M (W₀ t)), Lit w ((X₀ t).route js sh) γ := by
  have := r.P.etale Bᵣ.ring
  let B := (F.clock_order N bottom).choose
  have hB : 0 ≤ B := (F.clock_order N bottom).choose_spec.1
  have budget := (F.clock_order N bottom).choose_spec.2
  have divided := OrdinarySamples.divided_height (u := fun y : e.Y => y.val)
    (z := fun y : e.Y => y.val) (T := e.T) (α := e.A.rate) (e := e.A.exponent)
    a.r (Nat.le_add_left e.A.exponent e.A.rate.exponent) q.Hl
  let L := divided.choose
  have hL : 1 ≤ L := divided.choose_spec.1
  have lit := fun t : ϑ => lit_route_budget (W₀ t) (route₀ t)
  let K := fun t => (lit t).choose
  have hK : ∀ t, 1 ≤ K t := fun t => (lit t).choose_spec.choose_spec.1
  have ht := fun t : ϑ => s.patch.route_height cover (bottomMap s.patch cover (Ls.coverBase t))
    (route₀ t) (lit t).choose_spec.choose
  let C' := fun t => (ht t).choose
  have hC : ∀ t, 1 ≤ C' t := fun t => (ht t).choose_spec.1
  refine ⟨fun t => K t * (C' t * L + 2 * B), ?_, ?_⟩
  · intro t
    exact mul_nonneg (zero_le_one.trans (hK t))
      (add_nonneg (mul_nonneg (zero_le_one.trans (hC t)) (zero_le_one.trans hL))
        (mul_nonneg zero_le_two hB))
  intro j i P b d χ y left right t g M hm he upper
  let f₀ := (g.comp y).comp (fromCover s.patch.plus.toRingHom cover)
  have fit {n : ℕ} {Y : Type} (js : Fin (n + 1) → Jᵣ t) (sh : Fin (n + 1) → Equiv.Perm Y) :=
    (X₀ t).route_fit (M := M) (qbar.subtype.comp f₀) qbar.subtype
      (congrArg (fun u => qbar.subtype.comp u) hm) js sh
  have fit₀ : (route₀ t).Fit M := fit _ _
  have charge := (lit t).choose_spec.choose_spec.2 M fit₀
  refine ⟨charge.choose, charge.choose_spec.1.mono ?_, fun js sh =>
    (X₀ t).lit_of_surjective (s.j t) (s.hj t) fit₀ charge.choose_spec.2.2 js sh (fit js sh)⟩
  have cost := (ht t).choose_spec.2 (g.comp χ) (d.g.q (a.r.level i)) (g.comp y)
    (congrArg (fun u => g.comp u) left) (congrArg (fun u => g.comp u) right) M hm he
  have hlog := (Real.log_le_log (show (0 : ℝ) < M.e.val by exact_mod_cast M.e.pos)
    (Nat.cast_le.mpr upper)).trans (budget _ P.size.le)
  exact ink_cost (hK t) (hC t) hL hB (le_add_of_nonneg_right (Real.log_nonneg P.size.le))
    (MarkedCatalogue.one_le_commonHeight (q.w j).w P) (divided.choose_spec.2 (q.w j).w P d s.S.b.index) hlog cost

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
