import SectionConjecture.LogBound.TorusSelection.SeedSource
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.PairedBells

/-!
# The joint geometric source of the seed data

Doubt 13 (#3672), source of the seed data of the prefix. Trmark 153–209, [M] 4880–4888,
6262–6275 and 7140–7181; #3672 comments 8133359563 and 8135672668.

Start with a fixed admissible live plan and its actual requests (`Ordinary.requests`). Its
occurrences are `Σ c, (q c).Slot`, and the occurrence `(c, j)` asks for the paired detector
`r = (q c).ask j`. The generating line of `r` lives on the boundary pair `r.Y.B` with the
period variation `r.Y.V` (not a new system, and not `r.X.X.V`). Its system is
`GeneratingLine.Diagonal.system r.Y.V f g` for two passes into `r.Y.B.U`, indexed by
`r.n.α × r.n.α`. The finite algebraic tests, the localization, the centre `B` with its separated
coordinate and full fibre, and the seed data `S : SeedSpread B σ` are chosen together, after
the requests and before any reading. Each seed carries one system; repeated occurrences of a
seed carry the same one. The seed data include the original cages, their frames and the base
maps `ψ` with `const` (`SeedSpread.systems`, as in `SeedSystems`), which are chosen here.

`ordinary_seed_source` states this in one existence, so that no later choice changes the
line, the lifts, the frames, the paths or the occurrences: the centre; the seeds; the
conditional input `A : SeedSpread.Actual` (the auxiliary paths with (R4)); the identification
`occ` of the occurrences; at each occurrence the two passes `f`, `g` of its request on the seed
it reads with the literal equality of systems (`SeedSpread.Carrying`, data); and the marking
`SeedSpread.Marked` on these same `A` and passes.

## Not yet included in `SeedSpread.Marked` (pending, #3672)

* The agreement of the joint chart and the two ordered lifts with the marking of the request
  (`r.mark`, through `r.chain.back`, `r.f` and `r.w.give`) and with its active and idle arms
  `r.active`, `r.idle` in the fixed coordinates. `r.mark` lives on the face `r.Y.B.D`, the
  passes go into the open part `r.Y.B.U`. `Diagonal.same` only identifies the underlying
  points on the landing, not the markings, their Betti change, or the paths.
* The compatible chart, embedding and landing on the good open that identify the desk of the
  plan with the centre: an arbitrary live plan and unrelated `U`, `σ` do not determine them.

## Not included

* The comparison of the seed's frames with the moving line on the punctured total space
  (through `Q.B`).
* The systems, maps, residue lattices and output quotients at `σ = 0` (trmark 194–196).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedSpread

variable (S : SeedSpread B σ)

/-- The integral system of a seed, with its index type and instances. -/
def systemOf (t : S.Seed) :
    Σ I : Type, Σ' (_ : Fintype I) (_ : DecidableEq I), ArithmeticSystem 2 (S.C₀ t).W I :=
  ⟨(S.frames t).I, inferInstance, inferInstance, (S.frames t).system⟩

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The seed carries the paired system of a request**, kept as data: two passes `f`, `g`
from the total space of its original cage into the boundary chart of the request, and the
system of the seed is `GeneratingLine.Diagonal.system r.Y.V f g`, indexed by `r.n.α × r.n.α`
by definition (`sys`). -/
structure Carrying (t : S.Seed) (r : Ordinary.PairRequest Bt Ed) where
  /-- The first pass (the system). -/
  f : Pass (S.C₀ t).W r.Y.B.U
  /-- The second pass (the dual system). -/
  g : Pass (S.C₀ t).W r.Y.B.U
  sys : S.systemOf t = ⟨r.n.α × r.n.α, inferInstance, inferInstance,
    SeedEstimates.GeneratingLine.Diagonal.system r.Y.V f g⟩

section Marked

variable [TopologicalSpace B.Fibre]

/-- **The marking of the occurrences** (the part fixed so far; see the module docstring).
Every auxiliary section of the seed read by an occurrence has a direction and a marking of
its marked cover in the original cage, diagonal for the two passes of the occurrence, and
the named sections of `A` there are `GeneratingLine.Diagonal.bell` in that direction. -/
def Marked (A : S.Actual) (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) : Prop :=
  ∃ dir : ∀ t, S.J t → Bool, ∀ x (j : S.J (S.kind x)),
    ∃ (a : LegendreBlock.Marking (A.P (S.kind x) j) (S.C₀ (S.kind x)).W)
      (D : SeedEstimates.GeneratingLine.Diagonal a (req x).Y.V (carr x).f (carr x).g),
      A.gen (S.kind x) j ≍ D.bell (dir (S.kind x) j)

end Marked

end SeedSpread

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The joint geometric source of the seed data** (needs further decomposition).
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, there are a finite extension `L` of `K`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with the marking `SeedSpread.Marked` on the same data. The agreement with `r.mark`,
`r.active`, `r.idle` and the desk chart are still to be added (see the module docstring). -/
theorem ordinary_seed_source (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot)
          (carr : ∀ x, S.Carrying (S.kind x) ((q (occ x).1).ask (occ x).2)),
          S.Marked A (fun x => (q (occ x).1).ask (occ x).2) carr := by
  sorry

end
end SectionConjecture.LogBound.TorusSelection.Coverage
