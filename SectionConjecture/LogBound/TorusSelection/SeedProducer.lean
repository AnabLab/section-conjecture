import SectionConjecture.LogBound.TorusSelection.SeedSource
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.PairedBells
import SectionConjecture.LogBound.GeneratingLine.Projections
import SectionConjecture.LogBound.GeneratingLine.GeneratingModel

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
`occ` of the occurrences; at each occurrence the projections of its ordered line on the seed
it reads, with left and right passes, the literal equality of systems and the normalizations
used by `OrderedArms` (`SeedBase.Carrying`, data); a central desk evaluation `δ` over the
given one `δ₀`; markings `mk` with diagonals `diag` and desk marks `m` (data); and, on these
same data:
* `SeedSpread.Marked`: both directions of the one auxiliary section `S.spec (S.Q t).aux`, the
  markings over the actual base evaluation with the line coordinate and one chosen start, and
  the named sections of `A` equal to `GeneratingLine.Diagonal.bell`;
* `SeedBase.Central`: in the formal horizontal variable, the left base of each occurrence is
  the ray of its request and the right base its constant arm, after `δ` (so `r.active` and
  `r.idle` are the face transports at every specialization of `δ`);
* `SeedBase.DeskMarked`: the marks `m u` lie over the desk evaluations, and on every return
  `(m u, m v, φ)` the face points of `r.mark` at both ends are those of the left and right
  bases (these follow from `Central` by constant coefficients; they do not identify integral
  frames).

The desk evaluation `δ₀ : Ed.1.A →+* K` over the generic base is an input (an arbitrary live
plan and unrelated `U`, `σ` do not determine it; `SharedPlan` does not produce it), together
with an embedding `e : K →+* ℂ` extending `σ` on the constants of the base and sending `δ₀` to
the anchor of the final desk (`Desk.eq`, cf. `Centre.generic_constants`). This fixes the actual
pointed generic desk, and the statement is conditional on it. The face good open follows on a
desk point through `r.f` and `r.w.j`; for the finitely many further tests `ts` (nonzero under
`δ₀`, not inverted in `Ed.1.A`) the spread keeps `δ h` a unit, as in `Setup.marking_spread`.
If the actual desk needs a finite extension of `K`, `δ₀` and `e` should be taken there instead.

## Not included

* The comparison of the actual projected paths at positive cusp parameter with the marks
  (`OrderedArms.ordered_caps_all`), and of the marks `mk x j` at the start with the integral
  frames; separate, on the fixed data.
* The generic comparison and the realization; no proof from an arbitrary live plan is claimed.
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

namespace SeedBase

variable (S : SeedBase B σ)

/-- The integral system of a seed, with its index type and instances. -/
def systemOf (t : S.Seed) :
    Σ I : Type, Σ' (_ : Fintype I) (_ : DecidableEq I), ArithmeticSystem 2 (S.C₀ t).W I :=
  ⟨(S.frames t).I, inferInstance, inferInstance, (S.frames t).system⟩

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The seed carries the paired system of a request**, kept as data: the projections of
the ordered generating line on the original cage of the seed (`proj`, with its formula and its
face coordinates), whose left and right passes go into the boundary chart of the request; the
system of the seed is `GeneratingLine.Diagonal.system` of `r.Y.V` on these two passes, indexed
by `r.n.α × r.n.α` by definition (`sys`). -/
structure Carrying (t : S.Seed) (r : Ordinary.PairRequest Bt Ed) where
  /-- The field of the formula. -/
  F : IntermediateField ℚ ℂ
  hF : F ≤ (S.J₀ t).E
  c : Option r.Y.ι ⊕ Option r.Y.ι → F
  v : Option r.Y.ι ⊕ Option r.Y.ι → F
  /-- The formula of the ordered line. -/
  formula : SeedEstimates.GeneratingLine.Formula c v
  /-- The face coordinates on the base of the seed. -/
  b : Option r.Y.ι ⊕ Option r.Y.ι → (S.J₀ t).A
  /-- The two projections: left `f`, right `g`, and their bases on the face. -/
  proj : SeedEstimates.GeneratingLine.Projections r.Y.B (S.C₀ t) formula b hF
  sys : S.systemOf t = ⟨r.n.α × r.n.α, inferInstance, inferInstance,
    SeedEstimates.GeneratingLine.Diagonal.system r.Y.V proj.left proj.right⟩
  /-- The normal coordinates of both sides vanish on the base (`OrderedPair.first/second`). -/
  first : b (.inl none) = 0
  second : b (.inr none) = 0
  /-- The cusp of the original cage is at zero. -/
  cusp : (S.C₀ t).cusp
  /-- The lifted cusp is `0` and the auxiliary section of the moving line is `1`. -/
  lifted_zero : S.lifted t = 0
  aux_one : (S.Q t).aux = 1
  /-- The auxiliary section of the original cage is `1` (`OrderedPair.aux`); `ψ` need not be
  injective, so this is not a consequence of `aux_one`. -/
  cage_aux : (S.C₀ t).aux = 1
  /-- The velocity of the formula: `1` in the normal direction and `0` on the face, on both
  sides. -/
  vl : v (.inl none) = 1
  vr : v (.inr none) = 1
  sl : ∀ i, v (.inl (some i)) = 0
  sr : ∀ i, v (.inr (some i)) = 0

/-- The first pass of a carrier (the system). -/
abbrev Carrying.left {t : S.Seed} {r : Ordinary.PairRequest Bt Ed} (C : S.Carrying t r) :
    Pass (S.C₀ t).W r.Y.B.U :=
  C.proj.left

/-- The second pass of a carrier (the dual system). -/
abbrev Carrying.right {t : S.Seed} {r : Ordinary.PairRequest Bt Ed} (C : S.Carrying t r) :
    Pass (S.C₀ t).W r.Y.B.U :=
  C.proj.right

/-- **The central comparison with the requests** in the formal horizontal variable, for the
central desk evaluation `δ`. The lift rings are expanded along `S.lift` at `S.spec` (`ι`), and
on the face the left base of each occurrence is the ray of its request, the right base its
constant arm, after restricting `δ` along the refinement chain. -/
def Central (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring) : Prop :=
  ∃ ι : ∀ t, S.T t →+* PowerSeries B.ring,
    (∀ t, PowerSeries.constantCoeff.comp (ι t) = S.spec t) ∧
    (∀ t, (ι t).comp (S.lift t) = Polynomial.coeToPowerSeries.ringHom) ∧
    ∀ x,
      (ι (S.kind x)).comp ((S.ψ (S.kind x)).comp (carr x).proj.baseLeft.ψ) =
        (PowerSeries.map ((req x).chain.restrict δ)).comp (req x).ray.line ∧
      (ι (S.kind x)).comp ((S.ψ (S.kind x)).comp (carr x).proj.baseRight.ψ) =
        PowerSeries.C.comp (((req x).chain.restrict δ).comp ((req x).f.ψ.comp (req x).w.j.ψ))

/-- The face point of a mark of the request agrees with the image of the base point of the
seed at the fibre point `u` under a base map `h` to the face. -/
def FaceAt (t : S.Seed) (r : Ordinary.PairRequest Bt Ed) (u : B.Fibre) (m : r.Y.B.D.Mark)
    (h : Hom (S.J₀ t) r.Y.B.D) : Prop :=
  (r.Y.B.D.loc m).toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp ((S.ψ t).comp h.ψ)))

/-- **The desk marks of the occurrences**, on fixed marks `m u` of the final desk over the
desk evaluations `σ ∘ u ∘ δ` of the fibre points. For every pair of fibre points and every
scalar automorphism `φ` relating these marks, the face points of the mark of each request on
the return `(m u, m v, φ)` are those of the left and of the right base of its carrier. -/
def DeskMarked (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
    (m : B.Fibre → (Ed.1 : Hall).Mark) : Prop :=
  (∀ u, (Ed.1 : Hall).eval (m u) = σ.comp (u.toRingHom.comp δ)) ∧
  ∀ (u v : B.Fibre) (φ : ℂ →+* ℂ)
    (hφ : φ.comp ((Ed.1 : Hall).eval (m u)) = (Ed.1 : Hall).eval (m v)) x,
    let p : EmbeddingReturn (Ed.1 : Hall) := ⟨m u, m v, φ, hφ⟩
    S.FaceAt (S.kind x) (req x) u ((req x).mark p).x (carr x).proj.baseLeft ∧
    S.FaceAt (S.kind x) (req x) u ((req x).mark p).x (carr x).proj.baseRight ∧
    S.FaceAt (S.kind x) (req x) v ((req x).mark p).y (carr x).proj.baseLeft ∧
    S.FaceAt (S.kind x) (req x) v ((req x).mark p).y (carr x).proj.baseRight

/-- **The desk marks from the central comparison** (needs proof). On the same seed data,
carriers and central desk evaluation `δ`, over a desk evaluation `δ₀` that the embedding `e`
sends to the anchor of the final desk, with `e` extending `σ` on the constants: there are desk
marks `m` with `SeedBase.DeskMarked`. The marks lie over `σ ∘ u ∘ δ`, a point of the desk since
the constants of the desk are algebraic and `k` is algebraically closed; the face identities
follow from `Central` by constant coefficients (`Detector.Ray.init`). -/
theorem exists_deskMarked [IsAlgClosed k] (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
    (δ₀ : Ed.1.A →+* K) (e : K →+* ℂ)
    (he : e.comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hδ : B.M.e.comp δ = (algebraMap K L').comp δ₀) (hc : S.Central req carr δ) :
    ∃ m : B.Fibre → (Ed.1 : Hall).Mark, S.DeskMarked req carr δ m := by
  sorry

/-- **The interface between the algebraic core and the paths** (oai-miner, #4501): on the same
passes, the generating model holds everywhere (`GeneratingLine.Projections.Everywhere` of the
period variation of the request, as returned by `GeneratingLine.detector_model` and kept
through the joint shrink); the original cages have at least two holes; and every fibre point
gives a point of the original hall through `σ ∘ u ∘ S.spec ∘ S.ψ`. -/
def Geo (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) : Prop :=
  (∀ x, (carr x).proj.Everywhere (req x).Y.V.toArithmeticSystem) ∧
  (∀ t, (S.C₀ t).large) ∧
  ∀ t (u : B.Fibre), ∃ P : (S.J₀ t).Pt,
    P.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))

end SeedBase

namespace SeedSpread

variable (S : SeedSpread B σ)
variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

section Marked

variable [TopologicalSpace B.Fibre]

/-- **The marking of the occurrences**, on given markings `mk` and diagonals `diag` (kept as
data, for the separate comparison of the marks). Both directions occur at every seed read by an
occurrence (`dir` onto), and the auxiliary sections of the seed are its one auxiliary section
`S.spec (S.Q t).aux`, in the two directions. The markings lie over the actual base evaluation
`σ ∘ x ∘ S.spec ∘ S.ψ`, with the line coordinate, and have one chosen start: the marks of the
points `A.y₀` over the moving base point agree for all directions. The named sections of `A`
are `GeneratingLine.Diagonal.bell` of the diagonal, in the direction of the section. Two
occurrences reading the same seed need not have the same markings; downstream uses compare
both with one nominated frame (or use one seed per occurrence). -/
def Marked (A : S.Actual) (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x))
    (mk : ∀ x j, LegendreBlock.Marking (A.P (S.kind x) j) (S.C₀ (S.kind x)).W)
    (diag : ∀ x j,
      SeedEstimates.GeneratingLine.Diagonal (mk x j) (req x).Y.V (carr x).left (carr x).right) :
    Prop :=
  ∃ dir : ∀ t, S.J t → Bool, (∀ x, Function.Surjective (dir (S.kind x))) ∧
    (∀ x j, S.aux (S.kind x) j = S.spec (S.kind x) (S.Q (S.kind x)).aux) ∧
    (∀ x j (q : (A.P (S.kind x) j).dom),
      ((mk x j).base q).toRingHom.comp (S.C₀ (S.kind x)).baseHom.ψ =
        σ.comp (q.1.1.toRingHom.comp ((S.spec (S.kind x)).comp (S.ψ (S.kind x)))) ∧
      (mk x j).base q (S.C₀ (S.kind x)).w = q.1.2) ∧
    (∀ x j j' u, (mk x j).mark (A.y₀ (S.kind x) j u) = (mk x j').mark (A.y₀ (S.kind x) j' u)) ∧
    ∀ x j, A.gen (S.kind x) j ≍ (diag x j).bell (dir (S.kind x) j)

end Marked

end SeedSpread

namespace SeedBase

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The paths, the auxiliary sections and the markings** (needs proof; the analytic part).
On path-free seed data with one seed per occurrence and the interface `SeedBase.Geo`, there are
paths (with the working parameters, the full slots and (R4) on them), the auxiliary paths `A`,
markings and diagonals with `SeedSpread.Marked`, on the same carriers. -/
theorem exists_marked (S : SeedBase B σ) (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (hgeo : S.Geo req carr)
    (hB : Nonempty B.Fibre) (hbij : Function.Bijective S.kind) :
    ∃ P : S.Paths, letI : TopologicalSpace B.Fibre := ⊥;
      ∃ (A : (S.complete P).Actual)
        (mk : ∀ x j, LegendreBlock.Marking (A.P (S.kind x) j) (S.C₀ (S.kind x)).W)
        (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk x j) (req x).Y.V
          (carr x).left (carr x).right),
        (S.complete P).Marked A req carr mk diag := by
  sorry

end SeedBase

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The algebraic core** (needs proof): the centre, the path-free seed data with one seed per
occurrence, the carriers, the central desk evaluation with `SeedBase.Central`, and the interface
`SeedBase.Geo` for the paths (`SeedBase.exists_marked`).
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, there are a finite extension `L` of `K`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with a central desk evaluation `δ` over `δ₀` keeping the tests `ts` units, and, on
the same data, the marking
(`SeedSpread.Marked`), the central comparison with the rays and constant arms of the requests
(`SeedBase.Central`) and the desk marks (`SeedBase.DeskMarked`). -/
theorem ordinary_seed_algebraic (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (δ₀ : Ed.1.A →+* K) (e : K →+* ℂ)
    (he : e.comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Σ c, (q c).Slot),
        let req := fun x => (q (occ x).1).ask (occ x).2
        ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring),
          Function.Bijective S.kind ∧
          B.M.e.comp δ = (algebraMap K L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
          S.Central req carr δ ∧ S.Geo req carr := by
  sorry

/-- **The seed data without the desk marks** : everything in
`ordinary_seed_source` except the desk marks `m` and `SeedBase.DeskMarked`, which follow from
`SeedBase.Central` (`SeedBase.exists_deskMarked`); from `ordinary_seed_algebraic` and
`SeedBase.exists_marked`.
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, there are a finite extension `L` of `K`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with a central desk evaluation `δ` over `δ₀` keeping the tests `ts` units, and, on
the same data, the marking
(`SeedSpread.Marked`), the central comparison with the rays and constant arms of the requests
(`SeedBase.Central`) and the desk marks (`SeedBase.DeskMarked`). -/
theorem ordinary_seed_core (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (δ₀ : Ed.1.A →+* K) (e : K →+* ℂ)
    (he : e.comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ x j, LegendreBlock.Marking (A.P (S.kind x) j) (S.C₀ (S.kind x)).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk x j) (req x).Y.V
              (carr x).left (carr x).right),
            B.M.e.comp δ = (algebraMap K L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ := by
  intro q
  obtain ⟨L, _, _, B, hB, hcard, hi, S, occ, carr, δ, hbij, hδ, hts', hC, hG⟩ :=
    ordinary_seed_algebraic a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨P, A, mk, diag, hM⟩ := S.exists_marked _ carr hG hB hbij
  exact ⟨L, _, _, B, hB, hcard, hi, S.complete P, A, occ, carr, δ, mk, diag, hδ, hts', hM, hC⟩

/-- **The joint geometric source of the seed data**, from `ordinary_seed_core` and
`SeedBase.exists_deskMarked`.
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, there are a finite extension `L` of `K`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with a central desk evaluation `δ` over `δ₀` keeping the tests `ts` units, and, on
the same data, the marking
(`SeedSpread.Marked`), the central comparison with the rays and constant arms of the requests
(`SeedBase.Central`) and the desk marks (`SeedBase.DeskMarked`). -/
theorem ordinary_seed_source (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (δ₀ : Ed.1.A →+* K) (e : K →+* ℂ)
    (he : e.comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ x j, LegendreBlock.Marking (A.P (S.kind x) j) (S.C₀ (S.kind x)).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk x j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : B.Fibre → (Ed.1 : Hall).Mark),
            B.M.e.comp δ = (algebraMap K L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧ S.DeskMarked req carr δ m := by
  intro q
  obtain ⟨L, _, _, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, hδ, hts', hM, hC⟩ :=
    ordinary_seed_core a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨m, hm⟩ := S.exists_deskMarked _ carr δ δ₀ e he hδ₀ hδ hC
  exact ⟨L, _, _, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m, hδ, hts', hM, hC, hm⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
