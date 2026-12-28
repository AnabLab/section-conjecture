import SectionConjecture.LogBound.TorusSelection.SeedAlgebraic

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

The desk evaluation `δ₀ : Ed.1.A →+* K₁` over a finite extension `K₁` of the function field
`K` of the base is an input (an arbitrary live plan and unrelated `U`, `σ` do not determine
it; `SharedPlan` does not produce it), together with an embedding `e : K₁ →+* ℂ` extending
`σ` on the constants of the base and sending `δ₀` to the anchor of the final desk (`Desk.eq`,
cf. `Centre.generic_constants`). This fixes the actual pointed generic desk, and the statement
is conditional on it. The face good open follows on a desk point through `r.f` and `r.w.j`; for
the finitely many further tests `ts` (nonzero under `δ₀`, not inverted in `Ed.1.A`) the spread
keeps `δ h` a unit, as in `Setup.marking_spread`.
The extension `K₁` is needed: the first detectors are finite étale over the level cover (trmark
95–100 and 155–156, `joint_sector_tests`), and the final desk refines them by principal opens
in the same field, so it is read over a finite extension of `K` and no descent to `K` is
claimed. The centre stays over `K`, with `L` over `K₁`; the full fibre has `finrank K L` points.

The comparison `Central` is exact in the formal variable of the line. The base maps `ψ` are
chosen here for this: they send the left face coordinates to the lift of the coordinates of
the ray (`Detector.Ray.along`), not to those of another parameter of the line.

## Not included

* The comparison of the actual projected paths at positive cusp parameter with the marks
  (`OrderedArms.ordered_caps_all`), and of the marks `mk t j` at the start with the integral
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

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The algebraic core**. Trmark 153–209, [M] 4880–4888 and 6262–6275,
#3672 comments 8135672668 and 8137661457. For a fixed admissible live plan with its actual
requests `q`, and a desk evaluation `δ₀` over a finite extension `K₁` of `K`: a finite extension
`L` of `K` containing `K₁`, a centre `B` over it with nonempty and full fibre and the separated
coordinate `i`, path-free seed data `S : SeedBase B σ` with one seed per
occurrence and the occurrences identified with those of the requests (`occ`), the carriers
`carr` (projections of the ordered line, literal equality of systems, normalizations), a central
desk evaluation `δ` over `δ₀` keeping the tests `ts` units, `SeedBase.Central`, and the
interface `SeedBase.Geo` for the paths (`SeedBase.exists_marked`). -/
theorem ordinary_seed_algebraic (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Σ c, (q c).Slot),
        let req := fun x => (q (occ x).1).ask (occ x).2
        ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring),
          Function.Bijective S.kind ∧
          B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
          S.Central req carr δ ∧ S.Geo req carr := by
  exact ordinary_seed_algebraic_of_pairs a one i s δ₀ e he hδ₀ ts hts

/-- **The seed data without the desk marks**: everything in `ordinary_seed_source` except the
desk marks `m` and `SeedBase.DeskMarked` (which follow from `SeedBase.Central`,
`SeedBase.exists_deskMarked`): the centre, the seed data `S` with the auxiliary paths `A`, the
occurrences, the carriers, `δ`, the markings with `SeedSpread.Marked`, and `SeedBase.Central`.
From `ordinary_seed_algebraic` and `SeedBase.exists_marked`. -/
theorem ordinary_seed_core (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right),
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ := by
  intro q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, occ, carr, δ, hbij, hδ, hts', hC, hG⟩ :=
    ordinary_seed_algebraic a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨P, A, mk, diag, hM⟩ := S.exists_marked _ carr hG hB hbij
  exact ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S.complete P, A, occ, carr, δ, mk, diag,
    hδ, hts', hM, hC⟩

/-- **The joint geometric source of the seed data**, from `ordinary_seed_core` and
`SeedBase.exists_deskMarked`.
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, and a desk evaluation `δ₀` over a finite
extension `K₁` of `K`, there are a finite extension `L` of `K` containing `K₁`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with a central desk evaluation `δ` over `δ₀` keeping the tests `ts` units, and, on
the same data, the marking with one start for each seed (`SeedSpread.Marked`), the central
comparison with the rays and constant arms of the requests
(`SeedBase.Central`) and the desk marks (`SeedBase.DeskMarked`). -/
theorem ordinary_seed_source (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : B.Fibre → (Ed.1 : Hall).Mark),
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧ S.DeskMarked req carr δ m := by
  intro q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, hδ, hts', hM, hC⟩ :=
    ordinary_seed_core a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨m, hm⟩ := S.exists_deskMarked _ carr δ δ₀ e he hδ₀ hδ hC
  exact ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    hδ, hts', hM, hC, hm⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
