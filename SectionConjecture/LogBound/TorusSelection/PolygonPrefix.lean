import SectionConjecture.LogBound.TorusSelection.PrefixStart
import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.SeedPolygon

/-!
# The translated polygon prefix of the ordinary seeds

Trmark 95–151 and 163–209, trperiod 1129–1157. Use the actual seed family
of `ordinary_seeds` on its original centre. Choose the subdivision, the
translated cover and the arc chart before the stage data. The sections,
starting marks and ordered generating slots survive replacement of the
paths by the regular polygons on that same cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree Ordinary
open OAI.NumberTheory.Transcendence.Groups TorusLevels TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedSpread

variable (S : SeedSpread B σ) [TopologicalSpace B.Fibre] (A : S.Actual)

/-- Choose one translated realized cover and one arc chart for the actual
seed paths. All later stage data use this cover. The regular polygon reads
the same named section in every original ordered generating slot. -/
theorem exists_polygon_prefix
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (hB : Nonempty B.Fibre)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (depth : S.Seed → ℕ)
      (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2))
      (r : (S.input depth boxes).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
      (C : ArcChart l (fun g : e.Y => g.val)),
      (S.input depth boxes).Translated σ i r ∧
      Nonempty ((S.systems depth boxes).Realization r) ∧
      (∀ (base : StageAt e → FI) (P : StageAt e → ℕ)
        (energy bound extra : StageAt e → ℝ),
        Prefix (PrefixChart (S.input depth boxes) σ i (S.systems depth boxes) r C
          base P energy bound extra)) ∧
      ∀ t (x : B.Fibre) (a : S.A t),
        A.transport t x a (((S.interpolated boxes r).paths t).γ x a) =
          A.transport t x a ((S.paths t).γ x a) := by
  obtain ⟨depth, ⟨boxes⟩⟩ := S.exists_boxes hε
  obtain ⟨r, hr, hY⟩ := (S.systems depth boxes).exists_translated_realized i hi hB
  obtain ⟨C⟩ := ArcChart.exists_at_origin (l := l) e.gen
  refine ⟨depth, boxes, r, C, hr, hY, ?_, ?_⟩
  · intro base P energy bound extra
    exact prefix_chart (S.input depth boxes) σ i (S.systems depth boxes) r C hr hY
      base P energy bound extra
  · exact A.transport_interpolated boxes r

variable {ε : ℝ} {depth : S.Seed → ℕ}
    (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2))
    (r : (S.input depth boxes).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
    {d Ed : Subtype Pd} {Nd : Generators d} {Bt : Tests Nd}

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Polygon interpolation keeps the original covers, starting marks,
diagonals and named sections. Thus the same marking of the ordinary
occurrences applies after interpolation; no new marking is chosen. -/
theorem marked_interpolated (req : S.Λ → PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x))
    (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
    (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
      (carr x).left (carr x).right)
    (hM : S.Marked A req carr mk diag) :
    (S.interpolated boxes r).Marked (A.interpolated boxes r) req carr mk diag :=
  hM

end SeedSpread

section Ordinary

variable [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Tangent.Current]

local notation "R" => MvPolynomial (Fin f.π.a) U.C.R

set_option maxHeartbeats 400000 in
/-- The ordinary-seed producer with its translated polygon prefix. The
same occurrences, desk evaluation, units, markings and central comparisons
are retained. For each requested subdivision accuracy, the realized cover
and arc chart are chosen before every later stage parameter. The original
ordered transports and the marking hold on their polygon paths as well.
This supplies the geometric `Prefix` input on the actual ordinary seeds;
the remaining stage rules of `Coverage.assemble` are separate. -/
theorem ordinary_polygon_prefix [Algebra K ℂ] (a₀ : U.At 0)
    (he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ) :
    ∃ (Kd : IntermediateField ℚ ℂ) (D : Desk Kd), (∀ w : Kd, IsAlgebraic K w.val) ∧
      let d := (⟨D, principal.self D⟩ : Subtype (principal D))
      ∃ (Nd : Generators d) (Bt : Tests Nd),
      ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
        Nonempty (LivePlan (admissible d Bt.selection) Ed) ∧
    ∃ (K₁ : IntermediateField K ℂ) (_ : FiniteDimensional K K₁) (δ₀ : Ed.1.A →+* K₁),
      Function.Injective δ₀ ∧ (algebraMap K₁ ℂ).comp δ₀ = (Ed.1 : Hall).a.toRingHom ∧
      (algebraMap K₁ ℂ).comp ((algebraMap K K₁).comp
        ((algebraMap R K).comp (algebraMap k R))) = σ ∧
      ∀ (a : U.At 0), (∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1) →
      ∀ (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
        (s : LivePlan (admissible d Bt.selection) Ed)
        (ts : Finset Ed.1.A), (∀ h ∈ ts, h ≠ 0) →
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
            Function.Injective δ ∧ B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧
            (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧
            S.DeskMarked req carr δ m ∧
            ∀ ε : ℝ, 0 < ε →
              ∃ (depth : S.Seed → ℕ)
                (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2))
                (r : (S.input depth boxes).joint.OnCover l.sectionAtZero
                  (fun g : e.Y => g.val) σ)
                (C : ArcChart l (fun g : e.Y => g.val)),
                (S.input depth boxes).Translated σ i r ∧
                Nonempty ((S.systems depth boxes).Realization r) ∧
                (∀ (base : StageAt e → FI) (P : StageAt e → ℕ)
                  (energy bound extra : StageAt e → ℝ),
                  Prefix (PrefixChart (S.input depth boxes) σ i (S.systems depth boxes) r C
                    base P energy bound extra)) ∧
                (∀ t (x : B.Fibre) (a : S.A t),
                  A.transport t x a (((S.interpolated boxes r).paths t).γ x a) =
                    A.transport t x a ((S.paths t).γ x a)) ∧
                (S.interpolated boxes r).Marked (A.interpolated boxes r) req carr mk diag := by
  obtain ⟨Kd, D, alg, Nd, Bt, late⟩ := ordinary_seeds a₀ he
  refine ⟨Kd, D, alg, Nd, Bt, late.mono ?_⟩
  intro Ed ⟨live, K₁, fd, δ₀, inj, hpoint, constants, seeds⟩
  refine ⟨live, K₁, fd, δ₀, inj, hpoint, constants, ?_⟩
  intro a one i s ts hts q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    injective, eq, units, marked, central, desk⟩ := seeds a one i s ts hts
  let : TopologicalSpace B.Fibre := ⊥
  refine ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    injective, eq, units, marked, central, desk, ?_⟩
  intro ε hε
  obtain ⟨depth, boxes, r, C, hr, hY, hprefix, transport⟩ :=
    S.exists_polygon_prefix A i hi hB hε
  exact ⟨depth, boxes, r, C, hr, hY, hprefix, transport,
    S.marked_interpolated A boxes r _ carr mk diag marked⟩

end Ordinary

end

end SectionConjecture.LogBound.TorusSelection.Coverage
