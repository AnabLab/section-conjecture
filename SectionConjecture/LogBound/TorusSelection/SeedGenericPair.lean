import SectionConjecture.LogBound.TorusCharts.SpreadLine
import SectionConjecture.LogBound.SeedEstimates.RequestVariation
import SectionConjecture.LogBound.GeneratingLine.PairOrigin

/-!
# The generic ordered pair of one occurrence over the first centre

Doubt 13 (#3672), step 2 of `Coverage.ordinary_seed_algebraic` (#4501), in the split of #3672
comment 8138153287, with the interface of comment 8138353583. Fix a first centre `B₀` (step 1,
`Centre.exists_generic_eval`), an embedding `τ` of its field into `ℂ` extending `σ` on the
constants, and a desk evaluation `δ : Ed.1.A →+* B₀.ring` whose complex point `τ ∘ B₀.M.e ∘ δ` is
the anchor of the final desk. For every request `r`, `generic_pair` gives the ordered generating
line of `GeneratingLine.detector_model_early` on the spread `B₀.spreadChart` at the point
`τ ∘ B₀.M.e`. Its inputs are:
* the trivial line chart `B₀.ring[X]`, with `p = id` and `q = evalRingHom 0`, the same for every
  occurrence;
* the pass `r.w.j.comp r.f` from the desk of the request to the hall of its estimate;
* the restriction `r.chain.restrict δ` of the desk evaluation;
* the axis `r.axis` and the slope `r.slope` of the ray.

The origin comes first: the ordering and first lift `e : TupleOrigin` of the generating line
are fixed on `B₀`, before the later requests. Then over every replacement lift `L` of `e`, in
particular the lift `onCentre m x` rebased to the final centre (step 4), and for all finite sets
`w`, `s`, `t` and `extra`, there is a pair `d : PairAt … e L extra`: its cage `d.M.line`, its
face coordinates `d.u` and its projections `d.legs`, with `d.pair : OrderedPair` over the base
`L`. With `L := e.base` and `extra := ∅` this is the conclusion of `detector_model`. The origins
of the occurrences are the input of `TupleOrigin.common_centre_lifts` (step 3).

The mark of the desk of `r` over `τ ∘ B₀.M.e ∘ r.chain.restrict δ` is the anchor mark
`Hall.zero` of the final desk, pulled back along the refinement chain
(`RefinementChain.exists_mark`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Centre

open SAV OAI.NumberTheory.Transcendence Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L₀ : Type} [Field K] [Field L₀]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L₀]

/-- The spread chart reads the constants through `τ ∘ B₀.M.e` as `σ`, once `τ` extends `σ` on
the constants of the base. -/
theorem spread_constants (B₀ : Centre U N K L₀) (τ : L₀ →+* ℂ) {σ : k →+* ℂ}
    (hτ : τ.comp ((algebraMap K L₀).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ) (a : k) :
    (τ.comp B₀.M.e) (B₀.spreadChart (C a)) = σ a := by
  change τ (B₀.M.e (algebraMap (Localization.Away B₀.chart.h) B₀.ring
    (eval₂Hom (algebraMap k (Localization.Away B₀.chart.h)) (fun i => (B₀.chart.y i).val)
      (C a)))) = σ a
  rw [eval₂Hom_C]
  change τ (B₀.M.e (algebraMap (Localization.Away (U.h * B₀.M.b)) (AdjoinRoot B₀.M.p)
    (algebraMap k (Localization.Away (U.h * B₀.M.b)) a))) = σ a
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R)
    (Localization.Away (U.h * B₀.M.b))]
  exact (congrArg τ (B₀.M.base (algebraMap k (MvPolynomial (Fin n) U.C.R) a))).trans
    (RingHom.congr_fun hτ a)

end SectionConjecture.LogBound.TorusCharts.Centre

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop} {D E : Subtype Pd}

namespace RefinementChain

/-- Restriction along a chain commutes with any map of the values. -/
theorem comp_restrict (l : RefinementChain D E) {A A' : Type} [CommRing A] [CommRing A']
    (g : A →+* A') : ∀ ψ : E.1.A →+* A, g.comp (l.restrict ψ) = l.restrict (g.comp ψ) := by
  induction l with
  | nil => exact fun _ => rfl
  | @step D E F i r ih =>
    intro ψ
    change g.comp ((r.restrict ψ).comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ) =
      (r.restrict (g.comp ψ)).comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ
    rw [← ih ψ, RingHom.comp_assoc]

/-- A mark of the last desk of a chain gives a mark of its first desk over the restricted
point. -/
theorem exists_mark (l : RefinementChain D E) :
    ∀ y : (E.1 : Hall).Mark, ∃ y' : (D.1 : Hall).Mark,
      (D.1 : Hall).eval y' = l.restrict ((E.1 : Hall).eval y) := by
  induction l with
  | nil => exact fun y => ⟨y, rfl⟩
  | @step D E F i r ih =>
    intro y
    obtain ⟨y₁, hy₁⟩ := ih y
    refine ⟨(Desk.arrow (show D.1 ≤ E.1 from i)).lift y₁, ?_⟩
    rw [Pass.eval_lift, hy₁]
    rfl

end RefinementChain

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts MvPolynomial Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.GeneratingLine

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
  {K L₀ : Type} [Field K] [Field L₀] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L₀]
  {σ : k →+* ℂ}
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The generic ordered pair of one occurrence**, as a proposition. Over the first centre `B₀`,
at the point `τ ∘ B₀.M.e` and with the trivial line chart, the request `r` has a formula `P` and
an origin `e` (ordering and first lift) such that, over every replacement lift `L` of `e` and for
all further finite requests `w`, `s`, `t`, `extra`, there is a pair over `L` of the detector pair
of `r` (pass `r.w.j.comp r.f`, evaluation `r.chain.restrict δ`, axis `r.axis`, slope `r.slope`)
whose projections satisfy the generating model of the period variation `r.Y.V` everywhere.
Kept as a definition, so that the long statement is elaborated once. -/
def GenericPair (B₀ : Centre U N K L₀) (τ : L₀ →+* ℂ)
    (hτ : τ.comp ((algebraMap K L₀).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (δ : Ed.1.A →+* B₀.ring) (r : Ordinary.PairRequest Bt Ed) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (le : r.Y.E ≤ F)
    (P : Formula (pairedCentre r.Y.G le) (pairedNormal F r.Y.ι))
    (e : TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X]) (evalRingHom 0) (τ.comp B₀.M.e)),
    ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → B₀.ring) (s : Set B₀.ring), s.Finite →
      ∀ (t : Set B₀.ring[X]), t.Finite → ∀ (extra : Set L.B), extra.Finite →
      ∃ d : PairAt r.Y.B σ (B₀.spread_constants τ hτ)
          (detectorPair (r.w.j.comp r.f) (r.chain.restrict δ) r.axis r.slope (RingHom.id _)) w
          (detectorCoeffs (r.w.j.comp r.f) (r.chain.restrict δ) r.slope ∪ s) t P e L extra,
        d.legs.Everywhere r.Y.V.toArithmeticSystem

set_option maxHeartbeats 400000 in
/-- **The generic ordered pair of one occurrence** (step 2 of `ordinary_seed_algebraic`): for a
desk evaluation `δ` whose complex point `τ ∘ B₀.M.e ∘ δ` is the anchor of the final desk, every
request `r` has the generic ordered pair `GenericPair B₀ τ hτ δ r`. -/
theorem generic_pair (B₀ : Centre U N K L₀) (τ : L₀ →+* ℂ)
    (hτ : τ.comp ((algebraMap K L₀).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (δ : Ed.1.A →+* B₀.ring) (hδ : (τ.comp B₀.M.e).comp δ = (Ed.1 : Hall).a.toRingHom)
    (r : Ordinary.PairRequest Bt Ed) : GenericPair B₀ τ hτ δ r := by
  have := B₀.M.domain
  have hm := r.chain.exists_mark (Ed.1 : Hall).zero
  have ref : (r.D.1 : Hall).eval hm.choose = (τ.comp B₀.M.e).comp (r.chain.restrict δ) := by
    rw [hm.choose_spec, r.chain.comp_restrict, hδ]
    exact congrArg (fun x => r.chain.restrict (Sol.toRingHom x)) (Ed.1 : Hall).loc_zero
  exact detector_model_early (H := (r.D.1 : Hall)) (Y := r.Y) (m := r.selected.readiness.1)
    (f := B₀.spreadChart) (p := RingHom.id B₀.ring[X]) (q := evalRingHom 0)
    (z := τ.comp B₀.M.e) (σ := σ) (hz := B₀.spread_constants τ hτ) (hY := r.w.j.comp r.f)
    (i := r.chain.restrict δ) (a₀ := r.axis) (c₀ := r.slope)
    r.selected.readiness.2 B₀.spreadChart_etale
    (RingHom.Etale.of_bijective (f := RingHom.id B₀.ring[X]) Function.bijective_id)
    (RingHom.comp_id _) hm.choose ref

end SectionConjecture.LogBound.TorusSelection.Coverage
