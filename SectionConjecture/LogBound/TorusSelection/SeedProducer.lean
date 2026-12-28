import SectionConjecture.LogBound.TorusSelection.SeedAlgebraic

/-!
# The ordinary seeds from the fixed live plan

Order all requested pairs over a first centre, then choose the final centre
with all their lifts. The generic desk evaluation, its tests and the face
equations travel through the same comparison map. The carriers, paths and
desk marks are those of the resulting family throughout.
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

open SeedEstimates.GeneratingLine

set_option maxHeartbeats 400000 in
/-- Trmark 153–209. The algebraic construction only needs a finite family
of pairs. In particular the pairs can come from different plans on one desk. -/
theorem pair_requests_algebraic (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    {Λ : Type} [Finite Λ] (req : Λ → Ordinary.PairRequest Bt Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      FiniteDimensional K L ∧ Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Λ),
        let ask := req ∘ occ
        ∃ (carr : ∀ x, S.Carrying (S.kind x) (ask x)) (δ : Ed.1.A →+* B.ring),
          Function.Bijective S.kind ∧
          B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
          S.Central ask carr δ ∧ S.Geo ask carr := by
  classical
  have hN : 0 < 2 * p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  obtain ⟨B₀, δ, hB₀, units⟩ := Centre.exists_generic_eval_top a hN K δ₀ ts hts
  let : Algebra K ℂ := (e.comp (algebraMap K K₁)).toAlgebra
  obtain ⟨hK, F, finite, le, P, orig, pairs⟩ := first_origins B₀ δ₀ δ hB₀ e he hδ₀ req
  let τ := e.comp (⊤ : IntermediateField K K₁).val.toRingHom
  obtain ⟨L, fd, take⟩ := TupleOrigin.common_centre_lifts B₀ e orig a hN hK i
    (fun x lft => PairsOver B₀ τ (top_constants e he) δ (req x) (P x) (orig x) lft) pairs
  obtain ⟨H, cmp, _, _, nonempty, card, sep, hp⟩ := take ∅ Set.finite_empty
  obtain ⟨alg, tower, comp, pt⟩ :=
    B₀.M.compare_top H.M e hK cmp.incl cmp.point δ δ₀ hB₀
  refine ⟨L, inferInstance, inferInstance, alg, tower, H, fd, nonempty, card, sep, ?_⟩
  let δ' := cmp.incl.comp δ
  have hd : H.M.genericPoint.comp δ' = (Ed.1 : Hall).a.toRingHom := pt.trans hδ₀
  have hu : ∀ h ∈ ts, IsUnit (δ' h) := fun h hh => (units h hh).map cmp.incl
  have hc : ∀ a, H.M.genericPoint (H.spreadChart (MvPolynomial.C a)) = σ a :=
    H.spread_constants L.val.toRingHom (RingHom.ext fun x => RingHom.congr_fun he x)
  have chosen := fun x => hp x (Empty.elim : Empty → B₀.ring)
    ∅ Set.finite_empty ∅ Set.finite_empty ∅ Set.finite_empty
  choose ds hev using chosen
  have D : ∀ x, OrderedSeed σ H.spreadChart δ' (req x) :=
    fun x => OrderedSeed.ofPair (req x) δ (ds x) (hev x) (TupleOrigin.onCentre_chart cmp x)
  obtain ⟨S, occ, carr, bij, central, geo⟩ := SeedBase.of_ordered_lines (B := H) req δ'
    H.M.genericPoint H.M.generic_injective hc hd D
  exact ⟨S, occ, carr, δ', bij, comp, hu, central, geo⟩

set_option maxHeartbeats 400000 in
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
  classical
  intro q
  let Λ := Σ c, (q c).Slot
  let req : Λ → Ordinary.PairRequest Bt Ed := fun x => (q x.1).ask x.2
  obtain ⟨L, iL, iKL, iK₁L, iT, H, _, data⟩ :=
    pair_requests_algebraic a i req δ₀ e he hδ₀ ts hts
  exact ⟨L, iL, iKL, iK₁L, iT, H, data⟩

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
