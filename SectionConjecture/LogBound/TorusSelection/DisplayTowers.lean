import SectionConjecture.LogBound.TorusSelection.SeedProducer
import SectionConjecture.LogBound.SeedEstimates.CommonTowers

/-!
# Ordered towers of the displays on the centre of the actual seed lines

Trmark 95–119 and 155–220. At fixed order first take the evaluation
of the common desk on the initial centre. Include both the detector
origins and the ordered composite origins in the finite descent.
The comparison on the original base is literally the same map.
The slot and composite indices differ, even for a code with no slots.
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

section

open SeedEstimates.GeneratingLine
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {σ : k →+* ℂ}
    [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
    {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
    {K : Type} [Field K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    {K₁ : Type} [Field K₁] [Algebra K K₁]

set_option maxHeartbeats 400000 in
/-- A slot supplies ordered data at any comparison, before making any
choice of the centre or of the other family of origins. -/
private theorem display_slot_origins [Algebra K ℂ]
    (B₀ : Centre U N K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    {Λ : Type} (req : Λ → Ordinary.PairRequest Bt Ed) :
    ∃ orig : Λ → TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X])
        (Polynomial.evalRingHom 0) (e.comp B₀.M.genericPoint),
      ∀ {L : IntermediateField K ℂ} (H : Centre U N K L)
        (slots : TupleOrigin.Comparisons B₀ e orig H),
        Nonempty (∀ x, OrderedSeed σ H.spreadChart (slots.incl.comp δ) (req x)) := by
  classical
  refine (first_origins B₀ δ₀ δ hB₀ e he hδ₀ req).2.elim fun F hF => ?_
  refine hF.elim fun finite hle => ?_
  refine hle.elim fun le hP => ?_
  refine hP.elim fun P ho => ?_
  refine ho.elim fun orig pairs => ⟨orig, ?_⟩
  intro L H slots
  have chosen := fun x => pairs x (TupleOrigin.onCentre slots x)
    (Empty.elim : Empty → B₀.ring) ∅ Set.finite_empty ∅ Set.finite_empty ∅ Set.finite_empty
  choose ds hev using chosen
  exact ⟨fun x => OrderedSeed.ofPair (req x) δ (ds x) (hev x)
    (TupleOrigin.onCentre_chart slots x)⟩

set_option maxHeartbeats 400000 in
/-- Take the centre of the sum, keeping the extra comparisons and
the ordered slots over its single inclusion. No plans enter the descent. -/
private theorem centre_with_slots [Algebra K ℂ] [CharZero K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    (B₀ : Centre U N K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    {x : V.family.B k} (a : U.At x) (hN : 0 < N) (i : Fin (n + (model G).dim))
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ)
    {Λ I : Type} [Finite Λ] [Finite I] (req : Λ → Ordinary.PairRequest Bt Ed)
    (extra : I → TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X])
        (Polynomial.evalRingHom 0) (e.comp B₀.M.genericPoint)) :
    ∃ (L : IntermediateField K ℂ) (H : Centre U N K L)
        (codes : TupleOrigin.Comparisons B₀ e extra H),
      FiniteDimensional K L ∧ Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
      IsUnit ((H.chart.y i).val - 1) ∧
      Nonempty (∀ j, OrderedSeed σ H.spreadChart (codes.incl.comp δ) (req j)) := by
  classical
  refine (display_slot_origins B₀ δ e δ₀ hB₀ he hδ₀ req).elim fun orig ready => ?_
  let allOrigins := Sum.elim orig extra
  refine (TupleOrigin.common_centre_separated B₀ e allOrigins a hN hK i).elim fun L hL => ?_
  refine (hL.2 ∅ Set.finite_empty).elim fun H hH => ?_
  let cmp := Classical.choice hH.1
  let restrict {J : Type} (u : J → Λ ⊕ I) :
      TupleOrigin.Comparisons B₀ e (allOrigins ∘ u) H :=
    ⟨cmp.incl, cmp.etale, cmp.base, cmp.point, fun j => cmp.lift (u j),
      fun j => cmp.lift_etale (u j), fun j => cmp.under (u j), fun j => cmp.lift_point (u j)⟩
  let slots : TupleOrigin.Comparisons B₀ e orig H :=
    restrict (Sum.inl : Λ → Λ ⊕ I)
  let codes : TupleOrigin.Comparisons B₀ e extra H :=
    restrict (Sum.inr : I → Λ ⊕ I)
  have rest := hH.2.2.2
  exact ⟨L, H, codes, hL.1, rest.1, rest.2.1, rest.2.2, ready H slots⟩

end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

open SeedEstimates.GeneratingLine

open Ordinary.Requests
open scoped Polynomial

variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    {J : Type} [Finite J]
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    (hz : ∀ x : k, (e.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)

abbrev DisplayCode := Σ j, (s j).plan.tree.Code

abbrev displayAssembly (j : DisplayCode s) :=
  (at_code.{0,0} (s j.1).plan (s j.1).allowed j.2).2

abbrev DisplayOrigin :=
  TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X]) (Polynomial.evalRingHom 0)
    (e.comp B₀.M.genericPoint)

abbrev DisplayTower (M : ℕ) (j : DisplayCode s) :=
  TowerPlan (p := RingHom.id B₀.ring[X]) (e := Polynomial.evalRingHom 0)
    (displayAssembly s j) σ hz δ M

variable [Algebra K ℂ]

set_option maxHeartbeats 400000 in
/-- All the interpolation requests can still be made on this very
centre. At level one use `stopsAtCentre plans cmp`, retaining the
chosen `frameAtCentre` for every higher level. -/
def DisplayTowers {L : IntermediateField K ℂ} (H : Centre U (2 * p) K L)
    (δ' : Ed.1.A →+* H.ring) : Prop :=
  ∃ (M : ℕ) (_ : ∀ j, (displayAssembly s j).fee ≤ M)
    (plans : ∀ j, DisplayTower s B₀ δ e hz M j)
    (cmp : TupleOrigin.Comparisons B₀ e (fun j => (plans j).origin) H),
    cmp.incl.comp δ = δ'

/-- Restrict the ordered comparisons, without changing the map on the desk. -/
def displayRestriction {L : IntermediateField K ℂ} {H : Centre U (2 * p) K L}
    {I I' : Type} {o₀ : I → DisplayOrigin B₀ e}
    (m : TupleOrigin.Comparisons B₀ e o₀ H) (f₀ : I' → I) :
    TupleOrigin.Comparisons B₀ e (o₀ ∘ f₀) H where
  incl := m.incl
  etale := m.etale
  base := m.base
  point := m.point
  lift j := m.lift (f₀ j)
  lift_etale j := m.lift_etale (f₀ j)
  under j := m.under (f₀ j)
  lift_point j := m.lift_point (f₀ j)

set_option maxHeartbeats 400000 in
/-- The marked data over a fixed centre, indexed by the actual finite request list. -/
private def DisplaySeedResult {L' : Type} [Field L'] [Algebra K L']
    (H : Centre U (2 * p) K L') (δ' : Ed.1.A →+* H.ring)
    {Λ : Type} (requests : Λ → Ordinary.PairRequest Bt Ed) (σ : k →+* ℂ) : Prop :=
  ∃ S : SeedSpread H σ, letI : TopologicalSpace H.Fibre := ⊥;
    ∃ (A : S.Actual) (occ : S.Λ ≃ Λ),
      let req := fun x => requests (occ x)
      ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x))
        (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
        (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
          (carr x).left (carr x).right)
        (m : H.Fibre → (Ed.1 : Hall).Mark),
        Function.Bijective S.kind ∧ S.Marked A req carr mk diag ∧
        S.Central req carr δ' ∧ S.DeskMarked req carr δ' m

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K] [Algebra K ℂ]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] in
set_option maxHeartbeats 400000 in
/-- Make the paths at a fixed centre with an abstract coefficient field. -/
private theorem display_ordered_result {L' : Type} [Field L'] [Algebra K L']
    [Algebra K₁ L'] [IsScalarTower K K₁ L']
    (H : Centre U (2 * p) K L') (δ' : Ed.1.A →+* H.ring)
    {Λ : Type} [Finite Λ] (req : Λ → Ordinary.PairRequest Bt Ed)
    (δ₀ : Ed.1.A →+* K₁)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (comp : H.M.e.comp δ' = (algebraMap K₁ L').comp δ₀)
    (nonempty : Nonempty H.Fibre)
    (ρ : H.ring →+* ℂ) (hinj : Function.Injective ρ)
    (hc : ∀ x, ρ (H.spreadChart (MvPolynomial.C x)) = σ x)
    (hd : ρ.comp δ' = (Ed.1 : Hall).a.toRingHom)
    (ordered : Nonempty (∀ x, OrderedSeed σ H.spreadChart δ' (req x))) :
    DisplaySeedResult H δ' req σ := by
  obtain ⟨D⟩ := ordered
  obtain ⟨S, occ, carr, bij, central, geo⟩ :=
    SeedBase.of_ordered_lines (B := H) req δ' ρ hinj hc hd D
  obtain ⟨paths, A, mk, diag, marked⟩ := S.exists_marked (req ∘ occ) carr geo nonempty bij
  obtain ⟨m, desk⟩ := S.exists_deskMarked (req ∘ occ) carr δ' δ₀ e he hδ₀ comp central
  exact ⟨S.complete paths, A, occ, carr, mk, diag, m, bij, marked, central, desk⟩

set_option maxHeartbeats 400000 in
/-- Make the finite descent before taking marked paths. The extra origins
are indexed independently of the detector requests. -/
private theorem common_display_origins [FiniteDimensional K K₁] (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ)
    {Λ I : Type} [Finite Λ] [Finite I] (req : Λ → Ordinary.PairRequest Bt Ed)
    (extra : I → DisplayOrigin B₀ e) :
    ∃ (L : IntermediateField K ℂ) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (H : Centre U (2 * p) K L) (δ' : Ed.1.A →+* H.ring),
      FiniteDimensional K L ∧ Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
      IsUnit ((H.chart.y i).val - 1) ∧
      H.M.e.comp δ' = (algebraMap K₁ L).comp δ₀ ∧
      Function.Injective δ' ∧ (∀ x, IsUnit (δ x) → IsUnit (δ' x)) ∧
      (∃ cmp : TupleOrigin.Comparisons B₀ e extra H,
        cmp.incl.comp δ = δ') ∧
      DisplaySeedResult H δ' req σ := by
  classical
  have hN : 0 < 2 * p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  refine (centre_with_slots B₀ δ e a hN i δ₀ hB₀ he hδ₀ hK req extra).elim fun L hL => ?_
  refine hL.elim fun H hH => ?_
  refine hH.elim fun codes data => ?_
  refine (B₀.M.compare_top H.M e hK codes.incl codes.point δ δ₀ hB₀).elim fun alg hA => ?_
  refine hA.elim fun tower hT => ?_
  let δ' := codes.incl.comp δ
  have hd : H.M.genericPoint.comp δ' = (Ed.1 : Hall).a.toRingHom := hT.2.trans hδ₀
  have inj : Function.Injective δ' := by
    intro x y hxy
    apply Ed.1.generic
    exact (RingHom.congr_fun hd x).symm.trans
      ((congrArg H.M.genericPoint hxy).trans (RingHom.congr_fun hd y))
  have hc : ∀ x, H.M.genericPoint (H.spreadChart (MvPolynomial.C x)) = σ x := by
    refine H.spread_constants L.val.toRingHom ?_
    rw [← RingHom.comp_assoc]
    change (algebraMap K ℂ).comp _ = σ
    rw [← hK, RingHom.comp_assoc, he]
  refine ⟨L, alg, tower, H, δ', data.1, data.2.1, data.2.2.1, data.2.2.2.1,
    hT.1, inj, fun _ hx => hx.map codes.incl, ⟨codes, rfl⟩, ?_⟩
  exact display_ordered_result e H δ' req δ₀ he hδ₀ hT.1 data.2.1
    H.M.genericPoint H.M.generic_injective hc hd data.2.2.2.2

set_option maxHeartbeats 400000 in
/-- The same comparison with the full list of tower plans prescribed.
Use this form to retain the two loop systems or the selected levels
alongside the plans supplied to the common descent.

Follow `pair_requests_algebraic` through the choice of the slot origins.
Apply `TupleOrigin.common_centre_separated` once to the sum of those
origins and `extra`. Restrict its comparisons with `displayRestrict`
(the map `incl` stays fixed), then apply `exists_marked` and
`exists_deskMarked` to the slot summand. This is the joint descent
in trmark 95–119, before any translated graph is fixed. -/
theorem display_towers_for [FiniteDimensional K K₁] (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ)
    (extra : DisplayCode s → DisplayOrigin B₀ e) :
    let q := fun j => Ordinary.requests.{0, 0} (s j).plan (s j).allowed
    ∃ (L : IntermediateField K ℂ) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (H : Centre U (2 * p) K L) (δ' : Ed.1.A →+* H.ring),
      FiniteDimensional K L ∧ Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
      IsUnit ((H.chart.y i).val - 1) ∧
      H.M.e.comp δ' = (algebraMap K₁ L).comp δ₀ ∧
      Function.Injective δ' ∧ (∀ x, IsUnit (δ x) → IsUnit (δ' x)) ∧
      (∃ cmp : TupleOrigin.Comparisons B₀ e extra H,
        cmp.incl.comp δ = δ') ∧
      ∃ S : SeedSpread H σ, letI : TopologicalSpace H.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ j, Σ c, (q j c).Slot),
          let req := fun x => (q (occ x).1 (occ x).2.1).ask (occ x).2.2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x))
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : H.Fibre → (Ed.1 : Hall).Mark),
            Function.Bijective S.kind ∧ S.Marked A req carr mk diag ∧
            S.Central req carr δ' ∧ S.DeskMarked req carr δ' m := by
  classical
  intro q
  let Λ := Σ j, Σ c, (q j c).Slot
  let req : Λ → Ordinary.PairRequest Bt Ed := fun x => (q x.1 x.2.1).ask x.2.2
  exact common_display_origins B₀ δ e a i δ₀ hB₀ he hδ₀ hK req extra

set_option maxHeartbeats 400000 in
/-- Start at the first centre of `pair_requests_algebraic`. For each
code keep its ordered tower on the same centre as the lines of all
its slots, the original desk evaluation, and the separated coordinate.
The presentation and tower precede any grid, region or sampled point. -/
theorem display_towers [FiniteDimensional K K₁] (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ) :
    let q := fun j => Ordinary.requests.{0, 0} (s j).plan (s j).allowed
    ∃ (L : IntermediateField K ℂ) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (H : Centre U (2 * p) K L) (δ' : Ed.1.A →+* H.ring),
      FiniteDimensional K L ∧ Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
      IsUnit ((H.chart.y i).val - 1) ∧
      H.M.e.comp δ' = (algebraMap K₁ L).comp δ₀ ∧
      Function.Injective δ' ∧ (∀ x, IsUnit (δ x) → IsUnit (δ' x)) ∧
      DisplayTowers s B₀ δ e hz H δ' ∧
      ∃ S : SeedSpread H σ, letI : TopologicalSpace H.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ j, Σ c, (q j c).Slot),
          let req := fun x => (q (occ x).1 (occ x).2.1).ask (occ x).2.2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x))
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : H.Fibre → (Ed.1 : Hall).Mark),
            Function.Bijective S.kind ∧ S.Marked A req carr mk diag ∧
            S.Central req carr δ' ∧ S.DeskMarked req carr δ' m := by
  classical
  intro q
  obtain ⟨M, cost⟩ := (Set.finite_range (fun j => (displayAssembly s j).fee)).bddAbove
  have fee (j) : (displayAssembly s j).fee ≤ M := cost ⟨j, rfl⟩
  have hd₀ : (Ed.1 : Hall).eval (Ed.1 : Hall).zero = (e.comp B₀.M.genericPoint).comp δ := by
    rw [RingHom.comp_assoc, hB₀, hδ₀]
    exact congrArg (fun x => Sol.toRingHom x) (Ed.1 : Hall).loc_zero
  have := B₀.M.domain
  let plans : ∀ j, DisplayTower s B₀ δ e hz M j := fun j =>
    ((displayAssembly s j).tower_early σ hz δ (fee j) B₀.spreadChart_etale
      (RingHom.Etale.of_bijective (f := RingHom.id B₀.ring[X]) Function.bijective_id)
      (RingHom.comp_id _) _ hd₀).some
  obtain ⟨L, alg, tower, H, δ', fd, ne, card, sep, comp, inj, units, ⟨cmp, desk⟩, slots⟩ :=
    display_towers_for s B₀ δ e a i δ₀ hB₀ he hδ₀ hK (fun j => (plans j).origin)
  exact ⟨L, alg, tower, H, δ', fd, ne, card, sep, comp, inj, units,
    ⟨M, fee, plans, cmp, desk⟩, slots⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
