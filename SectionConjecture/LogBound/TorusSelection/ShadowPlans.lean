import SectionConjecture.LogBound.TorusSelection.DisplayTowers
import SectionConjecture.LogBound.SeedEstimates.SectionShadow

/-!
# Shadowed towers of the displayed equations

Trmark 95–119 and 155–220. Select one ordered presentation of every
code before the common descent. The comparison for the actual list
is the restriction of that descent to those prescribed origins.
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
set_option maxHeartbeats 400000 in
/-- Retain the sections, arithmetic turns and systems of loops at the desk selected by the common
generic point. The list is finite before any extra origins are chosen.
Use `display_towers_for` with the origins of these very plans. -/
theorem display_section_plans
    (hd : (e.comp B₀.M.genericPoint).comp δ = (Ed.1 : Hall).a.toRingHom) :
    ∃ (M : ℕ) (plans : ∀ j, DisplayTower s B₀ δ e hz M j),
      (∀ j, (displayAssembly s j).fee ≤ M) ∧ (∀ j, (plans j).Shadowed) ∧
        ∀ j, (plans j).HasSections := by
  classical
  obtain ⟨M, cost⟩ := (Set.finite_range (fun j => (displayAssembly s j).fee)).bddAbove
  have fee (j) : (displayAssembly s j).fee ≤ M := cost ⟨j, rfl⟩
  have hd₀ : (Ed.1 : Hall).eval (Ed.1 : Hall).zero = (e.comp B₀.M.genericPoint).comp δ := by
    rw [hd]
    exact congrArg (fun x => Sol.toRingHom x) (Ed.1 : Hall).loc_zero
  have := B₀.M.domain
  have pick (j : DisplayCode s) : ∃ t : DisplayTower s B₀ δ e hz M j,
      t.Shadowed ∧ t.HasSections :=
    (displayAssembly s j).section_shadow σ hz δ (fee j)
      B₀.spreadChart_etale
      (RingHom.Etale.of_bijective (f := RingHom.id B₀.ring[X]) Function.bijective_id)
      (RingHom.comp_id _) _ hd₀
  exact ⟨M, fun j => (pick j).choose, fee, fun j => (pick j).choose_spec.1,
    fun j => (pick j).choose_spec.2⟩

set_option maxHeartbeats 400000 in
/-- Retain the systems of loops at the desk selected by the common
generic point. The list is finite before any extra origins are chosen.
Use `display_towers_for` with the origins of these very plans. -/
theorem display_shadow_plans
    (hd : (e.comp B₀.M.genericPoint).comp δ = (Ed.1 : Hall).a.toRingHom) :
    ∃ (M : ℕ) (plans : ∀ j, DisplayTower s B₀ δ e hz M j),
      (∀ j, (displayAssembly s j).fee ≤ M) ∧ ∀ j, (plans j).Shadowed := by
  obtain ⟨M, plans, fee, shadow, _⟩ := display_section_plans s B₀ δ e hz hd
  exact ⟨M, plans, fee, shadow⟩

variable [Algebra K ℂ]

set_option maxHeartbeats 400000 in
/-- One descent for the displayed towers and all their slots (trmark 95–119 and 155–220).
The comparison uses the origins of the plans that retain the sections and both loop systems.
The desk map on the final centre is also the one used to mark the slots. -/
def SectionTowerDescent
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (δ₀ : Ed.1.A →+* K₁) : Prop :=
    let q := fun j => Ordinary.requests.{0, 0} (s j).plan (s j).allowed
    ∃ (L : IntermediateField K ℂ) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (H : Centre U (2 * p) K L) (δ' : Ed.1.A →+* H.ring),
      FiniteDimensional K L ∧ Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
      IsUnit ((H.chart.y i).val - 1) ∧
      H.M.e.comp δ' = (algebraMap K₁ L).comp δ₀ ∧
      Function.Injective δ' ∧ (∀ x, IsUnit (δ x) → IsUnit (δ' x)) ∧
      (∃ (M : ℕ) (plans : ∀ j, DisplayTower s B₀ δ e hz M j),
        (∀ j, (displayAssembly s j).fee ≤ M) ∧
        (∀ j, (plans j).Shadowed) ∧ (∀ j, (plans j).HasSections) ∧
        ∃ cmp : TupleOrigin.Comparisons B₀ e (fun j => (plans j).origin) H,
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
            S.Central req carr δ' ∧ S.DeskMarked req carr δ' m

set_option maxHeartbeats 400000 in
/-- Use the prescribed equations of the marked sections on the same
centre as all the individual slot seeds. The comparison identifies
the desk map on which the turn and the face are both read. -/
theorem display_section_towers [FiniteDimensional K K₁] (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (δ₀ : Ed.1.A →+* K₁) (hB₀ : B₀.M.genericPoint.comp δ = δ₀)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ) :
    SectionTowerDescent s B₀ δ e hz i δ₀ := by
  classical
  unfold SectionTowerDescent
  intro q
  have hd : (e.comp B₀.M.genericPoint).comp δ = (Ed.1 : Hall).a.toRingHom := by
    rw [RingHom.comp_assoc, hB₀, hδ₀]
  have data := display_section_plans s B₀ δ e hz hd
  let M := data.choose
  let plans := data.choose_spec.choose
  have descent := display_towers_for s B₀ δ e a i δ₀ hB₀ he hδ₀ hK
    (fun j => (plans j).origin)
  refine descent.imp fun L hL => ?_
  refine hL.imp fun alg halg => ?_
  refine halg.imp fun tower ht => ?_
  refine ht.imp fun H hH => ?_
  refine hH.imp fun δ' h => ?_
  exact h.imp_right fun h₁ => h₁.imp_right fun h₂ =>
    h₂.imp_right fun h₃ => h₃.imp_right fun h₄ =>
    h₄.imp_right fun h₅ => h₅.imp_right fun h₆ =>
    h₆.imp_right fun h₇ => h₇.imp_left fun cmp =>
      ⟨M, plans, data.choose_spec.choose_spec.1, data.choose_spec.choose_spec.2.1,
        data.choose_spec.choose_spec.2.2, cmp⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
