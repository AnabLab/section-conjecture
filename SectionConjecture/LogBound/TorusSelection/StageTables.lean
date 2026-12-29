import SectionConjecture.LogBound.TorusSelection.AtDisplay
import SectionConjecture.LogBound.TorusSelection.ShadowPlans
import SectionConjecture.LogBound.SeedBridge.DeskField
import SectionConjecture.LogBound.TorusSelection.CompositeJoint
import SectionConjecture.LogBound.TorusSelection.JointPlacement

/-!
# Slot and composite tables of the selected live plans

Trmark 95–119 and 153–220. The display is an input. The same slots,
ordered vertices, specializations and lifted paths serve at every
later level. Include every required nonzero desk test in the first
centre and preserve it on the second.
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


open SeedEstimates.GeneratingLine SeedEstimates.ArchSlice.Wire.ReferenceFeet
open Ordinary.Requests
open scoped Polynomial

variable {e : Setup l} {ε : ℝ} [Algebra K ℂ]
    {J : Type} [Finite J] (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)

/-- Ask for the actual slot, with the code and the plan both specified. -/
abbrev displayAsk
    (x : Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot) :=
  (Ordinary.requests.{0, 0} (s x.1).plan (s x.1).allowed x.2.1).ask x.2.2

set_option maxHeartbeats 400000 in
/-- The tables are indexed by the plans, the separated axis and the
actual finite list of desk tests. -/
structure StageTables (σ : k →+* ℂ) (ε : ℝ)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) where
  /-- The field of the common generic point. -/
  K₁ : Type
  [fieldK₁ : Field K₁]
  [algK₁ : Algebra K K₁]
  [finK₁ : FiniteDimensional K K₁]
  /-- The centre of the common generic point. -/
  B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁)
  /-- Its desk evaluation. -/
  δ₀ : Ed.1.A →+* B₀.ring
  /-- The complex embedding of `K₁`. -/
  e₁ : K₁ →+* ℂ
  /-- It extends `σ` at the generic point. -/
  hz : PLift (∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)
  /-- The initial desk point is the given evaluation in the chosen generic field. -/
  point : PLift (e₁.comp (B₀.M.genericPoint.comp δ₀) = (Ed.1 : Hall).a.toRingHom)
  /-- The initial desk point is injective before the common descent. -/
  faithful : PLift (Function.Injective (B₀.M.genericPoint.comp δ₀))
  /-- The field of the centre of the descent. -/
  L : IntermediateField K ℂ
  [algL : Algebra K₁ L]
  [towerL : IsScalarTower K K₁ L]
  /-- The centre of the descent. -/
  B : Centre U (2 * p) K L
  /-- Its desk evaluation. -/
  δ : Ed.1.A →+* B.ring
  /-- Tests on the refined desk remain units on the joint centre. -/
  units : PLift (∀ x ∈ ts, IsUnit (δ x))
  /-- The refined desk embeds in this centre. -/
  inj : PLift (Function.Injective δ)
  /-- The centre is finite over the chosen generic field. -/
  fin : PLift (FiniteDimensional K L)
  /-- A point in the fibre of the centre. -/
  fibre : PLift (Nonempty B.Fibre)
  /-- The coordinate `n` minus one is a unit on the centre. -/
  unit : PLift (IsUnit ((B.chart.y n).val - 1))
  /-- The bound of the fees. -/
  M : ℕ
  /-- The display towers of the codes of `s`. -/
  plans : ∀ j, DisplayTower s B₀ δ₀ e₁ hz.down M j
  /-- The fees are bounded by `M`. -/
  fee : PLift (∀ j, (displayAssembly s j).fee ≤ M)
  /-- The towers are shadowed. -/
  shadow : PLift (∀ j, (plans j).Shadowed)
  /-- The towers keep their sections. -/
  sections : PLift (∀ j, (plans j).HasSections)
  /-- The comparison of the towers with the centre. -/
  cmp : TupleOrigin.Comparisons B₀ e₁ (fun j => (plans j).origin) B
  /-- It is the desk evaluation on the desk. -/
  hcmp : PLift (cmp.incl.comp δ₀ = δ)
  /-- The seed spread of the slots. -/
  S : SeedSpread B σ
  /-- The returns of the spread are the slots of the requests of `s`. -/
  occ : S.Λ ≃ Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot
  /-- Each seed carries the paired system of the request of its return. -/
  carr : ∀ x, S.Carrying (S.kind x) (displayAsk s (occ x))
  /-- The desk marks of the fibre points. -/
  m : B.Fibre → (Ed.1 : Hall).Mark
  /-- The actual paths and markings of the seeds (`SeedSpread.Marked`). -/
  marked : PLift (letI : TopologicalSpace B.Fibre := ⊥
    ∃ (A : S.Actual) (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
      (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j)
        (displayAsk s (occ x)).Y.V (carr x).left (carr x).right),
      Function.Bijective S.kind ∧ S.Marked A (fun x => displayAsk s (occ x)) carr mk diag)
  /-- The central comparison with the requests (`SeedSpread.Central`). -/
  central : PLift (S.Central (fun x => displayAsk s (occ x)) carr δ)
  /-- The desk marks (`SeedBase.DeskMarked`). -/
  desk : PLift (S.DeskMarked (fun x => displayAsk s (occ x)) carr δ m)
  /-- The depths of the slot seeds. -/
  depth : S.Seed → ℕ
  /-- Their path boxes. -/
  boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)
  /-- The displays of the codes on the centre (`displays_at_centre`). -/
  G₀ : ∀ j, (atDisplay plans cmp j).Display e M (plans j).det
  /-- The tables of the composites. -/
  T : (CodeSeed.base (atDisplay plans cmp)).Tables e
  /-- The actual names, one ordered vertex map for all windows and the
  reading on every cover, as returned by `CodeSeed.tables`. -/
  matched : PLift (∀ t, CodeSeed.TableAt G₀ T t)

attribute [instance] StageTables.fieldK₁ StageTables.algK₁ StageTables.finK₁
  StageTables.algL StageTables.towerL

set_option maxHeartbeats 400000 in
/-- First choose the generic evaluation, then all displayed origins and
the slot origins in one descent. Keep the displayed frame for every
window of the final menu. -/
theorem stage_tables (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) (hts : ∀ x ∈ ts, x ≠ 0) (hε : 0 < ε) :
    Nonempty (StageTables (e := e) (U := U) (K := K) s σ ε n ts) := by
  classical
  obtain ⟨K₁, fd, δ₁, point, inj⟩ := SeedBridge.finite_desk_evaluation Ed.1 alg
  let e₁ := algebraMap K₁ ℂ
  have constants : (algebraMap K₁ ℂ).comp ((algebraMap K K₁).comp
      ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ := by
    rw [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K K₁ ℂ]
    exact he
  have hN : 0 < 2 * p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  have hn (x) (hx : x ∈ ts) : δ₁ x ≠ 0 :=
    fun hz => hts x hx (inj (hz.trans (map_zero δ₁).symm))
  obtain ⟨B₀, δ₀, hB₀, units⟩ := Centre.exists_generic_eval_top a₀ hN K δ₁ ts hn
  have hz : ∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x :=
    B₀.spread_constants (e₁.comp (⊤ : IntermediateField K K₁).val.toRingHom)
      (top_constants e₁ constants)
  obtain ⟨L, algL, towerL, B, δ, fdL, fibre, _, unit, _, inj', kept,
      ⟨M, plans, fee, shadow, sections, cmp, hcmp⟩, S, A, occ, carr, mk, diag, m,
      bij, marked, central, desk⟩ :=
    display_section_towers s B₀ δ₀ e₁ hz a₀ n δ₁ hB₀ constants point
      (IsScalarTower.algebraMap_eq K K₁ ℂ).symm
  obtain ⟨depth, ⟨boxes⟩⟩ := S.exists_boxes hε
  obtain ⟨G₀⟩ := displays_at_centre plans cmp e fibre fee shadow
  obtain ⟨T, hT⟩ := CodeSeed.tables B σ e G₀
  refine ⟨{
    K₁ := K₁, fieldK₁ := inferInstance, algK₁ := inferInstance, finK₁ := fd
    B₀ := B₀, δ₀ := δ₀, e₁ := e₁, hz := ⟨hz⟩
    point := ⟨by rw [hB₀]; exact point⟩
    faithful := ⟨by rw [hB₀]; exact inj⟩
    L := L, algL := algL, towerL := towerL, B := B, δ := δ
    units := ⟨fun x hx => kept x (units x hx)⟩, inj := ⟨inj'⟩, fin := ⟨fdL⟩
    fibre := ⟨fibre⟩, unit := ⟨unit⟩
    M := M, plans := plans, fee := ⟨fee⟩, shadow := ⟨shadow⟩, sections := ⟨sections⟩
    cmp := cmp, hcmp := ⟨hcmp⟩, S := S, occ := occ, carr := carr, m := m
    marked := ⟨?_⟩, central := ⟨central⟩, desk := ⟨desk⟩
    depth := depth, boxes := boxes, G₀ := G₀, T := T, matched := ⟨hT⟩ }⟩
  exact ⟨A, mk, diag, bij, marked⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
