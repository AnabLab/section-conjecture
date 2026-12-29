import SectionConjecture.LogBound.TorusSelection.DeskFacts

/-!
# The chosen marked desk

The same descent keeps the gate test invertible and preserves the
evaluation at the common point. Each slot mark is over the ground field.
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
open SeedEstimates SeedEstimates.RootedSweep LegendreBlock MarkedCharts.HallFrames Transport
open Ordinary.Requests
open scoped Polynomial

variable {e : Setup l} {ε : ℝ} [Algebra K ℂ]
    {J : Type} [Finite J] (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

private def readSlots {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (a : descentTables C T Bound Shadow Sections Comparison Agrees Slots F)
    {X : Type*}
    (get : ∀ c m t (cmp : Comparison c m t), Agrees c m t cmp → Slots c → X) : X :=
  get _ _ _ a.towers.cmp a.towers.hcmp.down a.slots

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Keep the refined centre and marks together with their evaluation, without
the simultaneous tensor presentations used in the construction. -/
structure MarkedDesk
    (E : Desk Kd) (σ : k →+* ℂ) (x : E.A) where
  L : IntermediateField K ℂ
  B : Centre U (2 * p) K L
  δ : E.A →+* B.ring
  marks : B.Fibre → E.Mark
  facts : PLift (DeskFacts (B := B) E σ x δ marks)
  occupied : PLift (Nonempty B.Fibre)

section

variable {E : Desk Kd} {x : E.A} (v : MarkedDesk (U := U) (K := K) E σ x)
    (Q : ∀ {L' : IntermediateField K ℂ} (B : Centre U (2 * p) K L'),
       (E.A →+* B.ring) → (B.Fibre → E.Mark) → Prop)

/-- A predicate of the marked centre selected by the table. -/
def MarkedDesk.AtCentre : Prop := Q v.B v.δ v.marks

omit [Tangent.Current] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] in
/-- Use a statement about all marked centres on the selected one. -/
theorem MarkedDesk.at_centre
    (keep : ∀ {L' : IntermediateField K ℂ} (B : Centre U (2 * p) K L') δ m,
       DeskFacts (B := B) E σ x δ m → Nonempty B.Fibre → Q B δ m) :
    v.AtCentre Q :=
  keep v.B v.δ v.marks v.facts.down v.occupied.down

end

variable {x : Ed.1.A}

set_option maxHeartbeats 400000 in
private def StageCentres.markedDesk
    (c : StageCentres (U := U) (K := K) (Ed := Ed) σ n {x})
    (incl : c.B₀.ring →+* c.B.ring)
    (point : c.B.M.genericPoint.comp incl = c.e₁.comp c.B₀.M.genericPoint)
    (hcmp : incl.comp c.δ₀ = c.δ) (slots : StageSlots s σ ε c.B c.δ) :
    MarkedDesk (U := U) (K := K) Ed.1 σ x :=
  ⟨c.L, c.B, c.δ, slots.m, ⟨StageCentres.facts s c incl point hcmp slots⟩, c.fibre⟩

set_option maxHeartbeats 400000 in
/-- Read the marks of the actual slots on the centre selected by the descent. -/
def deskAtSlots (u : StageTables (e := e) (U := U) (K := K) s σ ε n {x}) :
    MarkedDesk (U := U) (K := K) Ed.1 σ x :=
  readSlots u (fun c _ _ cmp hcmp slots =>
    StageCentres.markedDesk s c cmp.incl cmp.point hcmp slots)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
