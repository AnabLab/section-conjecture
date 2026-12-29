import SectionConjecture.LogBound.TorusSelection.CentreDisplay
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
open SeedEstimates SeedEstimates.RootedSweep LegendreBlock MarkedCharts.HallFrames Transport
open Ordinary.Requests
open scoped Polynomial

variable {e : Setup l} {ε : ℝ} [Algebra K ℂ]
    {J : Type} [Finite J] (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)

/-- Ask for the actual slot, with the code and the plan both specified. -/
abbrev displayAsk
    (x : Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot) :=
  (Ordinary.requests.{0, 0} (s x.1).plan (s x.1).allowed x.2.1).ask x.2.2

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The initial evaluation and the joint centre retaining all desk tests. -/
structure StageCentres (σ : k →+* ℂ)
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

attribute [instance] StageCentres.fieldK₁ StageCentres.algK₁ StageCentres.finK₁
  StageCentres.algL StageCentres.towerL

/-- One choice of a fee bound and a display per code, descended
together on the same centre. The types of the plans and comparisons
depend on the chosen points. -/
structure DisplayDescent (C : Type*) (T : C → ℕ → Type*) (Bound : ℕ → Prop)
    (Shadow Sections : ∀ c m, T c m → Prop) (Comparison : ∀ c m, T c m → Type*)
    (Agrees : ∀ c m t, Comparison c m t → Prop) where
  centres : C
  M : ℕ
  plans : T centres M
  fee : PLift (Bound M)
  shadow : PLift (Shadow centres M plans)
  sections : PLift (Sections centres M plans)
  cmp : Comparison centres M plans
  hcmp : PLift (Agrees centres M plans cmp)

set_option maxHeartbeats 400000 in
/-- The display towers on the chosen centres with their common comparison. -/
abbrev StageTowers (σ : k →+* ℂ)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) :=
  DisplayDescent (StageCentres (U := U) (K := K) (Ed := Ed) σ n ts)
    (fun c m => ∀ j, DisplayTower s c.B₀ c.δ₀ c.e₁ c.hz.down m j)
    (fun m => ∀ j, (displayAssembly s j).fee ≤ m)
    (fun _ _ t => ∀ j, (t j).Shadowed)
    (fun _ _ t => ∀ j, (t j).HasSections)
    (fun c _ t => TupleOrigin.Comparisons c.B₀ c.e₁ (fun j => (t j).origin) c.B)
    (fun c _ _ cmp => cmp.incl.comp c.δ₀ = c.δ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The original slot spread, including desk marks and path boxes,
on a specified centre and desk evaluation. -/
structure StageSlots (σ : k →+* ℂ) (ε : ℝ) {L : IntermediateField K ℂ}
    (B : Centre U (2 * p) K L) (δ : Ed.1.A →+* B.ring) where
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

/-- A family of displays and a table for it, with the comparison
on each code. The two types are kept with the comparison so the
displayed code only needs to be specified once. -/
structure DisplayFamily where
  Frames : Type 1
  Tables : Type 1
  agrees : Frames → Tables → Prop

/-- The chosen displays and their table agree at every index. -/
def DisplayFamily.Realized (D : DisplayFamily) : Prop :=
  ∃ (G : D.Frames) (T : D.Tables), D.agrees G T

/-- Evaluate both families on the same ordered tensor presentations. -/
abbrev CodeSeed.family {L : IntermediateField K ℂ} (B : Centre U (2 * p) K L)
    (σ : k →+* ℂ) (e : Setup l) {Λ : Type} [Finite Λ]
    {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (V : ∀ j, TensorPresentation (O j) (I j)) (M : ℕ) (det : Λ → ℕ)
    (D : ∀ j, CodeSeed σ B.spreadChart (V j)) : DisplayFamily where
  Frames := ∀ j, (D j).Display e M (det j)
  Tables := (CodeSeed.base D).Tables e
  agrees F T := ∀ j, CodeSeed.TableAt (D := D) (V := V) (N₀ := fun _ => M)
      (det₀ := det) (e := e) F T j

private theorem realize_family {L : IntermediateField K ℂ} (B : Centre U (2 * p) K L)
    (σ : k →+* ℂ) (e : Setup l) {Λ : Type} [Finite Λ]
    {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (V : ∀ j, TensorPresentation (O j) (I j)) (M : ℕ) (det : Λ → ℕ)
    (D : ∀ j, CodeSeed σ B.spreadChart (V j))
    (covers : Nonempty (∀ j, (D j).Display e M (det j))) :
    (CodeSeed.family B σ e V M det D).Realized := by
  obtain ⟨G₀⟩ := covers
  have table : CodeSeed.Installs B σ e := CodeSeed.tables B σ e
  unfold CodeSeed.Installs at table
  have assigned := table (Λ := Λ) (V := V) (N₀ := fun _ => M) (det₀ := det) (D := D) G₀
  exact ⟨G₀, assigned⟩

section
variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e₁ : K₁ →+* ℂ)
    (hz : ∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)

variable {M : ℕ}
  {L : IntermediateField K ℂ} {H : Centre U (2 * p) K L}
  (plans : ∀ j, DisplayTower s B₀ δ e₁ hz M j)
  (cmp : TupleOrigin.Comparisons B₀ e₁ (fun j => (plans j).origin) H)

variable {s B₀ δ e₁ hz}

/-- Specialize the frame and table comparison before packing the centres. -/
abbrev displayFamily (e : Setup l) : DisplayFamily :=
  CodeSeed.family H σ e (displayTensor s) M (fun i => (plans i).det)
    (atDisplay plans cmp)

private theorem realize_display (e : Setup l) (present : Nonempty H.Fibre)
    (cost : ∀ j, (displayAssembly s j).fee ≤ M) (shadow : ∀ j, (plans j).Shadowed) :
    (displayFamily plans cmp e).Realized :=
  realize_family H σ e (displayTensor s) M (fun i => (plans i).det)
    (atDisplay plans cmp) (displays_at_centre plans cmp e present cost shadow)

end

/-- The slots and the composite tables are indexed by the same towers. -/
structure TableAssembly (D : Type*) (S : D → Type*) (F : D → DisplayFamily) where
  towers : D
  slots : S towers
  G₀ : (F towers).Frames
  T : (F towers).Tables
  matched : PLift ((F towers).agrees G₀ T)

/-- Form the two families from the fields of a descent before specializing
it to a chart. This only unpacks fields of an abstract record. -/
abbrev descentTables (C : Type*) (T : C → ℕ → Type*) (Bound : ℕ → Prop)
    (Shadow Sections : ∀ c m, T c m → Prop) (Comparison : ∀ c m, T c m → Type*)
    (Agrees : ∀ c m t, Comparison c m t → Prop)
    (Slots : C → Type*) (F : ∀ c m t, Comparison c m t → DisplayFamily) :=
  TableAssembly (DisplayDescent C T Bound Shadow Sections Comparison Agrees)
    (fun u => Slots u.centres)
    (fun u => F u.centres u.M u.plans u.cmp)

private theorem realize_descent {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (c : C) (m : ℕ) (t : T c m) (fee : Bound m)
    (shadow : Shadow c m t) (sections : Sections c m t)
    (cmp : Comparison c m t) (hcmp : Agrees c m t cmp) (slots : Slots c)
    (seen : (F c m t cmp).Realized) :
    Nonempty (descentTables C T Bound Shadow Sections Comparison Agrees Slots F) := by
  obtain ⟨g, u, agreed⟩ := seen
  exact ⟨⟨⟨c, m, t, ⟨fee⟩, ⟨shadow⟩, ⟨sections⟩, cmp, ⟨hcmp⟩⟩,
    slots, g, u, ⟨agreed⟩⟩⟩

set_option maxHeartbeats 400000 in
/-- The slots, the composite tables and their comparisons all belong to
the same list of towers, selected before the translated graph. -/
abbrev StageTables (σ : k →+* ℂ) (ε : ℝ)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) :=
  descentTables (StageCentres (U := U) (K := K) (Ed := Ed) σ n ts)
    (fun c m => ∀ j, DisplayTower s c.B₀ c.δ₀ c.e₁ c.hz.down m j)
    (fun m => ∀ j, (displayAssembly s j).fee ≤ m)
    (fun _ _ t => ∀ j, (t j).Shadowed)
    (fun _ _ t => ∀ j, (t j).HasSections)
    (fun c _ t => TupleOrigin.Comparisons c.B₀ c.e₁ (fun j => (t j).origin) c.B)
    (fun c _ _ cmp => cmp.incl.comp c.δ₀ = c.δ)
    (fun c => StageSlots s σ ε c.B c.δ)
    (fun _ _ t cmp => displayFamily t cmp e)

/-- A single realization of the displayed towers at this stage. -/
def HasStageTables (σ : k →+* ℂ) (ε : ℝ)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) : Prop :=
  Nonempty (StageTables (e := e) (U := U) (K := K) s σ ε n ts)

set_option maxHeartbeats 400000 in
private theorem with_descent (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A) (hts : ∀ x ∈ ts, x ≠ 0) (hε : 0 < ε)
    {P : Prop} (use : ∀
    (c : StageCentres (U := U) (K := K) (Ed := Ed) σ n ts) (M : ℕ)
    (plans : ∀ j, DisplayTower s c.B₀ c.δ₀ c.e₁ c.hz.down M j)
    (_fee : ∀ j, (displayAssembly s j).fee ≤ M)
    (_shadow : ∀ j, (plans j).Shadowed) (_sections : ∀ j, (plans j).HasSections)
    (cmp : TupleOrigin.Comparisons c.B₀ c.e₁ (fun j => (plans j).origin) c.B)
    (_hcmp : cmp.incl.comp c.δ₀ = c.δ)
    (_slots : StageSlots s σ ε c.B c.δ), P) : P := by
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
  have data := display_section_towers s B₀ δ₀ e₁ hz a₀ n δ₁ hB₀ constants point
    (IsScalarTower.algebraMap_eq K K₁ ℂ).symm
  obtain ⟨L, algL, towerL, B, δ, d⟩ := data
  have fdL := d.1
  have fibre := d.2.1
  have unit := d.2.2.2.1
  have inj' := d.2.2.2.2.2.1
  have kept := d.2.2.2.2.2.2.1
  have both := d.2.2.2.2.2.2.2
  obtain ⟨M, plans, fee, shadow, sections, cmp, hcmp⟩ := both.1
  obtain ⟨S, A, occ, carr, mk, diag, m, bij, marked, central, desk⟩ := both.2
  obtain ⟨depth, ⟨boxes⟩⟩ := S.exists_boxes hε
  let centres : StageCentres (U := U) (K := K) (Ed := Ed) σ n ts := {
    K₁ := K₁, fieldK₁ := inferInstance, algK₁ := inferInstance, finK₁ := fd
    B₀ := B₀, δ₀ := δ₀, e₁ := e₁, hz := ⟨hz⟩
    point := ⟨by rw [hB₀]; exact point⟩
    faithful := ⟨by rw [hB₀]; exact inj⟩
    L := L, algL := algL, towerL := towerL, B := B, δ := δ
    units := ⟨fun x hx => kept x (units x hx)⟩, inj := ⟨inj'⟩, fin := ⟨fdL⟩
    fibre := ⟨fibre⟩, unit := ⟨unit⟩ }
  let slots : StageSlots s σ ε B δ := {
    S := S, occ := occ, carr := carr, m := m
    marked := ⟨⟨A, mk, diag, bij, marked⟩⟩, central := ⟨central⟩, desk := ⟨desk⟩
    depth := depth, boxes := boxes }
  exact use centres M plans fee shadow sections cmp hcmp slots

set_option maxHeartbeats 400000 in
private theorem from_descent
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (ts : Finset Ed.1.A)
    (c : StageCentres (U := U) (K := K) (Ed := Ed) σ n ts) (M : ℕ)
    (plans : ∀ j, DisplayTower s c.B₀ c.δ₀ c.e₁ c.hz.down M j)
    (fee : ∀ j, (displayAssembly s j).fee ≤ M)
    (shadow : ∀ j, (plans j).Shadowed) (sections : ∀ j, (plans j).HasSections)
    (cmp : TupleOrigin.Comparisons c.B₀ c.e₁ (fun j => (plans j).origin) c.B)
    (hcmp : cmp.incl.comp c.δ₀ = c.δ)
    (slots : StageSlots s σ ε c.B c.δ) :
    HasStageTables (e := e) (U := U) (K := K) s σ ε n ts := by
  unfold HasStageTables
  unfold StageTables
  refine realize_descent c M plans fee shadow sections cmp hcmp slots ?_
  exact realize_display plans cmp e c.fibre.down fee shadow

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
    HasStageTables (e := e) (U := U) (K := K) s σ ε n ts := by
  exact with_descent s alg he a₀ n ts hts hε (from_descent (e := e) s n ts)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
