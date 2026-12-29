import SectionConjecture.LogBound.SeedEstimates.RequestLine
import SectionConjecture.LogBound.SeedEstimates.RequestFrame
import SectionConjecture.LogBound.SeedEstimates.NamedFrame

/-!
# A single tower on the line of the requested expression

Trmark 155–220. The presentation on the reference line, its two sets of
loops and its affine equations precede all choices of levels and marks.
The same determinant and column bound work on every placement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

/-- The line in the descent is used unchanged for both families of loops. -/
private theorem frame_on_line {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {m n : ℕ}
    {V : TensorPresentation O I} (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (l : ColumnLoops V m) (r : ColumnLoops V.dual m)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : m ≤ n) (bright : V.CenteredVariation m)
    (loops : ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → d.hall.Pt}
      (a : Placement (H := d.hall) d.M.line P (fun t => (π t).toRingHom)),
      RootedSweep.Realizes (placed a) d.legs.arm l.path ∧
        RootedSweep.Realizes (placed a) d.legs.arm r.path)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → d.hall.Pt}
    (a : Placement (H := d.hall) d.M.line P (fun t => (π t).toRingHom)) :
    Nonempty (NamedFrame V d.legs.arm a n l.M.det.natAbs (n.factorial * (n + 1) ^ n)) :=
  (d.line hc).named_frame a l r (loops a).1 (loops a).2 anti cost bright d.zero d.large

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (u : Assembly q a)
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing L] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* L)

local notation "A₀" => u.atArcs q.template
local notation "O₀" => GradePresentation.O (u.atArcs q.template)
local notation "V₀" => GradePresentation.V (u.atArcs q.template)
local notation "Y₀" => fun ℓ p' => u.atArcs (q.arcsAt ℓ p')

set_option maxHeartbeats 400000 in
/-- The order and determinant precede the choice of the common base.
We can include finite requests on all three rings in the descent. -/
structure TowerPlan (M₀ : ℕ) where
  eqs : GradePresentation.Equations (E := E) (A₀) (Y₀)
  F : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ F
  c : TupleIndex (O₀) → F
  centre : algebraMap F ℂ ∘ c = tupleCenter (O₀)
  det : ℕ
  nz : det ≠ 0
  formula : Formula c (tupleJet (O₀) F)
  origin : TupleOrigin f p e z₀
  descend :
    let b := fun j => h ∘ eqs.base j
    let m := fun j => h ∘ eqs.slope j
    ∀ (H : origin.Lift) {J : Type} [Finite J] (w : J → L)
      (s : Set L), s.Finite → ∀ t : Set R, t.Finite → ∀ extra : Set H.B, extra.Finite →
      ∃ A : TupleAt (O₀) σ hz w (tupleBase (O₀) p b m)
        (tupleCoeffs (O₀) b m ∪ s) t formula origin H extra,
      let D := A.tuple
      ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
        (place : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
        Nonempty (NamedFrame (V₀) D.legs.arm place M₀ det (M₀.factorial * (M₀ + 1) ^ M₀))

set_option maxHeartbeats 400000 in
/-- Fix the loop determinant before the finite descent requests and
the chart placement. The two systems of loops are provided by the
same line, even for a repeated request or the unit expression. -/
theorem Assembly.tower_for_equations
    (v : GradePresentation.Equations (E := E) (A₀) (Y₀)) {M₀ : ℕ} (cost : u.fee ≤ M₀)
    (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ plan : TowerPlan (p := p) (e := e) u σ hz h M₀, plan.eqs = v := by
  obtain ⟨hn, _, _, bright, anti, _⟩ := u.template_data cost
  obtain ⟨F, hF, c, hc, l, r, Q, o, realize⟩ :=
    tuple_model_early (V₀) σ hz (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j)
      bright.1 bright.2 hf hp he (by have hy₀ := v.good y; rwa [hy] at hy₀)
  refine ⟨⟨v, F, hF, c, hc, l.M.det.natAbs, ?_, Q, o, ?_⟩, rfl⟩
  · exact Int.natAbs_ne_zero.mpr l.det
  dsimp only
  intro H J inst w s hs t ht extra hextra
  obtain ⟨A, loops⟩ := realize H w s hs t ht extra hextra
  exact ⟨A, fun a => frame_on_line A.tuple hc l r anti cost bright.1 loops a⟩

/-- Use any available chart when the sections need not be prescribed. -/
theorem Assembly.tower_early {M₀ : ℕ} (cost : u.fee ≤ M₀)
    (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    Nonempty (TowerPlan (p := p) (e := e) u σ hz h M₀) := by
  obtain ⟨v⟩ := u.chart q.template
  obtain ⟨plan, _⟩ := u.tower_for_equations σ hz h v cost hf hp he y hy
  exact ⟨plan⟩

set_option maxHeartbeats 400000 in
/-- Use the same tower on the original ordered base. -/
theorem Assembly.tower {M₀ : ℕ} (cost : u.fee ≤ M₀)
    (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ (v : GradePresentation.Equations (E := E) (A₀) (Y₀))
      (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
      (c : TupleIndex (O₀) → F) (_ : algebraMap F ℂ ∘ c = tupleCenter (O₀))
      (det : ℕ) (_ : det ≠ 0)
      (Q : Formula c (tupleJet (O₀) F)),
      let b := fun j => h ∘ v.base j
      let m := fun j => h ∘ v.slope j
      ∀ {J : Type} [Finite J] (w : J → L) (s : Set L) (_ : s.Finite) (t : Set R) (_ : t.Finite),
      ∃ D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p b m)
        (tupleCoeffs (O₀) b m ∪ s) t Q,
        ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
          (place : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
          Nonempty (NamedFrame (V₀) D.legs.arm place M₀ det (M₀.factorial * (M₀ + 1) ^ M₀)) := by
  obtain ⟨⟨v, F, hF, c, hc, det, nd, Q, o, pick⟩⟩ := u.tower_early σ hz h cost hf hp he y hy
  refine ⟨v, F, hF, c, hc, det, nd, Q, ?_⟩
  dsimp only
  intro J _ w s hs t ht
  obtain ⟨A, tower⟩ := pick o.base w s hs t ht ∅ Set.finite_empty
  exact ⟨A.tuple, tower⟩

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
