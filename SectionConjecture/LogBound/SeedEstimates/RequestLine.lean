import SectionConjecture.LogBound.SeedEstimates.RequestArcs
import SectionConjecture.LogBound.GeneratingLine.TupleModel

/-!
# A single ordered line chosen for the whole requested expression

Trmark 155–220. Start from a marked point of the common desk.
The base and slope functions for each occurrence, the column
loops and the formula precede the descent, displacement and return.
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

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (u : Assembly q a) (x : q.Arcs)
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing L] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* L)

local notation "A₀" => u.atArcs x
local notation "O₀" => GradePresentation.O (u.atArcs x)
local notation "V₀" => GradePresentation.V (u.atArcs x)
local notation "Y₀" => fun ℓ p' => u.atArcs (q.arcsAt ℓ p')

set_option maxHeartbeats 400000 in
/-- Choose one algebraic model prepared for all the angular hits of
the requested composite. The returned equations use the original desk. -/
theorem Assembly.model_early (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ (v : GradePresentation.Equations (E := E) (A₀) (Y₀))
      (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
      (c : TupleIndex (O₀) → F) (_ : algebraMap F ℂ ∘ c = tupleCenter (O₀))
      (l : ColumnLoops (V₀) u.fee) (r : ColumnLoops (V₀).dual u.fee)
      (Q : Formula c (tupleJet (O₀) F)),
      let b := fun j => h ∘ v.base j
      let m := fun j => h ∘ v.slope j
      ∃ o : TupleOrigin f p e z₀, ∀ (H : o.Lift) {J : Type} [Finite J] (w : J → L)
        (s : Set L), s.Finite → ∀ t : Set R, t.Finite → ∀ extra : Set H.B, extra.Finite →
        ∃ A : TupleAt (O₀) σ hz w (tupleBase (O₀) p b m)
          (tupleCoeffs (O₀) b m ∪ s) t Q o H extra,
        let D := A.tuple
        ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
          (u : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
          RootedSweep.Realizes (placed u) D.legs.arm l.path ∧
            RootedSweep.Realizes (placed u) D.legs.arm r.path := by
  obtain ⟨v⟩ := u.chart x
  refine ⟨v, tuple_model_early (V₀) σ hz (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j)
    (u.bright_at x).1 (u.bright_at x).2 hf hp he ?_⟩
  have good := v.good y
  rw [hy] at good
  exact good

set_option maxHeartbeats 400000 in
/-- Apply the chosen formula on the initial horizontal lift. -/
theorem Assembly.model (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ (v : GradePresentation.Equations (E := E) (A₀) (Y₀))
      (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
      (c : TupleIndex (O₀) → F) (_ : algebraMap F ℂ ∘ c = tupleCenter (O₀))
      (l : ColumnLoops (V₀) u.fee) (r : ColumnLoops (V₀).dual u.fee)
      (Q : Formula c (tupleJet (O₀) F)),
      let b := fun j => h ∘ v.base j
      let m := fun j => h ∘ v.slope j
      ∀ {J : Type} [Finite J] (w : J → L) (s : Set L) (_ : s.Finite) (t : Set R) (_ : t.Finite),
      ∃ D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p b m)
        (tupleCoeffs (O₀) b m ∪ s) t Q,
        ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
          (u : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
          RootedSweep.Realizes (placed u) D.legs.arm l.path ∧
            RootedSweep.Realizes (placed u) D.legs.arm r.path := by
  obtain ⟨v, F, hF, c, hc, l, r, Q, o, pick⟩ := u.model_early x σ hz h hf hp he y hy
  refine ⟨v, F, hF, c, hc, l, r, Q, ?_⟩
  dsimp only
  intro J _ w s hs t ht
  obtain ⟨A, both⟩ := pick o.base w s hs t ht ∅ Set.finite_empty
  exact ⟨A.tuple, both⟩

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
