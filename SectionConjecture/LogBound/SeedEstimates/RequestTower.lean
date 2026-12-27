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
/-- Fix the loop determinant before the finite descent requests and
the chart placement. The two systems of loops are provided by the
same line, even for a repeated request or the unit expression. -/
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
  obtain ⟨hn, _, _, bright, anti, _⟩ := u.template_data cost
  obtain ⟨v, F, hF, c, hc, l, r, Q, realize⟩ :=
    u.model q.template σ hz h hf hp he y hy
  refine ⟨v, F, hF, c, hc, l.M.det.natAbs, ?_, Q, ?_⟩
  · exact Int.natAbs_ne_zero.mpr l.det
  dsimp only
  intro J inst w s hs t ht
  obtain ⟨D, loops⟩ := realize w s hs t ht
  refine ⟨D, ?_⟩
  intro T top P π a
  obtain ⟨front, back⟩ := loops a
  exact (D.line hc).named_frame a l r front back anti cost bright.1 D.zero D.large

end Requests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
