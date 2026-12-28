import SectionConjecture.LogBound.GeneratingLine.Projections
import SectionConjecture.LogBound.GeneratingLine.TupleProduct

/-!
# Projection to every occurrence in a tensor presentation

Trmark 155–174. The indices distinguish different occurrences of the
same variation. A single parameter and a single ordered complement
serve all the projections. The tuple can be empty.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial RootedSweep

variable {F : IntermediateField ℚ ℂ} (O : VariationTuple)
    {H : Hall} (C : Cage H) {c v : TupleIndex O → F}
    (P : Formula c v) (b : TupleIndex O → H.A)

/-- Both the ring and point equations use the same arm at each index.
The reverse implication of `domain` lifts loops on the product open. -/
structure TupleProjections (hF : F ≤ H.E) where
  unit : IsUnit (P.D.eval₂ (Plain.fieldHom C.W hF) C.w)
  arm : ∀ j, Pass C.W (O.U j)
  base : ∀ j, Hom H (O.B j).D
  base_eq (j i) : (base j).ψ ((O.B j).face.X i) = b ⟨j, some i⟩
  arm_eq (j i) : (arm j).ψ ((O.B j).open.X i) =
    P.coord (Plain.fieldHom C.W hF) b unit ⟨j, i⟩
  reads (x : C.W.Pt) (j) :
    (O.B j).open.coord ((arm j).pt x) =
        P.atPoint (C.baseHom.pt x ∘ b) (x C.w) ∘ (Sigma.mk j : _ → TupleIndex O)
  domain (s : H.Pt) (w : ℂ) :
    (∀ i ∈ C.holes, w ≠ s i) ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
        ∀ j, P.atPoint (s ∘ b) w ∘ (Sigma.mk j : _ → TupleIndex O) ∈ (O.B j).open.good

set_option maxHeartbeats 400000 in
/-- Lift each projection and its restriction to the zero section. -/
theorem tuple_projections (h : ∀ j, (O.t j).E ≤ F) (hF : F ≤ H.E)
    (zero : ∀ j, b ⟨j, none⟩ = 0)
    (base : ∀ s : H.Pt, MvPolynomial.aeval (s ∘ b) (tupleProduct O h) ≠ 0)
    (eq : ∀ (s : H.Pt) (w : ℂ),
      (∀ i ∈ C.holes, w ≠ s i) ↔
        w ≠ 0 ∧ aeval w P.D ≠ 0 ∧ tupleOpen O h (P.atPoint (s ∘ b) w)) :
    Nonempty (TupleProjections O C P b hF) := by
  have u := Formula.unit_of_poles C hF P fun s w hw => ((eq s w).mp hw).2.1
  simp only [tupleProduct_open] at eq
  let a := Plain.fieldHom C.W hF
  have scalars (x : C.W.Pt) : x.toRingHom.comp a = algebraMap F ℂ :=
    RingHom.ext fun _ => x.commutes _
  have chooseArm (j : O.J) : ∃ f : Pass C.W (O.U j), ∀ x : C.W.Pt,
      (O.B j).open.coord (f.pt x) =
        P.atPoint (C.baseHom.pt x ∘ b) (x C.w) ∘ (Sigma.mk j : _ → TupleIndex O) := by
    obtain ⟨f, he⟩ := P.arm (C := C) a scalars b (O.B j) ((h j).trans hF)
        (Sigma.mk j : _ → TupleIndex O) fun x => by
      have clear := (eq (C.baseHom.pt x) (x C.w)).mp (C.pt_clear x)
      exact ⟨clear.2.1, clear.2.2 j⟩
    obtain ⟨g, hg⟩ := f.exists_pass
    exact ⟨g, fun x => by rw [hg]; exact he x⟩
  choose f hf using chooseArm
  have face (j : O.J) (s : H.Pt) :
      splice (s ∘ fun i => b ⟨j, some i⟩) 0 ∈ (O.B j).good := by
    exact tupleProduct_face O h (s ∘ b)
      (fun j => (congrArg s (zero j)).trans (map_zero s.toRingHom)) (base s) j
  choose f₀ hf₀ using fun j => Formula.faceMap (O.B j) _ (face j) ((h j).trans hF)
  exact ⟨⟨u, f, f₀, hf₀,
    fun j => P.ring_coordinates (C := C) a scalars b (O.B j)
      (Sigma.mk j : _ → TupleIndex O) (f j) u (hf j),
    fun x j => hf j x, eq⟩⟩

/-- Every projection at the auxiliary section reads its own nominated centre. -/
theorem TupleProjections.at_aux {hF : F ≤ H.E} (a : TupleProjections O C P b hF)
    (aux : C.aux = 1) (hc : algebraMap F ℂ ∘ c = tupleCenter O) (s : H.Pt) (j : O.J) :
    (a.arm j).pt (C.originHom.pt s) = (O.U j).loc (O.cp j) := by
  apply (O.B j).open.injective_coord
  rw [a.reads, Hom.pt_apply, C.originHom_w, aux, map_one, P.atPoint_one, hc]
  rfl

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
