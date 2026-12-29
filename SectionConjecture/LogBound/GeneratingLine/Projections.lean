import SectionConjecture.LogBound.SeedEstimates.FormulaPass
import SectionConjecture.LogBound.GeneratingLine.BoundaryProduct
import SectionConjecture.LogBound.GeneratingLine.GroundEquation

/-!
# The two projections of the ordered line

Both morphisms are defined by one formula on the same punctured family.
Record their values in the coordinate ring for transport, and on all
complex points for the comparison with the prescribed generating paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial

variable {E F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] (B : BoundaryPair E ι) (h : E ≤ F)
    {H : Hall} (C : Cage H) {c v : Option ι ⊕ Option ι → F}
    (P : Formula c v) (b : Option ι ⊕ Option ι → H.A)

local notation "l" => (Sum.inl (none : Option ι) : Option ι ⊕ Option ι)
local notation "r" => (Sum.inr (none : Option ι) : Option ι ⊕ Option ι)

omit [FiniteDimensional ℚ E] [Fintype ι] in
theorem paired_open (y : Option ι ⊕ Option ι → ℂ) :
    chartOpen l r (boundaryProduct B h) y ↔
      y ∘ Sum.inl ∈ B.open.good ∧ y ∘ Sum.inr ∈ B.open.good := by
  rw [← boundaryProduct_open B h y, chartOpen]
  exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩

/-- Two actual morphisms on the family. The reverse implication of
`domain` lets a prescribed path lift whenever it avoids the poles and
both its projections are in the required opens. -/
structure Projections (hF : F ≤ H.E) where
  unit : IsUnit (P.D.eval₂ (Plain.fieldHom C.W hF) C.w)
  left : Pass C.W B.U
  right : Pass C.W B.U
  agree : right.toHom.comp C.originHom = left.toHom.comp C.originHom
  baseLeft : Hom H B.D
  baseRight : Hom H B.D
  baseLeft_eq (i) : baseLeft.ψ (B.face.X i) = b (.inl (some i))
  baseRight_eq (i) : baseRight.ψ (B.face.X i) = b (.inr (some i))
  left_eq (i) : left.ψ (B.open.X i) =
    P.coord (Plain.fieldHom C.W hF) b unit (.inl i)
  right_eq (i) : right.ψ (B.open.X i) =
    P.coord (Plain.fieldHom C.W hF) b unit (.inr i)
  reads (x : C.W.Pt) :
    B.open.coord (left.pt x) = P.atPoint (C.baseHom.pt x ∘ b) (x C.w) ∘ Sum.inl ∧
    B.open.coord (right.pt x) = P.atPoint (C.baseHom.pt x ∘ b) (x C.w) ∘ Sum.inr
  domain (s : H.Pt) (w : ℂ) :
    (∀ i ∈ C.holes, w ≠ s i) ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
      P.atPoint (s ∘ b) w ∘ Sum.inl ∈ B.open.good ∧
      P.atPoint (s ∘ b) w ∘ Sum.inr ∈ B.open.good

omit [FiniteDimensional ℚ E] [Fintype ι] in
/-- When all poles are deleted, the denominator is invertible on the whole chart. -/
theorem Formula.unit_of_poles {H : Hall} (C : Cage H) (hF : F ≤ H.E)
    {c v : ι → F} (P : Formula c v)
    (poles : ∀ (s : H.Pt) (w : ℂ), (∀ a ∈ C.holes, w ≠ s a) → Polynomial.aeval w P.D ≠ 0) :
    IsUnit (P.D.eval₂ (Plain.fieldHom C.W hF) C.w) := by
  apply (Plain.unit_hall C.W _).mpr
  intro x
  have hx : x.toRingHom.comp (Plain.fieldHom C.W hF) = algebraMap F ℂ :=
    RingHom.ext fun _ => x.commutes _
  change x.toRingHom _ ≠ 0
  rw [Polynomial.hom_eval₂, hx]
  exact poles (C.baseHom.pt x) (x C.w) (C.pt_clear x)

set_option maxHeartbeats 400000 in
/-- Apply the exact fibre equation, before choosing any marks or endpoints. -/
theorem projections (hF : F ≤ H.E) (aux : C.aux = 1)
    (bl : b l = 0) (br : b r = 0)
    (base : ∀ s : H.Pt, MvPolynomial.aeval (s ∘ b) (boundaryProduct B h) ≠ 0)
    (diag : ∀ i, c (.inr i) = c (.inl i)) (eq : ∀ (s : H.Pt) (w : ℂ),
    (∀ i ∈ C.holes, w ≠ s i) ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧ chartOpen l r (boundaryProduct B h) (P.atPoint (s ∘ b) w)) :
    Nonempty (Projections B C P b hF) := by
  have u := Formula.unit_of_poles C hF P fun s w hw => ((eq s w).mp hw).2.1
  simp only [paired_open] at eq
  let a := Plain.fieldHom C.W hF
  have scalars (x : C.W.Pt) : x.toRingHom.comp a = algebraMap F ℂ :=
    RingHom.ext fun _ => x.commutes _
  obtain ⟨f, g, agree, he⟩ := Formula.passes (C := C) (Q := P) (b := b) a scalars B (h.trans hF) aux diag
    (fun x => ((eq _ _).mp (C.pt_clear x)).2)
  have hl (s : H.Pt) :
      splice (s ∘ fun i => b (.inl (some i))) 0 ∈ B.good := by
    have heq : splice (s ∘ fun i => b (.inl (some i))) 0 = (s ∘ b) ∘ Sum.inl := by
      funext i
      cases i
      · exact ((congrArg s bl).trans (map_zero s.toRingHom)).symm
      · rfl
    rw [heq]
    exact (mul_ne_zero_iff.mp ((boundaryProduct_eval B h _).symm.trans_ne (base s))).1
  have hr (s : H.Pt) :
      splice (s ∘ fun i => b (.inr (some i))) 0 ∈ B.good := by
    have heq : splice (s ∘ fun i => b (.inr (some i))) 0 = (s ∘ b) ∘ Sum.inr := by
      funext i
      cases i
      · exact ((congrArg s br).trans (map_zero s.toRingHom)).symm
      · rfl
    rw [heq]
    exact (mul_ne_zero_iff.mp ((boundaryProduct_eval B h _).symm.trans_ne (base s))).2
  obtain ⟨f₀, hf₀⟩ := Formula.faceMap B _ hl (h.trans hF)
  obtain ⟨g₀, hg₀⟩ := Formula.faceMap B _ hr (h.trans hF)
  exact ⟨⟨u, f, g, agree, f₀, g₀, hf₀, hg₀,
    P.ring_coordinates a scalars b B Sum.inl f u (fun x => (he x).1),
    P.ring_coordinates a scalars b B Sum.inr g u (fun x => (he x).2), he, eq⟩⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
