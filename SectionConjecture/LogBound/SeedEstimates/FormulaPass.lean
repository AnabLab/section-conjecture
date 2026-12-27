import SectionConjecture.LogBound.GeneratingLine.RegularLine
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Curves.Patching
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Morphisms from the ordered punctured line to the detector

Read the same rational formula on every point of the ordered chart.
Use the exact complement of its poles and of the two detector opens
to construct the two morphisms. Their equality on the auxiliary section
is an equality over the ground field, before choosing any marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial

variable {F : Type} [Field F] [Algebra F ℂ] {I : Type}
    {c v : I → F} (Q : Formula c v)

theorem analytic_coord (b : I → ℂ) (i : I) {z : ℂ} (h : aeval z Q.D ≠ 0) :
    AnalyticAt ℂ (fun w => Q.atPoint b w i) z := by
  have id : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  exact (analyticAt_const.add (id.mul analyticAt_const)).add
    (((id.pow 2).mul ((id.aeval_polynomial (Q.A i)).add
      ((id.aeval_polynomial Q.B).mul analyticAt_const))).div (id.aeval_polynomial Q.D) h)

variable {J : Hall} {C : Cage J} (k : F →+* C.W.A)
    (scalars : ∀ s : C.W.Pt, s.toRingHom.comp k = algebraMap F ℂ)
    (b : I → J.A)

/-- Horizontal coordinates of a point after pulling the base variables
to the full punctured chart. -/
def horizontal (C : Cage J) (b : I → J.A) (s : C.W.Pt) : I → ℂ :=
  fun i => C.baseHom.pt s (b i)

private def coord (hd : IsUnit (Q.D.eval₂ k C.w)) (i : I) : C.W.A :=
  let t : C.W.A := algebraMap J.A C.B (b i)
  let w : C.W.A := C.w
  t + w * k (v i) + w ^ 2 *
    ((Q.A i).eval₂ k C.w + Q.B.eval₂ k C.w * t) * ↑(hd.unit⁻¹)

include scalars in
private theorem eval_poly (s : C.W.Pt) (d : F[X]) :
    s (d.eval₂ k C.w) = aeval (s C.w) d := by
  change s.toRingHom _ = _
  rw [hom_eval₂, scalars s]
  rfl

include scalars in
private theorem coord_eq (s : C.W.Pt) (i : I) (hd : IsUnit (Q.D.eval₂ k C.w)) :
    s (Q.coord k b hd i) = Q.atPoint (horizontal C b s) (s C.w) i := by
  change s.toRingHom _ = _
  have hk (u) : s.toRingHom (k u) = algebraMap F ℂ u := DFunLike.congr_fun (scalars s) u
  have hp (d : F[X]) : s.toRingHom (d.eval₂ k C.w) = aeval (s C.w) d :=
    eval_poly k scalars s d
  simp only [coord, atPoint, map_add, map_mul, map_pow, map_units_inv, IsUnit.unit_spec,
    hp, hk, div_eq_mul_inv]
  rfl

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
    (B : BoundaryPair E ι) (le : E ≤ J.E)

include scalars le in
/-- Turn one half of the formula into an actual map on the punctured
chart. A lift through a prescribed compatible mark can be chosen later. -/
theorem arm (e : Option ι → I)
    (good : ∀ s : C.W.Pt, aeval (s C.w) Q.D ≠ 0 ∧
      Q.atPoint (horizontal C b s) (s C.w) ∘ e ∈ B.open.good) :
    ∃ f : MarkedSystems.Hom C.W B.U, ∀ s : C.W.Pt,
      B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ e := by
  have hd : IsUnit (Q.D.eval₂ k C.w) := by
    apply (Plain.unit_hall C.W _).mpr
    intro s
    rw [eval_poly k scalars]
    exact (good s).1
  let z := Q.coord k b hd ∘ e
  have hz (s : C.W.Pt) : s ∘ z = Q.atPoint (horizontal C b s) (s C.w) ∘ e :=
    funext fun i => Q.coord_eq k scalars b s (e i) hd
  have he : B.open.Defined C.W le z :=
    (B.open.defined_iff ..).mpr fun s => by rw [hz]; exact (good s).2
  refine ⟨B.open.liftHom C.W le z he, fun s => ?_⟩
  rw [← hz]
  funext i
  change s ((B.open.liftHom C.W le z he).ψ (B.open.X i)) = s (z i)
  rw [B.open.liftHom_X]

/-- Equality after restriction to the whole auxiliary section. This
compares algebraic maps and is independent of the two chosen lifts. -/
theorem agree {f g : MarkedSystems.Hom C.W B.U}
    (same : ∀ s : J.Pt, B.open.coord (g.pt (C.originHom.pt s)) =
      B.open.coord (f.pt (C.originHom.pt s))) :
    g.comp C.originHom = f.comp C.originHom := by
  apply B.open.ext_hom
  intro i
  exact Sol.eq_of_forall (algebraMap J.E ℂ) (fun s => congrFun (same s) i)

section Pair
variable {c v : Option ι ⊕ Option ι → F}
    (Q : Formula c v) (b : Option ι ⊕ Option ι → J.A)

include scalars le in
/-- Lift the two arms. Equality at the auxiliary section follows from
the prescribed diagonal value at one. No equality of markings is used. -/
theorem passes (aux : C.aux = 1) (diag : ∀ i, c (.inr i) = c (.inl i))
    (good : ∀ s : C.W.Pt, aeval (s C.w) Q.D ≠ 0 ∧
      Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inl ∈ B.open.good ∧
      Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inr ∈ B.open.good) :
    ∃ f g : Pass C.W B.U, g.toHom.comp C.originHom = f.toHom.comp C.originHom ∧
      ∀ s : C.W.Pt,
        B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inl ∧
        B.open.coord (g.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ Sum.inr := by
  obtain ⟨u,hu⟩ := Q.arm k scalars b B le Sum.inl fun s => ⟨(good s).1, (good s).2.1⟩
  obtain ⟨w,hw⟩ := Q.arm k scalars b B le Sum.inr fun s => ⟨(good s).1, (good s).2.2⟩
  obtain ⟨f,hf⟩ := u.exists_pass
  obtain ⟨g,hg⟩ := w.exists_pass
  refine ⟨f,g,?_,fun s => ?_⟩
  · rw [hg,hf]
    apply agree B
    intro s
    have e : C.originHom.pt s C.w = 1 := by
      rw [Hom.pt_apply, C.originHom_w, aux, map_one]
    rw [hw,hu,e,Q.atPoint_one]
    exact funext fun i => congrArg (algebraMap F ℂ) (diag i)
  · rw [hf,hg]
    exact ⟨hu s, hw s⟩

end Pair
end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula
