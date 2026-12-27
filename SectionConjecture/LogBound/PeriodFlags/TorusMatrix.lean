import SectionConjecture.LogBound.AbelianPanel.Columns
import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# The common Kummer boundary in the prescribed basis

All factors have the same path vector. The loop of the j-th Kummer
factor determines the j-th remaining column of the integral transport.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open PeriodLemmas.Kummer KummerPanel Matrix

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

variable {G H : Hall} {h : ℕ} {B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    (hb : CommonBoundary hz B)

include hb

/-- The path column of any Kummer factor realizes the marked boundary line. -/
theorem CommonBoundary.unit_inclusion :
    ∃ u : (Panel.tate 2 H 0).Map B, u.β = AbelianPanel.inclusion ℚ (Fin h) := by
  have ne : Nonempty (Fin h) := by
    by_contra he
    let : IsEmpty (Fin h) := not_nonempty_iff.mp he
    obtain ⟨x, hx⟩ := hb.onto (fun _ => 1)
    have ht := congrFun hx (Sum.inl ())
    simp [Matrix.mulVec, dotProduct] at ht
  obtain ⟨j⟩ := ne
  obtain ⟨f, hf, -⟩ := hb.arrow j
  refine ⟨f.comp (unitMap (hz j)), ?_⟩
  rw [Panel.Map.comp_β, hf]
  change torusColumn j * pathCol ℚ = _
  apply Matrix.ext
  rintro (⟨⟩ | i) ⟨⟩ <;>
    simp [Matrix.mul_apply, torusColumn, pathCol, AbelianPanel.inclusion]

/-- Each loop column has the inverse cyclotomic scale on the diagonal
and the negative scaled Kummer shift in the common boundary row. -/
theorem CommonBoundary.trZ_inr (r : Pass G H) (hB : (B.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t)) (i : Unit ⊕ Fin h) (j : Fin h) :
    (hB.trZ s t q).val i (.inr j) =
      if i = .inr j then ((scale 2 (r.sendLift s t q))⁻¹).val
      else if i = .inl () then
        -((scale 2 (r.sendLift s t q))⁻¹).val *
          shift 2 (y j) (z j (r.lift s)) (z j (r.lift t)) (r.sendLift s t q)
      else 0 := by
  obtain ⟨f, hf, -⟩ := hb.arrow j
  let ι := algebraMap ℤ_[2] ℚ_[2]
  let M : Matrix (Unit ⊕ Fin h) (Fin 2) ℤ_[2] :=
    Matrix.of fun k p => if k = (if p = 0 then Sum.inr j else Sum.inl ()) then 1 else 0
  let K := intTr (H := H) (y := y j) (z := z j) (r.lift s) (r.lift t) (r.sendLift s t q)
  have hM : M.map ι = f.β.map (algebraMap ℚ ℚ_[2]) := by
    rw [hf]
    apply Matrix.ext
    intro k p
    simp only [M, torusColumn, Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  have sq : (hB.trZ s t q).val * M = M * K.val := by
    have up : (hB.trZ s t q).val.map ι = ((B.pull r).tr s t q).val :=
      congrArg Units.val (hB.up_trZ s t q)
    apply Matrix.map_injective (f := ι) Subtype.val_injective
    change ((hB.trZ s t q).val * M).map ι = (M * K.val).map ι
    rw [Matrix.map_mul, Matrix.map_mul, up, hM]
    exact f.ar (r.lift s) (r.lift t) (r.sendLift s t q)
  have col : ((hB.trZ s t q).val * M) i 0 = (hB.trZ s t q).val i (.inr j) := by
    simp [Matrix.mul_apply, M, mul_ite]
  rw [← col, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have h₀ : K.val 0 0 = ((scale 2 (r.sendLift s t q))⁻¹).val := rfl
  have h₁ : K.val 1 0 = -((scale 2 (r.sendLift s t q))⁻¹).val *
      shift 2 (y j) (z j (r.lift s)) (z j (r.lift t)) (r.sendLift s t q) := rfl
  rw [h₀, h₁]
  rcases i with ⟨⟩ | i
  · simp [M]
  · by_cases hi : i = j <;> simp [M, hi]

end SectionConjecture.LogBound.PeriodFlags
