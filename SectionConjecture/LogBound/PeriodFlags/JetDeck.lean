import SectionConjecture.LogBound.PeriodFlags.PolynomialShift
import SectionConjecture.LogBound.PeriodFlags.JetDormant
import SectionConjecture.LogBound.PeriodFlags.TiltCold
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# One abelian deck change in both tilted jet tapes

The copied Kummer block keeps the original determination. Only the
abelian quotient changes, by one fixed integral matrix on a sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags Matrix
open OAI.AlgebraicGeometry.ZilberPink Availability
open FlagInterpolation (push push_mul)
open JointPlan.Centres (Coeff)

variable {H G : Hall} {h d R : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}

/-- The signed multiplication matrices are unchanged on a new determination. -/
theorem PolynomialPower.on_pass (pow : PolynomialPower A d U) (f : Pass G H) :
    PolynomialPower (A.pull f) d (U.pull f) := by
  induction pow with
  | zero => rw [Panel.pull_powers]; exact .zero
  | @succ m P Q prev u epi betti dr ih =>
    refine .succ ih (u.pull f) ((Panel.Map.pull_epi u f).mpr epi) betti ?_
    rw [Panel.Map.pull_dR, dr, Matrix.map_map, ← RingHom.coe_comp,
      Subsingleton.elim (f.ψ.comp (algebraMap ℚ H.A)) (algebraMap ℚ G.A)]

private theorem push_test {I : Type} [Fintype I] [DecidableEq I] (B : GL I ℂ)
    {F T : FlagInterpolation.Tape ℂ I} (test : ∀ k x, B.val *ᵥ x ∈ T k ↔ x ∈ F k) :
    push B.val F = T := by
  funext k
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (test k x).mpr hx
  · intro x hx
    refine ⟨B⁻¹.val *ᵥ x, (test k _).mp ?_, gl_mulVec_inv_cancel B x⟩
    rwa [gl_mulVec_inv_cancel]

private theorem push_copies (B : GL (Request h d) ℂ) (U' : Panel 2 H (Request h d))
    (r : Pass G H) (v : EmbeddingReturn G)
    (hodge : ∀ k (x : Request h d → ℂ),
      B.val *ᵥ x ∈ (U'.fiber (r.lift v.y)).F k ↔ x ∈ (U.fiber (r.lift v.y)).F k) :
    push (glSum (B, (1 : GL (Coeff h d R) ℂ))).val
      (quiescent (v.shot ((tilt (jetSum (R := R) U V) R).pull r)).H) =
    quiescent (v.shot ((tilt (jetSum (R := R) U' V) R).pull r)).H := by
  apply push_test
  intro k x
  have dec : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext j
    cases j <;> rfl
  rw [dec, tilt_pull_quiescent, tilt_pull_quiescent, glSum_val, Matrix.fromBlocks_mulVec]
  simp only [Units.val_one, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, jetSum_quiescent, hodge]

set_option maxHeartbeats 400000 in
private theorem push_period (B : GL (Request h d) ℂ) (U' : Panel 2 H (Request h d))
    (r : Pass G H) (v : G.Mark) (F : ModuleFlag ℂ (Ix h d R))
    (period : U'.P (r.lift v) = B * U.P (r.lift v)) :
    push (glSum (B, (1 : GL (Coeff h d R) ℂ))).val
      (push (((tilt (jetSum (R := R) U V) R).pull r).P v).val F) =
    push (((tilt (jetSum (R := R) U' V) R).pull r).P v).val F := by
  rw [tilt_pull_push, tilt_pull_push, ← push_mul]
  let T := ((Panel.powers 2 H (Request h d) 0).tensor V).P (r.lift v)
  have eq : glSum (B, (1 : GL (Coeff h d R) ℂ)) * glSum (U.P (r.lift v), T) =
      glSum (U'.P (r.lift v), T) := by
    rw [← _root_.map_mul, period]
    simp only [Prod.mk_mul_mk, one_mul]
  exact congrArg (fun g : GL (Ix h d R) ℂ => push g.val F) eq

/-- Change only the polynomial quotient, keeping the same mark for all
copied torus rows. The pointwise identity applies to any two panels. -/
theorem jet_reframe (U' : Panel 2 H (Request h d))
    (V : Panel 2 H (Request h (R - 1))) (r : Pass G H) (v : EmbeddingReturn G)
    (z : Fin h → ℤ)
    (compare : let B := GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)
               U'.P (r.lift v.y) = B * U.P (r.lift v.y) ∧ ∀ k (x : Request h d → ℂ),
                 B.val *ᵥ x ∈ (U'.fiber (r.lift v.y)).F k ↔ x ∈ (U.fiber (r.lift v.y)).F k) :
    let B := GeneralLinearGroup.map (Int.castRingHom ℂ)
      (glSum (translateGL d z, (1 : GL (Coeff h d R) ℤ)))
    let X := (tilt (jetSum (R := R) U V) R).pull r
    let Y := (tilt (jetSum (R := R) U' V) R).pull r
    (∀ F : ModuleFlag ℂ (Ix h d R),
      push B.val (push (X.P v.y).val F) = push (Y.P v.y).val F) ∧
    push B.val (quiescent (v.shot X).H) = quiescent (v.shot Y).H := by
  intro B X Y
  unfold B
  rw [map_glSum, _root_.map_one]
  exact ⟨fun F => push_period (U := U) (V := V) _ U' r v.y F compare.1,
    push_copies (U := U) (V := V) _ U' r v compare.2⟩

set_option maxHeartbeats 400000 in
/-- Choose the new determination through the prescribed reference mark.
The same matrix works for every return, and for arbitrary de Rham flags. -/
theorem PolynomialPower.jet_deck (pow : PolynomialPower A d U)
    (s t : H.Mark) (e : H.loc s = H.loc t) (z : Fin h → ℤ)
    (shift : (A.shift s t e).val = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => -(z j : ℚ)) 0 1)
    (V : Panel 2 H (Request h (R - 1))) :
    ∃ δ : Pass H H, δ.toHom = Hom.id H ∧ δ.lift s = t ∧
      PolynomialPower (A.pull δ) d (U.pull δ) ∧
      ∀ {J : Hall} (r : Pass J H) (v : EmbeddingReturn J),
        let B := GeneralLinearGroup.map (Int.castRingHom ℂ)
          (glSum (translateGL d z, (1 : GL (Coeff h d R) ℤ)))
        let X := (tilt (jetSum (R := R) U V) R).pull r
        let Y := (tilt (jetSum (R := R) (U.pull δ) V) R).pull r
        (∀ F : ModuleFlag ℂ (Ix h d R),
          push B.val (push (X.P v.y).val F) = push (Y.P v.y).val F) ∧
        push B.val (quiescent (v.shot X).H) = quiescent (v.shot Y).H := by
  obtain ⟨δ, hd, ht, all⟩ := pow.deck_translation s t e z shift
  refine ⟨δ, hd, ht, pow.on_pass δ, ?_⟩
  intro J r v
  exact jet_reframe (U := U) (U.pull δ) V r v z (all (r.lift v.y))

end SectionConjecture.LogBound.PeriodFlags
