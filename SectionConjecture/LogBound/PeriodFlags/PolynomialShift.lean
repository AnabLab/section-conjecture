import SectionConjecture.LogBound.PeriodFlags.IntegralTranslation
import SectionConjecture.LogBound.PeriodFlags.AffinePower
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Reframing the polynomial quotient above one geometric point

The first letter is minus one. Removing an integral period from the
logarithmic row therefore substitutes X + z in the polynomial block.
The same integral matrix identifies the Hodge steps at the two marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix
open ProductRelations MvPolynomial ShortTranslations
open scoped Kronecker

variable {H : Hall} {h d : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    {U : Panel 2 H (Request h d)} (pow : PolynomialPower A d U)
    (s t : H.Mark) (e : H.loc s = H.loc t) (z : Fin h → ℤ)
    (shift : (A.shift s t e).val = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => -(z j : ℚ)) 0 1)

include shift in
private theorem shift_letter :
    ∀ i, expandColumns (A.shift s t e).val (letter ℚ h) i =
      aeval (fun j => X j + C (z j : ℚ)) (letter ℚ h i) := by
  rw [shift]
  rintro (⟨⟩ | j)
  · simp [expandColumns, Fintype.sum_sum_type, letter]
  · simp [expandColumns, Fintype.sum_sum_type, letter, Matrix.one_apply, apply_ite,
      ite_mul, add_comm]

include pow shift in
set_option maxHeartbeats 400000 in
private theorem shift_column :
    ∀ i, expandColumns (U.shift s t e).val (mono ℚ) i =
      aeval (fun j => X j + C (z j : ℚ)) (mono ℚ i) := by
  induction pow with
  | zero => exact expand_zero _
  | @succ m P Q prev f epi betti dr ih =>
    have square := f.toMap.shift_intertwines s t e
    rw [betti, ← stepMatrix_rat] at square
    exact expand_succ (P.shift s t e).val (A.shift s t e).val
      (Q.shift s t e).val square _ ih (shift_letter s t e z shift)

include pow shift in
/-- The rational action is the extension of an integral substitution. -/
theorem PolynomialPower.shift_translate :
    (U.shift s t e).val = (translateGL d z).val.map (Int.cast : ℤ → ℚ) := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ordinary_injective (R := ℚ) ?_
  apply Subtype.ext
  rw [ordinary_translateGL]
  exact expand_apply _ _ (shift_column pow s t e z shift) x

include pow shift in
/-- The period square and the Hodge comparison in the same coordinates. -/
theorem PolynomialPower.shift_complex :
    let B := GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)
    U.P t = B * U.P s ∧ ∀ (k : ℤ) (x : Request h d → ℂ),
      B.val *ᵥ x ∈ (U.fiber t).F k ↔ x ∈ (U.fiber s).F k := by
  intro B
  have eq : GeneralLinearGroup.map (algebraMap ℚ ℂ) (U.shift s t e) = B := by
    apply Units.ext
    change (U.shift s t e).val.map (algebraMap ℚ ℂ) =
      (translateGL d z).val.map (Int.castRingHom ℂ)
    rw [pow.shift_translate s t e z shift]
    ext i j
    simp only [Matrix.map_apply, map_intCast, Int.coe_castRingHom]
  refine ⟨(U.P_eq s t e).trans (congrArg (· * U.P s) eq), ?_⟩
  intro k x
  constructor
  · intro hx
    have back : B⁻¹.val *ᵥ (B.val *ᵥ x) ∈ (U.fiber s).F k := by
      rw [← eq, ← _root_.map_inv, ← ArithmeticSystem.shift_symm]
      rw [← eq] at hx
      exact (U.morph t s e.symm).map_F k ⟨_, hx, rfl⟩
    rwa [gl_inv_mulVec_cancel] at back
  · intro hx
    rw [← eq]
    exact (U.morph s t e).map_F k ⟨_, hx, rfl⟩

include pow shift in
/-- Pick the geometric determination through t once. Its Betti comparison
with the original determination is the same at every mark of H. -/
theorem PolynomialPower.deck_translation :
    ∃ δ : Pass H H, δ.toHom = Hom.id H ∧ δ.lift s = t ∧
      ∀ y : H.Mark,
        let B := GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)
        U.P (δ.lift y) = B * U.P y ∧ ∀ (k : ℤ) (x : Request h d → ℂ),
          B.val *ᵥ x ∈ (U.fiber (δ.lift y)).F k ↔ x ∈ (U.fiber y).F k := by
  obtain ⟨δ, hd, ht⟩ := (Hom.id H).through s t e
  subst t
  have loc (y : H.Mark) : H.loc y = H.loc (δ.lift y) := by rw [δ.loc_lift, hd]; rfl
  refine ⟨δ, hd, rfl, fun y => pow.shift_complex y (δ.lift y) (loc y) z ?_⟩
  have same := A.shift_eq (ContinuousMap.id _) δ.lift loc y s
  exact (congrArg Units.val same).trans shift

end SectionConjecture.LogBound.PeriodFlags
