import SectionConjecture.LogBound.PathCoordinates.Frames

/-!
# The action of the finite marked group on path polynomials

Proposition 12.1 and Lemma 14.1. Use the inverse convention
of `Marking.Frame.label` on both the path and the Tate generator.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

variable {Γ : Type} [Group Γ] {ρ : Γ →* AddMonoid.End A}
  (D : Marking.Frame h (2 ^ b) ρ)
  (χ : Γ →* (ZMod (2 ^ b))ˣ) (w d : ℕ)

open Ranks

/-- The label of g is the marking by the inverse of g. This
makes pullback of path polynomials a left action. -/
def representation : Γ →* Multiplicative (AddAut (Block h d b)) where
  toFun g := Multiplicative.ofAdd <| ((reference D).frame (conjugate D g⁻¹) (χ g⁻¹) w).act d
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    apply AddEquiv.ext
    intro x
    rw [inv_one, map_one, neutral]
    exact (reference D).unchanged w x
  map_mul' g u := by
    apply congrArg Multiplicative.ofAdd
    apply AddEquiv.ext
    intro x
    change ((reference D).frame (conjugate D (g * u)⁻¹) (χ (g * u)⁻¹) w).act d x =
      ((reference D).frame (conjugate D g⁻¹) (χ g⁻¹) w).act d
        (((reference D).frame (conjugate D u⁻¹) (χ u⁻¹) w).act d x)
    rw [mul_inv_rev, map_mul, ← Mark.through _ (conjugate D u⁻¹), translate]

/-- The full coefficient vector only uses the same finite
label as the marked point and the chosen Tate generator. -/
theorem same_label {g u : Γ} (e : D.label χ g = D.label χ u) :
    representation D χ w d g = representation D χ w d u := by
  obtain ⟨he, hc⟩ := (D.label_eq χ g⁻¹ u⁻¹).mp
    (by rw [map_inv, map_inv, e])
  have hp := (D.perm_eq g⁻¹ u⁻¹).mpr he
  have hf : (reference D).frame (conjugate D g⁻¹) (χ u⁻¹) w =
      (reference D).frame (conjugate D u⁻¹) (χ u⁻¹) w :=
    Mark.frame_eq (fun z => by rw [pull_perm, pull_perm, hp]) _ _
  change Multiplicative.ofAdd (((reference D).frame (conjugate D g⁻¹) (χ g⁻¹) w).act d) = _
  rw [hc, hf]
  rfl

/-- Descent through the finite image of the action on path
labels and the generator of the twist. -/
theorem descent : (D.label χ).ker ≤ (representation D χ w d).ker := by
  intro g hg
  have h : D.label χ g = D.label χ 1 := by
    rw [map_one]
    exact MonoidHom.mem_ker.mp hg
  exact MonoidHom.mem_ker.mpr ((same_label D χ w d h).trans (map_one _))

/-- The twisted polynomial action of the actual marking group. -/
def finiteAction : D.group χ →* Multiplicative (AddAut (Block h d b)) :=
  (D.label χ).liftOfSurjective (D.onto χ) ⟨_, descent D χ w d⟩

/-- The action at any labelled lift has the prescribed
integral formula. -/
theorem finiteAction_label (g : Γ) :
    finiteAction D χ w d (D.label χ g) =
      Multiplicative.ofAdd (((reference D).frame (conjugate D g⁻¹) (χ g⁻¹) w).act d) := by
  change (D.label χ).liftOfSurjective (D.onto χ) ⟨_, descent D χ w d⟩ (D.label χ g) =
    representation D χ w d g
  rw [MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]

end
end SectionConjecture.LogBound.PathCoordinates
