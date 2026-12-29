import SectionConjecture.LogBound.PlaneAnchor.AdjointRank
import SectionConjecture.LogBound.PlaneAnchor.InfinityOpen
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# One system of representatives before specializing the equation

The split is chosen over the universal coefficient ring on the
infinity open. Two maps with the same plane coefficients then
give identical affine numerators, even on the singular face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial Adjoint PlaneTest

variable {d : ℕ} {A B : Type} [CommRing A] [CommRing B]

def denominator (d : ℕ) := infinityTest (X : Terms d → MvPolynomial (Terms d) ℚ)
abbrev CoeffRing (d : ℕ) := Localization.Away (denominator d)

def coeffs (d : ℕ) (k : Terms d) : CoeffRing d :=
  algebraMap (MvPolynomial (Terms d) ℚ) (CoeffRing d) (X k)

theorem coeffs_good (d : ℕ) : IsUnit (infinityTest (coeffs d)) := by
  change IsUnit (infinityTest ((algebraMap (MvPolynomial (Terms d) ℚ) (CoeffRing d)) ∘ X))
  rw [← map_infinityTest]
  exact IsLocalization.Away.algebraMap_isUnit (denominator d)

variable (hd : 3 ≤ d)

/-- Only this choice depends on a decision among possible splits. -/
def universalSplits : Splits (form (coeffs d)) d :=
  fun e => (numerators (Nat.succ_pos (e.val 2)) (Nat.succ_pos (e.val 0))
    hd (homogeneous (coeffs d)) (IsUnit.mul_iff.mp (coeffs_good d)).1).some

variable [Algebra ℚ A] (c : Terms d → A) (h : IsUnit (infinityTest c))

def coeffMap : CoeffRing d →+* A :=
  IsLocalization.Away.lift (denominator d) (g := (aeval c).toRingHom) (by
    unfold denominator
    rw [map_infinityTest]
    rw [show (aeval c).toRingHom ∘ X = c by ext; simp]
    exact h)

theorem coeffMap_apply (k : Terms d) : coeffMap c h (coeffs d k) = c k := by
  unfold coeffMap coeffs
  rw [IsLocalization.Away.lift_eq]
  exact aeval_X _ _

/-- Universal representatives in the desired coefficient ring. -/
def chosenSplits : Splits (form c) d :=
  fun e =>
    let N := (universalSplits hd e).specialize (coeffMap c h)
    { Q := N.Q
      L := N.L
      R := N.R
      hQ := N.hQ
      hL := N.hL
      hR := N.hR
      split := by
        have he : MvPolynomial.map (coeffMap c h) (form (coeffs d)) = form c := by
          rw [map_form, show coeffMap c h ∘ coeffs d = c from funext (coeffMap_apply c h)]
        rw [← he]
        exact N.split }

theorem coeffMap_ext (f g : A →+* B) (he : ∀ i, f (c i) = g (c i)) :
    f.comp (coeffMap c h) = g.comp (coeffMap c h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator d))
  ext i
  · let ι := (algebraMap (MvPolynomial (Terms d) ℚ) (CoeffRing d)).comp (C (σ := Terms d))
    exact DFunLike.congr_fun (Subsingleton.elim ((f.comp (coeffMap c h)).comp ι)
      ((g.comp (coeffMap c h)).comp ι)) _
  · change f (coeffMap c h (coeffs d i)) = g (coeffMap c h (coeffs d i))
    rw [coeffMap_apply, he]

/-- No new choice of coordinates is made on the central fibre. -/
theorem frameColumn_fixed (f g : A →+* B) (he : ∀ i, f (c i) = g (c i))
    (i : FrameLabels d) :
    MvPolynomial.map f (frameColumn (chosenSplits hd c h) i) =
      MvPolynomial.map g (frameColumn (chosenSplits hd c h) i) := by
  cases i with
  | inl e => simp [frameColumn]
  | inr e =>
    have hn : MvPolynomial.map f ((chosenSplits hd c h) e).L =
        MvPolynomial.map g ((chosenSplits hd c h) e).L := by
      change MvPolynomial.map f (MvPolynomial.map (coeffMap c h) _) =
        MvPolynomial.map g (MvPolynomial.map (coeffMap c h) _)
      rw [map_map, map_map, coeffMap_ext c h f g he]
    simp only [frameColumn, Sum.elim_inr, map_dehom, map_neg, hn]

variable [Algebra ℚ B] (c' : Terms d → B) (h' : IsUnit (infinityTest c'))

theorem coeffMap_natural (f : A →+* B) (he : ∀ i, f (c i) = c' i) :
    f.comp (coeffMap c h) = coeffMap c' h' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator d))
  ext i
  · let ι := (algebraMap (MvPolynomial (Terms d) ℚ) (CoeffRing d)).comp (C (σ := Terms d))
    exact DFunLike.congr_fun (Subsingleton.elim ((f.comp (coeffMap c h)).comp ι)
      ((coeffMap c' h').comp ι)) _
  · change f (coeffMap c h (coeffs d i)) = coeffMap c' h' (coeffs d i)
    rw [coeffMap_apply, coeffMap_apply, he]

/-- The column on the star is the specialization of the one chosen
over the unpunctured family. No smoothness of the central fibre is needed. -/
theorem frameColumn_natural (f : A →+* B) (he : ∀ i, f (c i) = c' i) (i : FrameLabels d) :
    MvPolynomial.map f (frameColumn (chosenSplits hd c h) i) =
      frameColumn (chosenSplits hd c' h') i := by
  cases i with
  | inl e => simp [frameColumn]
  | inr e =>
    have hn : MvPolynomial.map f ((chosenSplits hd c h) e).L =
        ((chosenSplits hd c' h') e).L := by
      change MvPolynomial.map f (MvPolynomial.map (coeffMap c h) _) =
        MvPolynomial.map (coeffMap c' h') _
      rw [map_map, coeffMap_natural c h c' h' f he]
    simp only [frameColumn, Sum.elim_inr, map_dehom, map_neg, hn]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
