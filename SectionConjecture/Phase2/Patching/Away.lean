import SectionConjecture.Phase2.Patching.SupCompletion
import SectionConjecture.PartI.Horizontal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Subring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Regular functions on affine curves and localization

The gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* compares the ring of
functions regular where a parameter is a unit with the ring of functions regular where `h` is
finite. They become equal after inverting one function that has no zeros on the overlap.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

section Places

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The functions integral over `K[s]` are those regular at all places where the elements of `s`
are regular. -/
theorem mem_regularRing_iff (s : Set L) (x : L) : x ∈ regularRing K s ↔
    ∀ P : WeilCurves.FunctionField.Place K L, (∀ y ∈ s, y ∈ P.1) → x ∈ P.1 := by
  constructor
  · intro hx P hs
    have hle : ∀ y ∈ Algebra.adjoin K s, y ∈ P.1 := fun y hy ↦ by
      induction hy using Algebra.adjoin_induction with
      | mem y hy => exact hs y hy
      | algebraMap c => exact P.algebraMap_mem c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have hx' : IsIntegral (Algebra.adjoin K s) x := hx
    let j : Algebra.adjoin K s →+* P.1 :=
      (algebraMap (Algebra.adjoin K s) L).codRestrict P.1.toSubring fun y ↦ hle y y.2
    have : IsIntegral P.1 x := hx'.map_of_comp_eq j (RingHom.id L) (RingHom.ext fun _ ↦ rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact hy ▸ y.2
  · intro h
    by_contra hx
    obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure (Algebra.adjoin K s) L).toSubring) (x := x) hx
    have hV (y : L) (hy : y ∈ Algebra.adjoin K s) : y ∈ V :=
      hRV ((integralClosure (Algebra.adjoin K s) L).algebraMap_mem ⟨y, hy⟩)
    exact hxV (h ⟨V, fun ht ↦ hxV (ht ▸ trivial), fun c ↦ hV _ (Subalgebra.algebraMap_mem _ c)⟩
      fun y hy ↦ hV y (Algebra.subset_adjoin hy))

/-- A power of `g` clears the poles of `x` in a set of places, if `g` vanishes at these poles. -/
theorem exists_pow_mul_mem [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K L] (S : Set (WeilCurves.FunctionField.Place K L))
    {g x : L} (hg : ∀ P ∈ S, g ∈ P.1) (hx : ∀ P ∈ S, x ∉ P.1 → g ∈ P.1.nonunits) :
    ∃ k : ℕ, ∀ P ∈ S, g ^ k * x ∈ P.1 := by
  classical
  let T : Finset (WeilCurves.FunctionField.Place K L) :=
    (WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero (k := K) x).toFinset
  obtain ⟨N, hN⟩ : ∃ N, N = T.sum fun P : WeilCurves.FunctionField.Place K L ↦
    (P.ord x).natAbs := ⟨_, rfl⟩
  refine ⟨N + 1, fun P hP ↦ ?_⟩
  by_cases hxP : x ∈ P.1
  · exact mul_mem (pow_mem (hg P hP) _) hxP
  have hx0 : x ≠ 0 := by rintro rfl; exact hxP P.1.zero_mem
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [zero_pow (Nat.succ_ne_zero _), zero_mul]
    exact P.1.zero_mem
  have h1 : P.ord x < 0 := P.ord_neg_iff.mpr hxP
  have h2 : 0 < P.ord g := P.ord_pos_iff.mpr ⟨hg0, hx P hP hxP⟩
  have h3 : (P.ord x).natAbs ≤ N := hN ▸ Finset.single_le_sum
      (f := fun P : WeilCurves.FunctionField.Place K L ↦ (P.ord x).natAbs) (fun _ _ ↦ Nat.zero_le _)
      ((Set.Finite.mem_toFinset _).mpr h1.ne)
  refine P.mem_of_ord_nonneg ?_
  rw [P.ord_mul (pow_ne_zero _ hg0) hx0, P.ord_pow]
  have h4 : ((N + 1 : ℕ) : ℤ) * 1 ≤ (N + 1 : ℕ) * P.ord g :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  omega

end Places

/-- A criterion for a subring to be the localization at an element. -/
theorem isLocalization_away_of_injective {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (hi : Function.Injective (algebraMap A B)) {g : A} (hg : IsUnit (algebraMap A B g))
    (h : ∀ b : B, ∃ (k : ℕ) (a : A), algebraMap A B g ^ k * b = algebraMap A B a) :
    IsLocalization.Away g B := by
  refine ⟨?_, fun b ↦ ?_, fun {x y} hxy ↦ ⟨1, by rw [hi hxy]⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact hg.pow k
  · obtain ⟨k, a, ha⟩ := h b
    exact ⟨(a, ⟨g ^ k, k, rfl⟩), by rw [map_pow, mul_comm]; exact ha⟩

/-- Base change to a ring in which `g` is invertible does not change if `g` is inverted first. -/
theorem nonempty_algEquiv_tensor_away {R R' S S' A : Type} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] [CommRing A] [Algebra R R'] [Algebra R S] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [Algebra R' A] [Algebra R A] [IsScalarTower R R' A] [IsScalarTower R S S']
    [IsScalarTower R R' S'] (g : R) [IsLocalization.Away g R']
    [IsLocalization.Away (algebraMap R S g) S'] : Nonempty (A ⊗[R] S ≃ₐ[A] A ⊗[R'] S') := by
  have h : Algebra.algebraMapSubmonoid S (Submonoid.powers g) =
      Submonoid.powers (algebraMap R S g) := Submonoid.map_powers _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers g)) S' := by
    rw [h]
    infer_instance
  have : Algebra.IsPushout R S R' S' :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers g) _ _ _
  have : Algebra.IsPushout R R' S S' := this.symm
  exact ⟨((Algebra.TensorProduct.congr AlgEquiv.refl
    (Algebra.IsPushout.equiv R R' S S').symm).trans
      (Algebra.TensorProduct.cancelBaseChange R R' A A S)).symm⟩

end SectionConjecture.Phase2
