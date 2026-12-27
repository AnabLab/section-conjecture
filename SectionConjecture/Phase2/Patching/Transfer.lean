import SectionConjecture.Phase2.Patching.Regular

/-!
# Rings of functions with poles along a divisor

Functions that become regular after multiplication by a power of a fixed function `g`. In the gluing
step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026) the functions
regular over the punctured line of a parameter and the functions regular over `h ≠ ∞` have the same
such ring. So a splitting over the first ring is a splitting over the second one, as soon as `g` is
invertible in the coefficients.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

section Away

variable {R L A : Type} [CommRing R] [Field L] [Algebra R L] [CommRing A]

/-- The functions `x` with `g ^ k * x` in the image of `R` for some `k`. -/
def awayRing (R : Type) {L : Type} [CommRing R] [Field L] [Algebra R L] (g : R) : Subring L where
  carrier := {x | ∃ (k : ℕ) (r : R), algebraMap R L g ^ k * x = algebraMap R L r}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨k, r, h⟩ ↦ ⟨k, -r, by rw [mul_neg, h, map_neg]⟩
  add_mem' := by
    rintro x y ⟨k, r, h⟩ ⟨l, s, h'⟩
    refine ⟨k + l, g ^ l * r + g ^ k * s, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h, ← h', pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨k, r, h⟩ ⟨l, s, h'⟩
    refine ⟨k + l, r * s, ?_⟩
    rw [map_mul, ← h, ← h', pow_add]
    ring

/-- The image of the original ring consists of functions with no additional poles along `g`. -/
theorem algebraMap_mem_awayRing (g : R) (r : R) :
    algebraMap R L r ∈ (awayRing R g : Subring L) := ⟨0, r, by simp⟩

/-- The map to the ring of functions with poles along `g`. -/
def toAwayRing (g : R) : R →+* (awayRing R g : Subring L) :=
  (algebraMap R L).codRestrict _ (algebraMap_mem_awayRing g)

/-- For an embedded ring and a nonzero `g`, the functions with poles along `g` form its
localization at `g`. -/
theorem isLocalization_awayRing (hi : Function.Injective (algebraMap R L)) {g : R}
    (hg : g ≠ 0) :
    letI := (toAwayRing (L := L) g).toAlgebra
    IsLocalization.Away g (awayRing R g : Subring L) := by
  let := (toAwayRing (L := L) g).toAlgebra
  have hg' : algebraMap R L g ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hi]
  refine IsLocalization.Away.mk g ?_ ?_
    (fun a b h ↦ ⟨0, by simpa using hi (Subtype.ext_iff.mp h)⟩)
  · refine IsUnit.of_mul_eq_one ⟨(algebraMap R L g)⁻¹, 1, 1, ?_⟩ (Subtype.ext ?_)
    · rw [pow_one, mul_inv_cancel₀ hg', map_one]
    · exact mul_inv_cancel₀ hg'
  · rintro ⟨b, k, r, h⟩
    refine ⟨k, r, Subtype.ext ?_⟩
    change b * algebraMap R L g ^ k = algebraMap R L r
    rw [mul_comm]
    exact h

/-- A homomorphism for which `g` becomes a unit extends to functions with poles along `g`. -/
theorem exists_lift_awayRing (hi : Function.Injective (algebraMap R L)) {g : R} (hg : g ≠ 0)
    (φ : R →+* A) (hφ : IsUnit (φ g)) :
    ∃ c : (awayRing R g : Subring L) →+* A, ∀ r, c (toAwayRing g r) = φ r := by
  let := (toAwayRing (L := L) g).toAlgebra
  have := isLocalization_awayRing hi hg
  exact ⟨IsLocalization.Away.lift g hφ, fun r ↦ IsLocalization.Away.lift_eq g hφ r⟩

end Away

/-- Base change of `S / R` and of `S₁ / R₁` agree if they agree after inverting `g`. -/
theorem nonempty_algEquiv_of_away {R S R₁ S₁ X E A : Type} [CommRing R] [CommRing S] [CommRing R₁]
    [CommRing S₁] [Field X] [Field E] [CommRing A] [Algebra R S] [Algebra R₁ S₁] [Algebra X E]
    [Algebra R X] [Algebra S E] [Algebra R₁ X] [Algebra S₁ E]
    (hi : Function.Injective (algebraMap R X)) (hi₁ : Function.Injective (algebraMap R₁ X))
    (hiS : Function.Injective (algebraMap S E)) (hiS₁ : Function.Injective (algebraMap S₁ E))
    (hc : ∀ r, algebraMap S E (algebraMap R S r) = algebraMap X E (algebraMap R X r))
    (hc₁ : ∀ r, algebraMap S₁ E (algebraMap R₁ S₁ r) = algebraMap X E (algebraMap R₁ X r))
    {g : R} {g₁ : R₁} (hg : g ≠ 0) (hgg : algebraMap R X g = algebraMap R₁ X g₁)
    (h1 : ∀ r : R, algebraMap R X r ∈ awayRing R₁ g₁)
    (h2 : ∀ r : R₁, algebraMap R₁ X r ∈ awayRing R g)
    (h3 : ∀ s : S, algebraMap S E s ∈ awayRing S₁ (algebraMap R₁ S₁ g₁))
    (h4 : ∀ s : S₁, algebraMap S₁ E s ∈ awayRing S (algebraMap R S g))
    [Algebra R A] [Algebra R₁ A] (c : (awayRing R g : Subring X) →+* A)
    (hA : ∀ r, algebraMap R A r = c (toAwayRing g r))
    (hA₁ : ∀ r, algebraMap R₁ A r = c ⟨algebraMap R₁ X r, h2 r⟩) :
    Nonempty (A ⊗[R] S ≃ₐ[A] A ⊗[R₁] S₁) := by
  let R' : Subring X := awayRing R g
  let S' : Subring E := awayRing S (algebraMap R S g)
  let : Algebra R R' := (toAwayRing g).toAlgebra
  let : Algebra S S' := (toAwayRing (algebraMap R S g)).toAlgebra
  let i₁ : R₁ →+* R' := (algebraMap R₁ X).codRestrict _ h2
  let j₁ : S₁ →+* S' := (algebraMap S₁ E).codRestrict _ h4
  let : Algebra R₁ R' := i₁.toAlgebra
  let : Algebra S₁ S' := j₁.toAlgebra
  have hRS (x : R') : algebraMap X E x ∈ S' := by
    obtain ⟨x, k, r, h⟩ := x
    refine ⟨k, algebraMap R S r, ?_⟩
    rw [hc, hc, ← map_pow, ← map_mul, h]
  let l : R' →+* S' := ((algebraMap X E).comp R'.subtype).codRestrict _ hRS
  let : Algebra R' S' := l.toAlgebra
  let : Algebra R' A := c.toAlgebra
  let : Algebra R S' := (l.comp (toAwayRing g)).toAlgebra
  let : Algebra R₁ S' := (l.comp i₁).toAlgebra
  have : IsScalarTower R R' A := .of_algebraMap_eq hA
  have : IsScalarTower R₁ R' A := .of_algebraMap_eq hA₁
  have : IsScalarTower R R' S' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₁ R' S' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S S' := .of_algebraMap_eq fun r ↦ Subtype.ext (hc r).symm
  have : IsScalarTower R₁ S₁ S' := .of_algebraMap_eq fun r ↦ Subtype.ext (hc₁ r).symm
  have hg₁ : g₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, map_eq_zero_iff _ hi] at hgg
    exact hg hgg
  have hgg' : algebraMap S E (algebraMap R S g) = algebraMap S₁ E (algebraMap R₁ S₁ g₁) := by
    rw [hc, hc₁, hgg]
  have hgS : algebraMap R S g ≠ 0 := by
    intro h
    have := hc g
    rw [h, map_zero, eq_comm, map_eq_zero, map_eq_zero_iff _ hi] at this
    exact hg this
  have : IsLocalization.Away g R' := isLocalization_awayRing hi hg
  have : IsLocalization.Away (algebraMap R S g) S' := isLocalization_awayRing hiS hgS
  have : IsLocalization.Away g₁ R' := by
    refine IsLocalization.Away.mk g₁ ?_ ?_
      (fun a b h ↦ ⟨0, by simpa using hi₁ (Subtype.ext_iff.mp h)⟩)
    · have : algebraMap R₁ R' g₁ = algebraMap R R' g := Subtype.ext hgg.symm
      rw [this]
      exact IsLocalization.Away.algebraMap_isUnit g
    · rintro ⟨x, k, r, h⟩
      obtain ⟨l, r', h'⟩ := h1 r
      refine ⟨l + k, r', Subtype.ext ?_⟩
      change x * algebraMap R₁ X g₁ ^ (l + k) = algebraMap R₁ X r'
      rw [mul_comm x, ← h', ← h, hgg, pow_add, mul_assoc]
  have : IsLocalization.Away (algebraMap R₁ S₁ g₁) S' := by
    refine IsLocalization.Away.mk (algebraMap R₁ S₁ g₁) ?_ ?_
      (fun a b h ↦ ⟨0, by simpa using hiS₁ (Subtype.ext_iff.mp h)⟩)
    · have : algebraMap S₁ S' (algebraMap R₁ S₁ g₁) = algebraMap S S' (algebraMap R S g) :=
        Subtype.ext hgg'.symm
      rw [this]
      exact IsLocalization.Away.algebraMap_isUnit _
    · rintro ⟨x, k, r, h⟩
      obtain ⟨l, r', h'⟩ := h3 r
      refine ⟨l + k, r', Subtype.ext ?_⟩
      change x * algebraMap S₁ E (algebraMap R₁ S₁ g₁) ^ (l + k) = algebraMap S₁ E r'
      rw [mul_comm x, ← h', ← h, hgg', pow_add, mul_assoc]
  obtain ⟨e⟩ := nonempty_algEquiv_tensor_away (A := A) (R' := R') (S' := S') (S := S) g
  obtain ⟨e₁⟩ := nonempty_algEquiv_tensor_away (A := A) (R' := R') (S' := S') (S := S₁) g₁
  exact ⟨e.trans e₁.symm⟩

/-- If `g` vanishes where functions of `s` have poles and functions of `s'` do not, then functions
regular for `s` become regular for `s'` after multiplication by a power of `g`. -/
theorem mem_awayRing_regularRing {K X L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field X]
    [Field L] [Algebra K X] [Algebra K L] [Algebra X L] [IsScalarTower K X L]
    [WeilCurves.FunctionField.IsFunctionField K L] {s s' : Set X}
    (g : X) (hg : g ∈ regularRing K s')
    (h : ∀ P : WeilCurves.FunctionField.Place K X, (∀ y ∈ s', y ∈ P.1) → ¬ (∀ y ∈ s, y ∈ P.1) →
      g ∈ P.1.nonunits) {x : L} (hx : x ∈ regularRing K (algebraMap X L '' s)) :
    ∃ k : ℕ, algebraMap X L g ^ k * x ∈ regularRing K (algebraMap X L '' s') := by
  have hg' : algebraMap X L g ∈ regularRing K (algebraMap X L '' s') :=
    algebraMap_mem_regularRing subset_rfl hg
  suffices hx' : ∀ P ∈ {P : WeilCurves.FunctionField.Place K L |
      ∀ y ∈ algebraMap X L '' s', y ∈ P.1}, x ∉ P.1 → algebraMap X L g ∈ P.1.nonunits by
    obtain ⟨k, hk⟩ := exists_pow_mul_mem _ (g := algebraMap X L g) (x := x)
      (fun P hP ↦ (mem_regularRing_iff _ _).mp hg' P hP) hx'
    exact ⟨k, (mem_regularRing_iff _ _).mpr hk⟩
  intro P hP hxP
  have hns : ¬ ∀ y ∈ algebraMap X L '' s, y ∈ P.1 := fun h' ↦
    hxP ((mem_regularRing_iff _ _).mp hx P h')
  let Q : WeilCurves.FunctionField.Place K X := ⟨P.1.comap (algebraMap X L), fun ht ↦ by
      refine hns ?_
      rintro _ ⟨y, -, rfl⟩
      exact show y ∈ P.1.comap (algebraMap X L) from ht ▸ trivial,
    fun c ↦ by
      change algebraMap X L (algebraMap K X c) ∈ P.1
      rw [← IsScalarTower.algebraMap_apply]
      exact P.algebraMap_mem c⟩
  have hQ := h Q (fun y hy ↦ hP _ ⟨y, hy, rfl⟩) fun h' ↦ hns (by
    rintro _ ⟨y, hy, rfl⟩
    exact h' y hy)
  rw [ValuationSubring.mem_nonunits_iff_or] at hQ ⊢
  refine hQ.imp (fun h ↦ by rw [h, map_zero]) fun h ↦ ?_
  rw [← map_inv₀]
  exact h

end SectionConjecture.Phase2
