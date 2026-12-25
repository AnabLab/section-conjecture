import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Clearing denominators for pairs of infinitesimal lifts

For a square-zero extension `q : R → S` the ring `R ×[S] R` has an endomorphism
`(a, b) ↦ (a, a + x * (b - a))`. The filtered colimit of the resulting sequence is
`R ×[Sₓ] Rₓ`. Only the difference of the two coordinates needs a denominator.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard.Infinitesimal

variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

section Interpolation

/-- The pullback ring of two homomorphisms. -/
def pairs (u : A →+* C) (v : B →+* C) : Subring (A × B) :=
  (u.comp (RingHom.fst A B)).eqLocus (v.comp (RingHom.snd A B))

/-- The first coordinate of the pullback ring. -/
def left (u : A →+* C) (v : B →+* C) : pairs u v →+* A :=
  (RingHom.fst A B).comp (pairs u v).subtype

/-- The second coordinate of the pullback ring. -/
def right (u : A →+* C) (v : B →+* C) : pairs u v →+* B :=
  (RingHom.snd A B).comp (pairs u v).subtype

/-- The two coordinates have equal images. -/
theorem agree (u : A →+* C) (v : B →+* C) (z : pairs u v) :
    u (left u v z) = v (right u v z) := z.prop

/-- Joint injectivity of the projections from the pullback ring. -/
theorem pairs_ext {u : A →+* C} {v : B →+* C} {z z' : pairs u v}
    (h₁ : left u v z = left u v z') (h₂ : right u v z = right u v z') : z = z' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A pair of elements with the same image specifies exactly one element of the pullback. -/
theorem existsUnique_pair (u : A →+* C) (v : B →+* C) (a : A) (b : B) (h : u a = v b) :
    ∃! z : pairs u v, left u v z = a ∧ right u v z = b :=
  ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, fun _ hw ↦ pairs_ext hw.1 hw.2⟩

/-- Pair two commuting ring maps. -/
def pairHom {u : A →+* C} {v : B →+* C} (a : R →+* A) (b : R →+* B)
    (h : ∀ z, u (a z) = v (b z)) : R →+* pairs u v :=
  (a.prod b).codRestrict _ h

variable (q : R →+* S) (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0)

include hsq in
private theorem delta_mul_delta (z w : pairs q q) :
    (right q q z - left q q z) * (right q q w - left q q w) = 0 :=
  hsq _ _ (by rw [map_sub, agree, sub_self]) (by rw [map_sub, agree, sub_self])

/-- Affine interpolation in the fibres of a square-zero extension is a ring map. -/
def mix (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) : pairs q q →+* R where
  toFun z := left q q z + t * (right q q z - left q q z)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp only [map_add]; ring
  map_mul' z w := by
    simp only [map_mul]
    linear_combination (t - t ^ 2) * delta_mul_delta q hsq z w

/-- Interpolation preserves the common reduction. -/
theorem mix_eq (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) (z : pairs q q) :
    q (mix q hsq t z) = q (left q q z) := by
  change q (left q q z + t * (right q q z - left q q z)) = _
  rw [map_add, map_mul, map_sub, agree, sub_self, mul_zero, add_zero]

/-- Scale the difference between the two lifts. -/
def scale (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) : pairs q q →+* pairs q q :=
  pairHom (left q q) (mix q hsq t) fun z ↦ (mix_eq q hsq t z).symm

/-- The first coordinate is fixed by scaling. -/
theorem scale_left (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) (z : pairs q q) :
    left q q (scale q hsq t z) = left q q z := rfl

/-- The second coordinate after scaling. -/
theorem scale_right (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) (z : pairs q q) :
    right q q (scale q hsq t z) = left q q z + t * (right q q z - left q q z) := rfl

include hsq in
/-- Scaling twice multiplies the scale factors. -/
theorem scale_mul (s t : R) : scale q hsq (s * t) = (scale q hsq s).comp (scale q hsq t) := by
  ext1 z
  apply pairs_ext
  · rfl
  simp only [RingHom.comp_apply, scale_left, scale_right]
  ring

include hsq in
/-- Scaling by one leaves both coordinates unchanged. -/
theorem scale_one : scale q hsq 1 = RingHom.id _ := by
  ext1 z
  apply pairs_ext
  · rfl
  simp [scale_right]

end Interpolation

variable {q : R →+* S} {v : A →+* B} {α : R →+* A} {x : R}

/-- Data for clearing denominators in a square-zero extension after inverting `x`.
In the application, the two quotient maps are obtained by localizing the same
extension over a principal open and over its intersection with a second one. -/
structure Clearing (q : R →+* S) (v : A →+* B) (α : R →+* A) (x : R) : Prop where
  sq : ∀ a b, q a = 0 → q b = 0 → a * b = 0
  sq' : ∀ a b, v a = 0 → v b = 0 → a * b = 0
  compat : ∀ a b, q a = q b → v (α a) = v (α b)
  unit : IsUnit (α x)
  kill : ∀ a, α a = 0 → ∃ n : ℕ, x ^ n * a = 0
  clear : ∀ w, v w = 0 → ∃ (n : ℕ) (a : R), q a = 0 ∧ w * α x ^ n = α a

namespace Clearing

variable (d : Clearing q v α x)

/-- Map a pair to the localized pair of coordinates. -/
def localPair (d : Clearing q v α x) : pairs q q →+* pairs v v :=
  pairHom (α.comp (left q q)) (α.comp (right q q))
    fun z ↦ d.compat _ _ (agree q q z)

/-- The graph ring remembers the first coordinate in the original ring.
In the second coordinate we divide the difference by `x^n`. -/
def leg (d : Clearing q v α x) (n : ℕ) :
    pairs q q →+* pairs (v.comp α) v :=
  pairHom (left q q)
    ((mix v d.sq' ((↑d.unit.unit⁻¹ : A) ^ n)).comp d.localPair) fun z ↦ by
      exact (mix_eq v d.sq' _ (d.localPair z)).symm

/-- The transition to the graph ring leaves the first coordinate unchanged. -/
theorem leg_left (n : ℕ) (z : pairs q q) :
    left (v.comp α) v (d.leg n z) = left q q z := rfl

/-- The second coordinate includes the divided difference. -/
theorem leg_right (n : ℕ) (z : pairs q q) :
    right (v.comp α) v (d.leg n z) =
      α (left q q z) + (↑d.unit.unit⁻¹ : A) ^ n * α (right q q z - left q q z) := by
  rw [map_sub]
  rfl

/-- The chosen denominator is invertible on the overlap. -/
theorem cancel_pow (n : ℕ) : α x ^ n * (↑d.unit.unit⁻¹ : A) ^ n = 1 := by
  rw [← mul_pow]
  exact (show α x * (↑d.unit.unit⁻¹ : A) = 1 from d.unit.unit.mul_inv).symm ▸ (one_pow n)

/-- Scaling the difference compensates for increasing the denominator. -/
theorem legs_compatible {i j : ℕ} (h : i ≤ j) :
    (d.leg j).comp (scale q d.sq (x ^ (j - i))) = d.leg i := by
  ext1 z
  apply pairs_ext
  · rfl
  · simp only [RingHom.comp_apply, leg_right, scale_left, scale_right, add_sub_cancel_left,
      map_mul, map_pow]
    conv_lhs => arg 2; lhs; rw [← Nat.add_sub_of_le h, pow_add]
    rw [mul_assoc, ← mul_assoc ((↑d.unit.unit⁻¹ : A) ^ (j - i)), mul_comm _ (α x ^ _),
      d.cancel_pow, one_mul]

/-- Every element of the graph ring comes from a finite stage. -/
theorem legs_surjective (z : pairs (v.comp α) v) :
    ∃ (n : ℕ) (w : pairs q q), z = d.leg n w := by
  let a := left (v.comp α) v z
  let b := right (v.comp α) v z
  have ha : v (α a) = v b := agree (v.comp α) v z
  obtain ⟨n, u, hu, he⟩ := d.clear (b - α a) (by rw [map_sub, ha, sub_self])
  obtain ⟨w, hw, _⟩ := existsUnique_pair q q a (a + u) (by rw [map_add, hu, add_zero])
  refine ⟨n, w, pairs_ext ?_ ?_⟩
  · exact hw.1.symm
  · rw [leg_right, hw.1, hw.2, add_sub_cancel_left, ← he, mul_comm _ (_ * _),
      mul_assoc, d.cancel_pow, mul_one]
    exact (add_sub_cancel _ _).symm

/-- Two representatives with the same image agree at a later stage. -/
theorem legs_injective (i : ℕ) (z w : pairs q q) (h : d.leg i z = d.leg i w) :
    ∃ n : ℕ, scale q d.sq (x ^ n) z = scale q d.sq (x ^ n) w := by
  have h₁ : left q q z = left q q w := congrArg (left (v.comp α) v) h
  have h₂ := congrArg (right (v.comp α) v) h
  rw [leg_right, leg_right, h₁, add_right_inj] at h₂
  have hz : α (right q q z - right q q w) = 0 := by
    have hh := congrArg (α x ^ i * ·) h₂
    simp only [← mul_assoc, d.cancel_pow, one_mul, map_sub, sub_left_inj] at hh
    rw [map_sub, hh, sub_self]
  obtain ⟨n, hn⟩ := d.kill _ hz
  rw [mul_sub, sub_eq_zero] at hn
  refine ⟨n, pairs_ext ?_ ?_⟩
  · exact h₁
  · rw [scale_right, scale_right, h₁, mul_sub, mul_sub, hn]

/-- The transition from stage `i` to stage `j` multiplies the difference by `x^(j-i)`. -/
def system (d : Clearing q v α x) : ℕ ⥤ CommRingCat where
  obj _ := CommRingCat.of (pairs q q)
  map {i j} _ := CommRingCat.ofHom (scale q d.sq (x ^ (j - i)))
  map_id i := by
    rw [Nat.sub_self, pow_zero, scale_one]
    rfl
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    rw [show k - i = (k - j) + (j - i) by omega, pow_add, scale_mul]
    rfl

/-- At the limit one can divide the difference by an arbitrary power. -/
def systemCocone (d : Clearing q v α x) : Cocone d.system where
  pt := CommRingCat.of (pairs (v.comp α) v)
  ι :=
    { app n := CommRingCat.ofHom (d.leg n)
      naturality := fun _ _ f ↦ by
        exact congrArg CommRingCat.ofHom (d.legs_compatible (leOfHom f)) }

/-- The pullback ring on the overlap is the filtered colimit of the scaling system. -/
def systemColimit (d : Clearing q v α x) : IsColimit d.systemCocone := by
  let : ReflectsColimit d.system (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    exact d.legs_surjective z
  · intro i z w h
    obtain ⟨n, hn⟩ := d.legs_injective i z w h
    refine ⟨i + n, homOfLE (Nat.le_add_right i n), ?_⟩
    change scale q d.sq (x ^ (i + n - i)) z = scale q d.sq (x ^ (i + n - i)) w
    rwa [Nat.add_sub_cancel_left]

end Clearing

end SectionConjecture.Standard.Infinitesimal
