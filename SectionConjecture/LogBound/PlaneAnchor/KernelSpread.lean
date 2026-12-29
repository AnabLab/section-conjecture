import SectionConjecture.LogBound.PlaneAnchor.ResidueFrame
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Spreading a split kernel and finitely many coefficients

The splitting identities give the kernel and its indicated subspace
even under noninjective maps. In the other direction, an injection
reflects the identities whenever the entries descend.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

variable {G n R T : Type} [Fintype G] [Fintype n] [DecidableEq n]
  [CommRing R] [CommRing T] {low : Set n} {m : ℕ}
  {M : Matrix G n R} {N : Matrix G n T}

/-- Specialize both splittings, retaining the low column indices. -/
def ResidueFrame.specialize (b : ResidueFrame M low m)
    (f : R →+* T) (h : M.map f = N) : ResidueFrame N low m where
  W := b.W.map f
  T := b.T.map f
  Z := b.Z.map f
  first := b.first
  vanish := by rw [← h, ← Matrix.map_mul, b.vanish, Matrix.map_zero _ (map_zero f)]
  left := by rw [← Matrix.map_mul, b.left, Matrix.map_one _ (map_zero f) (map_one f)]
  span := by
    rw [← h, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), b.span,
      Matrix.map_one _ (map_zero f) (map_one f)]
  forward j hj i hi := by rw [Matrix.map_apply, b.forward j hj i hi, map_zero]
  backward j hj i hi := by rw [Matrix.map_apply, b.backward j hj i hi, map_zero]

/-- Check the three matrix equations and both support conditions after injection. -/
def ResidueFrame.reflect (b : ResidueFrame N low m) (f : R →+* T)
    (hf : Function.Injective f) (h : M.map f = N)
    (W : Matrix n (Fin m) R) (T₁ : Matrix (Fin m) n R) (Z : Matrix n G R)
    (hw : W.map f = b.W) (ht : T₁.map f = b.T) (hz : Z.map f = b.Z) :
    ResidueFrame M low m where
  W := W
  T := T₁
  Z := Z
  first := b.first
  vanish := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_mul, h, hw, b.vanish, Matrix.map_zero _ (map_zero f)]
  left := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_mul, ht, hw, b.left, Matrix.map_one _ (map_zero f) (map_one f)]
  span := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, hw, ht, hz, h, b.span,
      Matrix.map_one _ (map_zero f) (map_one f)]
  forward j hj i hi := hf (by
    change W.map f i j = _
    rw [hw, b.forward j hj i hi, map_zero])
  backward j hj i hi := hf (by
    change T₁.map f j i = _
    rw [ht, b.backward j hj i hi, map_zero])

open scoped nonZeroDivisors

/-- One open where the given finite set of fractions has lifts and
the additional coefficient a is invertible. -/
theorem denominator_for {K : Type} [Field K] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (a : R) (ha : algebraMap R K a ≠ 0) (s : Finset K) :
    ∃ d : R, d ≠ 0 ∧ IsUnit (algebraMap R (Localization.Away d) a) ∧
      ∃ f : Localization.Away d →+* K, Function.Injective f ∧
        f.comp (algebraMap R _) = algebraMap R K ∧ (s : Set K) ⊆ Set.range f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ s
  let d := a * (b : R)
  have inj := IsFractionRing.injective R K
  have hd : d ≠ 0 := mul_ne_zero (fun e => ha (by rw [e, map_zero]))
    (nonZeroDivisors.ne_zero b.property)
  let L := Localization.Away d
  have units : IsUnit (algebraMap R L a) ∧ IsUnit (algebraMap R L (b : R)) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit d
  have hd' : IsUnit (algebraMap R K d) :=
    isUnit_iff_ne_zero.mpr (fun e => hd (inj (e.trans (map_zero _).symm)))
  let f : L →+* K := IsLocalization.Away.lift d hd'
  have eq (x : R) : f (algebraMap R L x) = algebraMap R K x :=
    IsLocalization.Away.lift_eq d hd' _
  refine ⟨d, hd, units.1, f, ?_, RingHom.ext eq, ?_⟩
  · refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) f).mpr ?_
    intro x y
    exact ⟨congrArg f, fun e => congrArg _ (inj ((eq x).symm.trans (e.trans (eq y))))⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hb x hx
    rw [Algebra.smul_def] at hy
    refine ⟨↑(units.2.unit⁻¹) * algebraMap R L y, ?_⟩
    rw [map_mul, eq, hy, ← eq (b : R), ← mul_assoc, ← map_mul]
    rw [show (↑(units.2.unit⁻¹) : L) * algebraMap R L (b : R) = 1 from units.2.unit.inv_val,
      map_one, one_mul]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
