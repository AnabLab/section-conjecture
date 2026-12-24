import SectionConjecture.LogBound.ScalarGates.Sheets
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction

/-!
# The scalar gates commute with a change of coefficient field

Every step of the construction (substitution into a power series, radicals, spectral
projectors, character matrices, monomials, the frames, `slide`, the re-expansion and the
truncated products) commutes with `up φ : Puiseux L K →+* Puiseux L K'` for a field
embedding `φ : K →+* K'` (`up_rampGate`). So the gate over `qbar` built from data in
`φ K` is `upU φ` of the gate built over `K` (`upU_shapeUnit`): this is what makes it
stored over every number field containing the data (`Stored.lean`).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open Equiv (Perm)
open scoped Kronecker

variable {L K K' : Type} [Field K] [Field K'] (φ : K →+* K')

/-! ### Scalars -/

theorem based_up_iff {f : Puiseux L K} : Based (up φ f) ↔ Based f := by
  simp only [Based, support_up]

theorem up_plunge [Fintype L] {f : Puiseux L K} (hf : Based f) (p : PowerSeries K) :
    up φ (plunge hf p) = plunge ((based_up_iff φ).2 hf) (PowerSeries.map φ p) := by
  ext i
  obtain ⟨n, h1, h2⟩ := ((plunge_soon hf p i).and
    (plunge_soon ((based_up_iff φ).2 hf) (PowerSeries.map φ p) i)).exists
  rw [coeff_up, ← h1, ← h2, ← coeff_up, map_sum]
  simp only [map_mul, map_pow, up_C, PowerSeries.coeff_map]

variable [CharZero K] [CharZero K']

theorem map_binomialSeries (q : ℚ) :
    PowerSeries.map φ (PowerSeries.binomialSeries K q) = PowerSeries.binomialSeries K' q := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Rat.smul_def, mul_one,
    map_ratCast]

theorem up_radical_zpow [Fintype L] (f : Puiseux L K) (N : ℕ) (j : ℤ) :
    up φ ((radical N f ^ j : (Puiseux L K)ˣ) : Puiseux L K) =
      ((radical N (up φ f) ^ j : (Puiseux L K')ˣ) : Puiseux L K') := by
  by_cases hf : Based f
  · rw [radical_zpow hf, radical_zpow ((based_up_iff φ).2 hf), up_plunge, map_binomialSeries]
  · have hf' : ¬ Based (up φ f) := fun h => hf ((based_up_iff φ).1 h)
    rw [radical, dite_eq_right hf, radical, dite_eq_right hf', one_zpow, one_zpow, Units.val_one,
      Units.val_one, map_one]

/-! ### Matrices -/

section Projectors

variable {J m : Type} [Fintype J] [DecidableEq J] [DecidableEq m] {N : ℕ} [NeZero N]

theorem projector_map (ζ : K) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) :
    (projector ζ P j).map φ = projector (φ ζ) P j := by
  ext
  simp [projector, Matrix.sum_apply, Equiv.pmat_apply, apply_ite φ]

theorem projector_map_apply (ζ : K) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) (x y : m) :
    φ (projector ζ P j x y) = projector (φ ζ) P j x y := by
  rw [← projector_map φ ζ P j, Matrix.map_apply]

theorem up_charMatrix [Fintype m] [Fintype L] (ζ : K) (P : (J → ZMod N) → Perm m)
    (v : J → Puiseux L K) :
    (charMatrix ζ P v).map (up φ) = charMatrix (φ ζ) P (fun k => up φ (v k)) := by
  ext x y
  simp only [charMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, map_prod, map_pow, HahnSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, up_C, projector_map_apply]

end Projectors

section Frames

variable [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N] {Λ A : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype A] [DecidableEq A]

omit [CharZero K] [CharZero K'] [Fintype L] [DecidableEq L] in
theorem up_monomial (i : L → ℤ) :
    up φ ((monomial i : (Puiseux L K)ˣ) : Puiseux L K) =
      ((monomial i : (Puiseux L K')ˣ) : Puiseux L K') := by
  simp only [monomial, Units.val_mk, up_single, map_one]

omit [DecidableEq L] [NeZero N] [Fintype A] [DecidableEq A] in
theorem up_sheetRoot_zpow (ζ : K) (f : A → Puiseux L K) (s : A × ZMod N) (j : ℤ) :
    up φ ((sheetRoot N ζ f s ^ j : (Puiseux L K)ˣ) : Puiseux L K) =
      ((sheetRoot N (φ ζ) (fun a => up φ (f a)) s ^ j : (Puiseux L K')ˣ) : Puiseux L K') := by
  rw [sheetRoot, sheetRoot, up_radical_zpow, map_mul, up_C, map_neg, map_pow]

omit [DecidableEq L] in
theorem up_monomialFrame (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (f : A → Puiseux L K) :
    (monomialFrame ζ P f).map (up φ) = monomialFrame (φ ζ) P (fun a => up φ (f a)) := by
  rw [monomialFrame, monomialFrame, up_charMatrix]
  congr 1
  funext s
  simpa using up_sheetRoot_zpow φ ζ f s 1

omit [DecidableEq L] in
theorem up_monomialFrameInv (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (f : A → Puiseux L K) :
    (monomialFrameInv ζ P f).map (up φ) = monomialFrameInv (φ ζ) P (fun a => up φ (f a)) := by
  rw [monomialFrameInv, monomialFrameInv, up_charMatrix]
  congr 1
  funext s
  simpa using up_sheetRoot_zpow φ ζ f s (-1)

theorem up_transFrame (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    (transFrame ζ T a k).map (up φ) = transFrame (φ ζ) T a k := by
  rw [transFrame, transFrame, up_charMatrix]
  simp only [up_monomial]

theorem up_transFrameInv (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    (transFrameInv ζ T a k).map (up φ) = transFrameInv (φ ζ) T a k := by
  rw [transFrameInv, transFrameInv, up_charMatrix]
  simp only [up_monomial]

theorem up_rampFrame (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (f : A → Puiseux L K) (a : L) (k : ℤ) :
    (rampFrame ζ P T f a k).map (up φ) = rampFrame (φ ζ) P T (fun a => up φ (f a)) a k := by
  rw [rampFrame, rampFrame, Matrix.map_mul, up_monomialFrame, up_transFrame]

theorem up_rampFrameInv (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (f : A → Puiseux L K) (a : L) (k : ℤ) :
    (rampFrameInv ζ P T f a k).map (up φ) =
      rampFrameInv (φ ζ) P T (fun a => up φ (f a)) a k := by
  rw [rampFrameInv, rampFrameInv, Matrix.map_mul, up_monomialFrameInv, up_transFrameInv]

omit [Fintype L] [DecidableEq L] in
theorem map_up_slide (n : ℕ) (j : L) (f : Puiseux L K) :
    PowerSeries.map (up φ) (slide n j f) = slide n j (up φ f) := by
  ext k i
  rw [PowerSeries.coeff_map, coeff_up, coeff_coeff_slide, coeff_coeff_slide, coeff_up, map_mul,
    map_ratCast]

/-- An endpoint with its marked roots carried along `φ`. -/
def Endpoint.map (q : Endpoint L K A) : Endpoint L K' A :=
  ⟨q.var, fun a => up φ (q.root a), q.k⟩

theorem frameAt_map (e : L → ℕ+) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (q : Endpoint L K A) :
    (frameAt e ζ P T q).map (PowerSeries.map (up φ)) = frameAt e (φ ζ) P T (q.map φ) := by
  rw [frameAt, frameAt, Matrix.map_map, Endpoint.map, ← up_rampFrame]
  rw [Matrix.map_map]
  congr 1
  funext x
  exact map_up_slide φ _ _ x

theorem frameInvAt_map (e : L → ℕ+) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (q : Endpoint L K A) :
    (frameInvAt e ζ P T q).map (PowerSeries.map (up φ)) =
      frameInvAt e (φ ζ) P T (q.map φ) := by
  rw [frameInvAt, frameInvAt, Matrix.map_map, Endpoint.map, ← up_rampFrameInv]
  rw [Matrix.map_map]
  congr 1
  funext x
  exact map_up_slide φ _ _ x

end Frames

section Gates

variable {R R' : Type*} [CommRing R] [CommRing R'] (ψ : R →+* R')

theorem recentre_map (D : ℕ) (γ s : R) :
    (recentre D γ s).map ψ = recentre D (ψ γ) (ψ s) := by
  ext i j
  simp only [Matrix.map_apply, recentre_apply, map_mul, map_natCast, map_pow]

theorem taylorGate_map {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (D : ℕ)
    (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (γ s : R) :
    (taylorGate D Φ Ψ γ s).map ψ =
      taylorGate D (Φ.map (PowerSeries.map ψ)) (Ψ.map (PowerSeries.map ψ)) (ψ γ) (ψ s) := by
  rw [taylorGate, taylorGate, Matrix.map_mul, Matrix.map_mul, ← jetMat_map, ← jetMat_map,
    ← recentre_map]
  congr 2
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul,
    apply_ite ψ, map_one, map_zero]

end Gates

variable [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N] {Λ A : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype A] [DecidableEq A]

omit [CharZero K] [CharZero K'] [Fintype A] [DecidableEq A] in
theorem up_centre_ratio (e : L → ℕ+) (p q : Endpoint L K A) :
    up φ ((centre e q * (centre e p)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) =
      ((centre e (q.map φ) * (centre e (p.map φ))⁻¹ : (Puiseux L K')ˣ) : Puiseux L K') := by
  rw [centre_ratio, centre_ratio, up_monomial]
  rfl

/-- The gate over `K'` from the data carried along `φ` is the gate over `K` carried along
`φ`. -/
theorem up_rampGate (e : L → ℕ+) (D : ℕ) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (p q : Endpoint L K A) :
    (rampGate e D ζ P T p q).map (up φ) = rampGate e D (φ ζ) P T (p.map φ) (q.map φ) := by
  rw [rampGate, rampGate, centreGate, centreGate, taylorGate_map, frameAt_map, frameInvAt_map,
    map_sub, map_one, up_centre_ratio]

end

end SectionConjecture.LogBound.ScalarGates
