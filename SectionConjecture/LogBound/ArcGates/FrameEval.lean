import SectionConjecture.LogBound.ArcGates.EvalGate
import SectionConjecture.LogBound.ArcGates.SliceZero
import SectionConjecture.LogBound.ArcGates.Additive

/-!
# The evaluated arc frames

Bridge item (3) for the arc gates (`#542`, R5), continued. The arc frames are products of
character matrices at the moving root `z` and the sheet radicals. Evaluated in the variables
of `L` with `y` kept formal, and sent to `ℂ` by a ring homomorphism `ι` (the identity at the
archimedean place, `LocalUltralimit.ι` at a receiver), they are openai/math's products of
character matrices at the evaluated roots.

* `C_mem_yAbsRing`, `lift_mem_yAbsRing`, `yVar_mem_yAbsRing` and `yEval_C`, `yEval_lift`,
  `yEval_yVar`: the basic series.
* `yAbsAlg`, `yEvalA`: `yAbsRing σ z` as a `K`-subalgebra, and `yEval` on it.
* `charMatrix_map_algHom`, `characterMatrix_map_ringHom`: character matrices commute with
  algebra maps.
* `ArcRootsConverge`: the roots of the frame at a centre and their inverses have `y`-slices
  converging absolutely at `z`.
* `yEvalM_arcFrame`, `yEvalM_arcFrameInv`: the evaluated frames.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open HahnSeries (C)
open OAI.Analysis.Fourier (characterMatrix)
open ScalarGates
open Equiv (Perm)

set_option autoImplicit false

/-! ### Character matrices and algebra maps -/

section Characters

variable {N : ℕ} [NeZero N] {J m : Type} [Fintype J] [DecidableEq J] [DecidableEq m]

/-- An algebra map sends helper-2's character matrix to the character matrix of the images. -/
theorem charMatrix_map_algHom {F A B : Type*} [Field F] [CommSemiring A] [Algebra F A]
    [CommSemiring B] [Algebra F B] (g : A →ₐ[F] B) (ζ : F) (P : (J → ZMod N) → Perm m)
    (v : J → A) : (charMatrix ζ P v).map g = charMatrix ζ P (fun k => g (v k)) := by
  rw [charMatrix, charMatrix]
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_prod, map_pow, AlgHom.commutes]

/-- A ring map compatible with the scalars sends openai/math's character matrix to the
character matrix of the images. -/
theorem characterMatrix_map_ringHom {A B : Type*} [CommSemiring A] [Algebra ℂ A]
    [CommSemiring B] [Algebra ℂ B] (g : A →+* B)
    (hg : ∀ x, g (algebraMap ℂ A x) = algebraMap ℂ B x) (ζ : ℂ)
    (P : (J → ZMod N) → Perm m) (v : J → A) :
    (characterMatrix ζ P v).map g = characterMatrix ζ P (fun k => g (v k)) := by
  rw [characterMatrix, characterMatrix]
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_prod, map_pow, hg]

end Characters

variable {L K : Type} [Fintype L] [Field K] {W : Type} [NormedField W]
  (σ : K →+* W) (z : L → W)

/-! ### The basic series -/

theorem C_mem_yAbsRing (x : K) : (C x : Puiseux (Option L) K) ∈ yAbsRing σ z :=
  ⟨yNonneg_of_aground (aground_C x), fun k => by
    rw [ySlice_C]
    split_ifs
    · exact absolute_C x
    · exact absolute_zero⟩

theorem lift_mem_yAbsRing {F : Puiseux L K} (hF : Absolute σ z F) : lift F ∈ yAbsRing σ z :=
  ⟨yNonneg_lift F, fun k => by
    rw [ySlice_lift]
    split_ifs
    · exact hF
    · exact absolute_zero⟩

theorem yVar_mem_yAbsRing : (yVar : Puiseux (Option L) K) ∈ yAbsRing σ z :=
  ⟨yNonneg_of_aground based_yVar.aground, fun k => by
    rw [ySlice_yVar]
    split_ifs
    · exact absolute_one
    · exact absolute_zero⟩

/-- The slice `y = 0` of a series of `yAbsRing σ z` converges absolutely. -/
theorem absolute_ySlice_zero {F : Puiseux (Option L) K} (hF : F ∈ yAbsRing σ z) :
    Absolute σ z (ySlice 0 F) := by
  simpa using hF.2 0

/-! ### The subalgebra -/

/-- `yAbsRing σ z` as a `K`-subalgebra. -/
def yAbsAlg : Subalgebra K (Puiseux (Option L) K) :=
  { yAbsRing σ z with
    algebraMap_mem' := fun x => by
      simpa [HahnSeries.algebraMap_apply] using C_mem_yAbsRing σ z x }

theorem mem_yAbsAlg {F : Puiseux (Option L) K} : F ∈ yAbsAlg σ z ↔ F ∈ yAbsRing σ z :=
  Iff.rfl

section Eval

variable [CompleteSpace W]

theorem yEval_C (x : K) :
    yEval σ z ⟨C x, C_mem_yAbsRing σ z x⟩ = PowerSeries.C (σ x) := by
  ext k
  rw [coeff_yEval, ySlice_C, PowerSeries.coeff_C]
  split_ifs
  · exact eval_C x
  · exact eval_zero

theorem yEval_lift {F : Puiseux L K} (hF : Absolute σ z F) :
    yEval σ z ⟨lift F, lift_mem_yAbsRing σ z hF⟩ = PowerSeries.C (eval σ z F) := by
  ext k
  rw [coeff_yEval, ySlice_lift, PowerSeries.coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, eval_zero]

theorem yEval_yVar : yEval σ z ⟨yVar, yVar_mem_yAbsRing σ z⟩ = PowerSeries.X := by
  ext k
  rw [coeff_yEval, ySlice_yVar, PowerSeries.coeff_X]
  split_ifs
  · exact eval_one
  · exact eval_zero

/-- The constant coefficient of the evaluation is the value of the slice `y = 0`. -/
theorem constantCoeff_yEval (F : yAbsRing σ z) :
    PowerSeries.constantCoeff (yEval σ z F) = eval σ z (ySlice 0 F.val) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_yEval, Nat.cast_zero]

/-! ### Evaluation on the subalgebra -/

/-- `yEval` on the subalgebra. -/
def yEvalA : yAbsAlg σ z →+* PowerSeries W where
  toFun F := yEval σ z ⟨F.1, F.2⟩
  map_one' := (yEval σ z).map_one
  map_mul' F G := (yEval σ z).map_mul ⟨F.1, F.2⟩ ⟨G.1, G.2⟩
  map_zero' := (yEval σ z).map_zero
  map_add' F G := (yEval σ z).map_add ⟨F.1, F.2⟩ ⟨G.1, G.2⟩

theorem yEvalA_algebraMap (x : K) :
    yEvalA σ z (algebraMap K (yAbsAlg σ z) x) = PowerSeries.C (σ x) := by
  have h : (algebraMap K (Puiseux (Option L) K) x) = C x := by
    simp [HahnSeries.algebraMap_apply]
  change yEval σ z ⟨algebraMap K (Puiseux (Option L) K) x, _⟩ = _
  simp_rw [h]
  exact yEval_C σ z x

end Eval

/-! ### The arc frames -/

section Frames

variable [CharZero K] (N : ℕ) [NeZero N] {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ]
  [DecidableEq Λ] (ζ : K) (c : (Puiseux L K)ˣ) (mon : A → Puiseux L K) (deg : A → ℕ)

/-- The roots of the frame at the centre `c` and their inverses have `y`-slices converging
absolutely at `z`, and so do the marked monomials. -/
structure ArcRootsConverge : Prop where
  root : (zAt N c : Puiseux (Option L) K) ∈ yAbsRing σ z
  root_inv : (↑(zAt N c)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z
  sheet : ∀ s, (sheetRoot N ζ (arcRoot N c mon deg) s : Puiseux (Option L) K) ∈ yAbsRing σ z
  sheet_inv : ∀ s,
    (↑(sheetRoot N ζ (arcRoot N c mon deg) s)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z
  marked : ∀ a, Absolute σ z (mon a)

variable {σ z N ζ c mon deg} (h : ArcRootsConverge σ z N ζ c mon deg)
  (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)

/-- The frame at the centre, over the subalgebra `yAbsAlg σ z`. -/
def arcFrameA : Matrix Λ Λ (yAbsAlg σ z) :=
  charMatrix ζ P (fun s => (⟨_, h.sheet s⟩ : yAbsAlg σ z)) *
    charMatrix ζ T (fun _ => (⟨_, h.root⟩ : yAbsAlg σ z))

/-- The inverse frame at the centre, over the subalgebra `yAbsAlg σ z`. -/
def arcFrameInvA : Matrix Λ Λ (yAbsAlg σ z) :=
  charMatrix ζ T (fun _ => (⟨_, h.root_inv⟩ : yAbsAlg σ z)) *
    charMatrix ζ P (fun s => (⟨_, h.sheet_inv s⟩ : yAbsAlg σ z))

theorem arcFrameA_map : (arcFrameA h P T).map (yAbsAlg σ z).val = arcFrame ζ P T c mon deg := by
  rw [arcFrameA, Matrix.map_mul, charMatrix_map_algHom, charMatrix_map_algHom]
  rfl

theorem arcFrameInvA_map :
    (arcFrameInvA h P T).map (yAbsAlg σ z).val = arcFrameInv ζ P T c mon deg := by
  rw [arcFrameInvA, Matrix.map_mul, charMatrix_map_algHom, charMatrix_map_algHom]
  rfl

include h in
theorem arcFrame_mem_yAbsRing (x y : Λ) : arcFrame ζ P T c mon deg x y ∈ yAbsRing σ z := by
  rw [← arcFrameA_map h P T]
  exact (arcFrameA h P T x y).2

include h in
theorem arcFrameInv_mem_yAbsRing (x y : Λ) :
    arcFrameInv ζ P T c mon deg x y ∈ yAbsRing σ z := by
  rw [← arcFrameInvA_map h P T]
  exact (arcFrameInvA h P T x y).2

variable [CompleteSpace W] (ι : W →+* ℂ)

omit [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ] in
theorem yEvalM_eq_map {M : Matrix Λ Λ (yAbsAlg σ z)} {F : Matrix Λ Λ (Puiseux (Option L) K)}
    (hM : M.map (yAbsAlg σ z).val = F) (hF : ∀ x y, F x y ∈ yAbsRing σ z) :
    yEvalM σ z F hF = M.map (yEvalA σ z) := by
  subst hM
  rfl

omit [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] [Fintype Λ] in
theorem map_yEvalA_charMatrix {J : Type} [Fintype J] [DecidableEq J] {M : ℕ} [NeZero M]
    (Q : (J → ZMod M) → Perm Λ) (v : J → yAbsAlg σ z) :
    ((charMatrix ζ Q v).map (yEvalA σ z)).map (PowerSeries.map ι) =
      characterMatrix (ι (σ ζ)) Q (fun k => PowerSeries.map ι (yEvalA σ z (v k))) := by
  rw [Matrix.map_map]
  refine charMatrix_map_ringHom ((PowerSeries.map ι).comp (yEvalA σ z)) (ι.comp σ) (fun x => ?_)
    ζ Q v
  rw [RingHom.comp_apply, yEvalA_algebraMap, PowerSeries.map_C, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.comp_apply]

/-- **The evaluated frame**: openai/math's product of character matrices at the evaluated
sheet radicals and moving root. -/
theorem yEvalM_arcFrame (hF : ∀ x y, arcFrame ζ P T c mon deg x y ∈ yAbsRing σ z) :
    (yEvalM σ z _ hF).map (PowerSeries.map ι) =
      characterMatrix (ι (σ ζ)) P (fun s => PowerSeries.map ι (yEval σ z ⟨_, h.sheet s⟩)) *
        characterMatrix (ι (σ ζ)) T (fun _ => PowerSeries.map ι (yEval σ z ⟨_, h.root⟩)) := by
  rw [yEvalM_eq_map (arcFrameA_map h P T) hF, arcFrameA, Matrix.map_mul, Matrix.map_mul,
    map_yEvalA_charMatrix, map_yEvalA_charMatrix]
  rfl

/-- **The evaluated inverse frame.** -/
theorem yEvalM_arcFrameInv (hF : ∀ x y, arcFrameInv ζ P T c mon deg x y ∈ yAbsRing σ z) :
    (yEvalM σ z _ hF).map (PowerSeries.map ι) =
      characterMatrix (ι (σ ζ)) T (fun _ => PowerSeries.map ι (yEval σ z ⟨_, h.root_inv⟩)) *
        characterMatrix (ι (σ ζ)) P
          (fun s => PowerSeries.map ι (yEval σ z ⟨_, h.sheet_inv s⟩)) := by
  rw [yEvalM_eq_map (arcFrameInvA_map h P T) hF, arcFrameInvA, Matrix.map_mul, Matrix.map_mul,
    map_yEvalA_charMatrix, map_yEvalA_charMatrix]
  rfl

end Frames

end

end SectionConjecture.LogBound.ArcGates
