import SectionConjecture.LogBound.TateSeeds.TateStereo

/-!
# The split scalar line in prescribed markings

Fxstart 21–44 and [S] 8381–8426. Choose the row and the section over
the original ring, transport both to the indicated charts and specialize
them to the full finite paired panels. Inertia acts trivially on the
quotient even if the finite coinvariants have larger rank.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat PeriodBounds DigitWindows Matrix
open scoped Matrix

namespace TateRow

variable [Digit] {K L : Region} (equal : K.len = L.len)

/-- Keep the digit value while moving to the assigned band of the same width. -/
def relabel : Word K ≃+* Word L :=
  ZMod.ringEquivCongr (congrArg (Digit.val ^ ·) equal)

/-- The scalar quotient, read separately on the real and imaginary parts. -/
def read (m : ℕ) (q : Fin 2 → Word K) :
    CTag (Fin (m+1)) K →+ CTag Unit L :=
  AddMonoidHom.mk' (fun x j => relabel equal (DP.eval q (m := m) (fun i => x (i, j.2))))
    (by
      intro x y
      funext j
      change relabel equal (DP.eval q (m := m) ((fun i => x (i, j.2)) + fun i => y (i, j.2))) = _
      rw [map_add, map_add]
      rfl)

/-- The section in the chosen marking, on the very same pair of bands. -/
def lift (m : ℕ) (v : Fin 2 → Word K) :
    CTag Unit L →+ CTag (Fin (m+1)) K :=
  AddMonoidHom.mk' (fun y j => (relabel equal).symm (y ((), j.2)) * DP.pure m v j.1)
    (by
      intro y z
      funext j
      change (relabel equal).symm (y ((), j.2) + z ((), j.2)) * _ = _
      rw [map_add, add_mul]
      rfl)

/-- Splitting is preserved even when the binary monodromy reduces to zero. -/
theorem read_lift (m : ℕ) (q v : Fin 2 → Word K) (unit : q ⬝ᵥ v = 1) :
    (read equal m q).comp (lift equal m v) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro y
  funext ⟨u, b⟩
  let e := relabel equal
  change e (DP.eval q (m := m) (e.symm (y ((), b)) • DP.pure m v)) = y (u, b)
  rw [map_smul, DP.eval_pure, unit, one_pow, smul_eq_mul, mul_one, e.apply_symm_apply]

/-- Surjectivity for a full panel in the scalar page construction. -/
theorem read_surjective (m : ℕ) (q v : Fin 2 → Word K) (unit : q ⬝ᵥ v = 1) :
    Function.Surjective (read equal m q) := fun y =>
  ⟨lift equal m v y, DFunLike.congr_fun (read_lift equal m q v unit) y⟩

/-- The dual inclusion has the divided-power coefficients of the prescribed row. -/
theorem read_label (m : ℕ) (q v : Fin 2 → Word K) (unit : q ⬝ᵥ v = 1) :
    let D := PairedData.stereo (Fin (m+1)) K
    let B := PairedData.stereo Unit L
    ∀ y i b, (D.tr B (read equal m q) y (i, b)).val =
      (DP.eval q (m := m) (Pi.single i 1) * ((y ((), b)).val : Word K) : Word K).val := by
  obtain ⟨p, _, h, ht⟩ := tate_stereo equal m q v unit
  have hp : p = read equal m q := by
    apply AddMonoidHom.ext
    intro x
    funext ⟨u, b⟩
    apply ZMod.val_injective
    exact (h x b).trans (ZMod.ringEquivCongr_val (congrArg (Digit.val ^ ·) equal)
      (DP.eval q (m := m) fun i => x (i, b))).symm
  exact hp ▸ ht

/-- The two halves of a doubled matrix act independently. -/
theorem cop_part {I J : Type} [Fintype I] (M : Matrix J I (Word K)) (x : CTag I K) (b : Bool) :
    (fun j => cop M x (j, b)) = M *ᵥ (fun i => x (i, b)) := by
  funext j
  rw [cop, op_apply, ← mv_eq_mulVec, mv_dbl, mv_eq_mulVec]

/-- Changing the input marking acts contravariantly on the row. -/
theorem read_cop (m : ℕ) (q : Fin 2 → Word K) (M : DP.Mat (Word K)) :
    (read equal m q).comp (cop (DP.mat m M)) = read equal m (q ᵥ* M) := by
  apply AddMonoidHom.ext
  intro x
  funext ⟨u, b⟩
  change relabel equal (DP.eval q (m := m) (fun i => cop (DP.mat m M) x (i, b))) = _
  rw [cop_part, DP.eval_mat]
  rfl

/-- The chosen lift is covariant in its binary vector. -/
theorem cop_lift (m : ℕ) (v : Fin 2 → Word K) (M : DP.Mat (Word K)) :
    (cop (DP.mat m M)).comp (lift equal m v) = lift equal m (M *ᵥ v) := by
  apply AddMonoidHom.ext
  intro y
  funext ⟨i, b⟩
  have h := cop_part (DP.mat m M) (lift equal m v y) b
  change (fun j => cop (DP.mat m M) (lift equal m v y) (j, b)) =
    DP.mat m M *ᵥ ((relabel equal).symm (y ((), b)) • DP.pure m v) at h
  rw [mulVec_smul, DP.mat_pure] at h
  exact congrFun h i

variable {R : Type} [CommRing R] (f : R →+* Word K)

/-- Express the fixed covector in chart `g`, then specialize to the input band. -/
def row (q : Fin 2 → R) (g : (DP.Mat R)ˣ) : Fin 2 → Word K :=
  f ∘ (q ᵥ* (g⁻¹).val)

/-- Express the fixed section vector in the same chart. -/
def vector (v : Fin 2 → R) (g : (DP.Mat R)ˣ) : Fin 2 → Word K :=
  f ∘ (g.val *ᵥ v)

/-- The full matrix of a change of chart on the divided-power columns. -/
def changeMat (m : ℕ) (g h : (DP.Mat R)ˣ) :
    Matrix (Fin (m+1)) (Fin (m+1)) (Word K) :=
  DP.mat m ((h.val * (g⁻¹).val).map f)

/-- Primitivity holds on every chart after specialization. -/
theorem row_vector (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1) (g : (DP.Mat R)ˣ) :
    row f q g ⬝ᵥ vector f v g = 1 := by
  rw [row, vector, ← f.map_dotProduct, dotProduct_mulVec, vecMul_vecMul,
    Units.inv_mul, vecMul_one, unit, map_one]

/-- Transport the split quotient and its chosen section together. The transition
matrix need not be triangular in the two prescribed markings. -/
theorem change_marking (m : ℕ) (q v : Fin 2 → R) (g h : (DP.Mat R)ˣ) :
    (read equal m (row f q h)).comp (cop (changeMat f m g h)) = read equal m (row f q g) ∧
    (cop (changeMat f m g h)).comp (lift equal m (vector f v g)) =
      lift equal m (vector f v h) := by
  rw [changeMat, read_cop, cop_lift]
  constructor
  · apply congrArg (read equal m)
    funext i
    rw [row, ← f.map_vecMul, vecMul_vecMul, Units.inv_mul_cancel_left]
    rfl
  · apply congrArg (lift equal m)
    funext i
    rw [vector, ← f.map_mulVec, mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one]
    rfl

/-- The dual maps also split. The transpose of the full transition matrix
takes the included labels back to the first chart, in the opposite order. -/
theorem change_labels (m : ℕ) (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1) (g h : (DP.Mat R)ˣ) :
    let D := PairedData.stereo (Fin (m+1)) K
    let B := PairedData.stereo Unit L
    let inc := fun k => D.tr B (read equal m (row f q k))
    let proj := fun k => B.tr D (lift equal m (vector f v k))
    (proj g).comp (inc g) = AddMonoidHom.id _ ∧
      (cop (changeMat f m g h)ᵀ).comp (inc h) = inc g ∧
      (proj g).comp (cop (changeMat f m g h)ᵀ) = proj h := by
  intro D B inc proj
  obtain ⟨hr, hv⟩ := change_marking equal f m q v g h
  have hs := read_lift equal m _ _ (row_vector f q v unit g)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [proj, inc]
    rw [← PairedData.tr_comp, hs, PairedData.tr_id]
  · dsimp only [inc]
    rw [← PairedData.tr_cop K, ← PairedData.tr_comp, hr]
  · dsimp only [proj]
    rw [← PairedData.tr_cop K, ← PairedData.tr_comp, hv]

/-- Inertia may alter the section, but it acts trivially after projection.
The parameter can be any integral multiple of the chosen logarithm. -/
theorem read_inertia (m : ℕ) (N : DP.Mat R) (q : Fin 2 → R) (kill : q ᵥ* N = 0)
    (t : R) (g h : (DP.Mat R)ˣ) :
    (read equal m (row f q h)).comp
        (cop (DP.mat m ((h.val * (1 + t • N) * (g⁻¹).val).map f))) =
      read equal m (row f q g) := by
  rw [read_cop]
  apply congrArg (read equal m)
  funext i
  rw [row, ← f.map_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_vecMul q,
    Units.inv_mul, vecMul_one, vecMul_add, vecMul_one, vecMul_smul, kill, smul_zero, add_zero]
  rfl

end TateRow

end SectionConjecture.LogBound.SeedEstimates.CuspRoute

end
