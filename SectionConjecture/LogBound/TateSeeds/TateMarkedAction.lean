import Mathlib.RingTheory.Localization.FractionRing
import SectionConjecture.LogBound.TateSeeds.TateBinaryCharacter
import SectionConjecture.LogBound.TateSeeds.TateMarkedRow
import SectionConjecture.LogBound.TateSeeds.TateSpecialization

/-!
# Arithmetic marking on the full scalar source and its top quotient

Fxstart 21–44 and [S] 8361–8426. Descend the character from the
fraction field using the primitive section. At finite level use the
prescribed full matrix of the change of marking and its inverse
transpose on labels. Read the scalar factors on the relabelled band.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat Matrix
open scoped Matrix

/-- For a split quotient, the scalar computed over the fraction field already
belongs to the original ring. Evaluate the row on the chosen section. -/
theorem tate_binary_character_integral {R : Type} [CommRing R] [IsDomain R]
    (N A : DP.Mat R) (χ : Rˣ)
    (nz : N ≠ 0) (nil : N * N = 0)
    (conj : A * N = (χ : R) • (N * A))
    (det : A.det = (↑(χ⁻¹) : R))
    (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1) (kill : q ᵥ* N = 0) :
    ∃ ψ : R, q ᵥ* A = ψ • q ∧ ψ ^ 2 = (↑(χ⁻¹) : R) ^ 2 := by
  let f := algebraMap R (FractionRing R)
  have inj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  let χ' : (FractionRing R)ˣ := Units.map f.toMonoidHom χ
  have hnz : N.map f ≠ 0 := by
    intro h
    apply nz
    apply Matrix.map_injective inj
    exact h.trans (Matrix.map_zero _ (map_zero f)).symm
  have hnil : N.map f * N.map f = 0 := by
    rw [← Matrix.map_mul, nil, Matrix.map_zero _ (map_zero f)]
  have hconj : A.map f * N.map f = (χ' : FractionRing R) • (N.map f * A.map f) := by
    rw [← Matrix.map_mul, conj, ← Matrix.map_mul]
    ext i j
    change f ((χ : R) * ((N * A) i j)) = f (χ : R) * f ((N * A) i j)
    exact map_mul f _ _
  have hdet : (A.map f).det = (↑(χ'⁻¹) : FractionRing R) := by
    change (f.mapMatrix A).det = f (↑(χ⁻¹) : R)
    rw [← f.map_det, det]
  have hunit : (f ∘ q) ⬝ᵥ (f ∘ v) = 1 := by
    rw [← f.map_dotProduct, unit, map_one]
  have hnq : f ∘ q ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at hunit
    exact zero_ne_one hunit
  have hkill : (f ∘ q) ᵥ* N.map f = 0 := by
    funext i
    simp only [← f.map_vecMul, kill, Pi.zero_apply, map_zero]
  obtain ⟨α, hα, hsquare⟩ :=
    tate_binary_character (N.map f) (A.map f) χ' hnz hnil hconj hdet (f ∘ q) hnq hkill
  have hrow : f ∘ (q ᵥ* A) = α • (f ∘ q) := by
    rw [← hα]
    funext i
    exact f.map_vecMul A q i
  let ψ := (q ᵥ* A) ⬝ᵥ v
  have hψ : f ψ = α := by
    dsimp only [ψ]
    rw [f.map_dotProduct, hrow, smul_dotProduct, hunit, smul_eq_mul, mul_one]
  refine ⟨ψ, ?_, ?_⟩
  · funext i
    apply inj
    simp only [f.map_vecMul, hα, Pi.smul_apply, smul_eq_mul, map_mul, hψ, Function.comp_apply]
  · apply inj
    rw [map_pow, map_pow, hψ]
    exact hsquare

/-- Normalize one nonzero row of the square-zero operator over the valuation
ring. This chooses a primitive covector and a section once for all levels. -/
theorem tate_primitive_row {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (N : DP.Mat R) (nz : N ≠ 0) (nil : N * N = 0) :
    ∃ q v : Fin 2 → R, q ⬝ᵥ v = 1 ∧ q ᵥ* N = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, N i ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext fun i j => congrFun (h i) j)
  have normal : ∃ (a : R) (q v : Fin 2 → R), N i = a • q ∧ q ⬝ᵥ v = 1 := by
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (N i 0) (N i 1)
    · refine ⟨N i 0, ![1, c], ![1, 0], ?_, ?_⟩
      · funext j
        fin_cases j <;> simp [hc]
      · simp [dotProduct, Fin.sum_univ_two]
    · refine ⟨N i 1, ![c, 1], ![0, 1], ?_, ?_⟩
      · funext j
        fin_cases j <;> simp [hc]
      · simp [dotProduct, Fin.sum_univ_two]
  obtain ⟨a, q, v, eq, unit⟩ := normal
  have ha : a ≠ 0 := fun h => hi (by rw [eq, h, zero_smul])
  have kill : N i ᵥ* N = 0 := congrArg (fun M : DP.Mat R => M i) nil
  rw [eq, smul_vecMul] at kill
  exact ⟨q, v, unit, (smul_eq_zero.mp kill).resolve_left ha⟩

end SectionConjecture.LogBound.SeedEstimates.CuspRoute

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat PeriodBounds DigitWindows Matrix
open scoped Matrix

namespace TateRow

variable [Digit] {K L : Region} (equal : K.len = L.len)
variable {R : Type} [CommRing R] (f : R →+* Word K)

/-- Multiplication of both parts of the scalar wire by the indicated element. -/
def scale (c : Word L) : CTag Unit L →+ CTag Unit L :=
  cop (c • (1 : Matrix Unit Unit (Word L)))

/-- Each component gets the same scalar. -/
theorem scale_apply (c : Word L) (x : CTag Unit L) (b : Bool) :
    scale c x ((), b) = c * x ((), b) := by
  have h := cop_part (c • (1 : Matrix Unit Unit (Word L))) x b
  rw [smul_mulVec, one_mulVec] at h
  exact congrFun h ()

/-- The matrix of the twisted action from the source marking to the target marking. -/
def action (a : ℕ) (A : DP.Mat R) (χ : Rˣ) (g h : (DP.Mat R)ˣ) :
    Matrix (Fin (2*a+1)) (Fin (2*a+1)) (Word K) :=
  f (χ : R) ^ a • DP.mat (2*a) ((h.val * A * (g⁻¹).val).map f)

/-- Factor off both changes of basis from the arithmetic action. -/
theorem eval_action (a : ℕ) (A : DP.Mat R) (χ : Rˣ) (q : Fin 2 → R)
    (g h : (DP.Mat R)ˣ) (x : DP.Col (2*a) (Word K)) :
    DP.eval (row f q h) (m := 2*a) (action f a A χ g h *ᵥ x) =
      DP.eval (f ∘ q) (m := 2*a) (f (χ : R) ^ a •
        (DP.mat (2*a) (A.map f) *ᵥ (DP.mat (2*a) ((g⁻¹).val.map f) *ᵥ x))) := by
  have back : row f q h ᵥ* h.val.map f = f ∘ q := by
    funext i
    rw [row, ← f.map_vecMul, vecMul_vecMul, Units.inv_mul, vecMul_one]
    rfl
  rw [action, Matrix.map_mul, Matrix.map_mul, DP.mat_mul, DP.mat_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_smul, DP.eval_mat, back, map_smul]

/-- Pulling a scalar label back along a scalar multiplication uses the same factor. -/
theorem tr_scale (c : Word L) :
    (PairedData.stereo Unit L).tr (PairedData.stereo Unit L) (scale c) = scale c := by
  rw [scale, PairedData.tr_cop, transpose_smul, transpose_one]

/-- Inverse scalar factors on the labels cancel pointwise on both parts. -/
theorem scale_cancel (c d : Word L) (one : c * d = 1) (y : CTag Unit L) :
    scale c (scale d y) = y := by
  funext ⟨u, b⟩
  rw [scale_apply, scale_apply, ← mul_assoc, one, one_mul]

variable [IsDomain R]

/-- The map on the actual finite wires induced by the twisted action. The
binary character is determined over the domain before going to the band. -/
theorem wire_action (a : ℕ) (N A : DP.Mat R) (χ : Rˣ)
    (nz : N ≠ 0) (nil : N * N = 0)
    (conj : A * N = (χ : R) • (N * A)) (det : A.det = (↑(χ⁻¹) : R))
    (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1) (kill : q ᵥ* N = 0)
    (g h : (DP.Mat R)ˣ) :
    (read equal (2*a) (row f q h)).comp (cop (action f a A χ g h)) =
      (scale (relabel equal (f (↑(χ⁻¹) : R) ^ a))).comp (read equal (2*a) (row f q g)) := by
  obtain ⟨ψ, quot, square⟩ :=
    tate_binary_character_integral N A χ nz nil conj det q v unit kill
  have ht := (tate_specialization a q v unit A χ ψ quot square f).2
  have row_g : (f ∘ q) ᵥ* (g⁻¹).val.map f = row f q g := by
    funext i
    exact (f.map_vecMul _ _ _).symm
  apply AddMonoidHom.ext
  intro x
  funext ⟨u, b⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, scale_apply]
  change relabel equal (DP.eval (row f q h) (m := 2*a)
    (fun i => cop (action f a A χ g h) x (i, b))) = _
  rw [cop_part, eval_action, ht, DP.eval_mat, row_g, map_mul]
  rfl

/-- The two markings on the top line. Starting with the chosen section
gives the wire factor χ^(-a) after projection. The forward label factor χ^a
is characterized by pullback along the transpose of the full action. -/
theorem marked_action (a : ℕ) (N A : DP.Mat R) (χ : Rˣ)
    (nz : N ≠ 0) (nil : N * N = 0)
    (conj : A * N = (χ : R) • (N * A)) (det : A.det = (↑(χ⁻¹) : R))
    (q v : Fin 2 → R) (unit : q ⬝ᵥ v = 1) (kill : q ᵥ* N = 0)
    (g h : (DP.Mat R)ˣ) :
    let D := PairedData.stereo (Fin (2*a+1)) K
    let B := PairedData.stereo Unit L
    let π := fun k => read equal (2*a) (row f q k)
    let M := action f a A χ g h
    ((π h).comp (cop M)).comp (lift equal (2*a) (vector f v g)) =
        scale (relabel equal (f (↑(χ⁻¹) : R) ^ a)) ∧
      ∀ y, cop Mᵀ (D.tr B (π h) (scale (relabel equal (f (χ : R) ^ a)) y)) =
        D.tr B (π g) y := by
  intro D B π M
  have hw := wire_action equal f a N A χ nz nil conj det q v unit kill g h
  constructor
  · dsimp only [π, M]
    rw [hw, AddMonoidHom.comp_assoc, read_lift equal _ _ _ (row_vector f q v unit g),
      AddMonoidHom.comp_id]
  · have dual : (cop Mᵀ).comp (D.tr B (π h)) =
        (D.tr B (π g)).comp (scale (relabel equal (f (↑(χ⁻¹) : R) ^ a))) := by
      rw [← PairedData.tr_cop K, ← tr_scale, ← PairedData.tr_comp, ← PairedData.tr_comp]
      exact congrArg (D.tr B) hw
    intro y
    have ht := DFunLike.congr_fun dual (scale (relabel equal (f (χ : R) ^ a)) y)
    have hχ : relabel equal (f (↑(χ⁻¹) : R) ^ a) * relabel equal (f (χ : R) ^ a) = 1 := by
      rw [← map_mul, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, map_one]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, scale_cancel _ _ hχ] at ht
    exact ht

/-- Reduction to equal-width bands commutes with the digit identification,
including when the two offsets differ. -/
theorem relabel_reduce (z : ℤ_[Digit.val]) :
    relabel equal (PadicInt.toZModPow K.len z) = PadicInt.toZModPow L.len z := by
  have aux (k l : ℕ) (e : k = l) :
      ZMod.ringEquivCongr (congrArg (Digit.val ^ ·) e) (PadicInt.toZModPow k z) =
        PadicInt.toZModPow l z := by
    subst l
    apply ZMod.val_injective
    rw [ZMod.ringEquivCongr_val]
  exact aux _ _ equal

/-- For the prescribed integral frame shift, `copP` moves the full panel.
Read after shifting and lift before shifting using the same two markings. -/
theorem padic_shift (m : ℕ) (q v : Fin 2 → ℤ_[Digit.val])
    (g h : (DP.Mat ℤ_[Digit.val])ˣ)
    (S : Matrix (Fin (m+1)) (Fin (m+1)) ℤ_[Digit.val])
    (shift : S = DP.mat m (h.val * (g⁻¹).val)) :
    let r := PadicInt.toZModPow (p := Digit.val) K.len
    (read equal m (row r q h)).comp (copP K S) = read equal m (row r q g) ∧
      (copP K S).comp (lift equal m (vector r v g)) = lift equal m (vector r v h) := by
  rw [copP_eq, shift, dropP, ← DP.mat_map]
  exact change_marking equal _ m q v g h

/-- Read the prescribed integral matrix on the actual finite page. The wire
map is `copP` and the forward label map is `ccontra` of its reduction.
Only the output band length appears in the two scalar factors. -/
theorem padic_action (a : ℕ) (N A : DP.Mat ℤ_[Digit.val]) (χ : ℤ_[Digit.val]ˣ)
    (nz : N ≠ 0) (nil : N * N = 0)
    (conj : A * N = (χ : ℤ_[Digit.val]) • (N * A))
    (det : A.det = (↑(χ⁻¹) : ℤ_[Digit.val]))
    (q v : Fin 2 → ℤ_[Digit.val]) (unit : q ⬝ᵥ v = 1) (kill : q ᵥ* N = 0)
    (g h : (DP.Mat ℤ_[Digit.val])ˣ)
    (T : GL (Fin (2*a+1)) ℤ_[Digit.val])
    (transport : T.val = (χ : ℤ_[Digit.val]) ^ a • DP.mat (2*a) (h.val * A * (g⁻¹).val)) :
    let r := PadicInt.toZModPow (p := Digit.val) K.len
    let s := PadicInt.toZModPow (p := Digit.val) L.len
    let D := PairedData.stereo (Fin (2*a+1)) K
    let B := PairedData.stereo Unit L
    let π := fun k => read equal (2*a) (row r q k)
    (π h).comp (copP K T.val) = (scale (s (↑(χ⁻¹) : ℤ_[Digit.val]) ^ a)).comp (π g) ∧
      ∀ y, ccontra (Word K) (GeneralLinearGroup.map r T) (D.tr B (π g) y) =
        D.tr B (π h) (scale (s (χ : ℤ_[Digit.val]) ^ a) y) := by
  intro r s D B π
  have ht : dropP K T.val = action r a A χ g h := by
    rw [transport, action, DP.mat_map]
    ext i j
    exact (map_mul r _ _).trans (congrArg (· * _) (map_pow r _ a))
  have scalar (z : ℤ_[Digit.val]) : relabel equal (r z ^ a) = s z ^ a := by
    rw [map_pow, relabel_reduce]
  constructor
  · have hw := wire_action equal r a N A χ nz nil conj det q v unit kill g h
    rw [copP_eq, ht]
    rw [scalar] at hw
    exact hw
  · intro y
    have hd := (marked_action equal r a N A χ nz nil conj det q v unit kill g h).2 y
    rw [scalar] at hd
    let U := GeneralLinearGroup.map r T
    apply (ccontra (Word K) U).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = ((ccontra (Word K) U)⁻¹) _
    rw [← map_inv, ccontra_cop, inv_inv, show U.val = action r a A χ g h from ht]
    exact hd.symm

end TateRow

end SectionConjecture.LogBound.SeedEstimates.CuspRoute

end
