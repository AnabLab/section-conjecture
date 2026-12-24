import SectionConjecture.LogBound.ArcGates.FrameEval
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RootExpansions

/-!
# The evaluated arc gate is openai/math's transition matrix

Bridge item (4) for the arc gates (`#542`, R5). Let `p, q` be two centres of the arc in the
coordinate `i`, and let `a, b` be openai/math's endpoint roots (`EndpointRoots`) at the
evaluated centres. Suppose that

* the roots of the frames converge (`ArcRootsConverge`);
* the evaluated moving root at a centre is the endpoint root `r i`;
* the evaluated marked monomial `mon e` is the product of the other endpoint roots, and
  `deg e = e i`;
* the evaluated sheet radicals at a centre are the endpoint roots `w`.

Then the evaluated arc gate, sent to `ℂ` by `ι`, with its ports reordered, is openai/math's
`transitionMatrix` from `a.expand` to `b.expand`, up to the rescaling of the jets
`diag(c^k)` between the multiplicative and the additive displacement
(`arcGate_transition`).

The roots are identified through openai/math's uniqueness of power roots with a given
constant coefficient (`EndpointRoots.Good.v_eq`, `w_eq`); the constant coefficients come from
the slice `y = 0` (`ySlice_zero_zAt`, `ySlice_zero_sheetRoot`).
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod map_monoEval)
open OAI.Analysis.Fourier (characterMatrix)
open OAI.LinearAlgebra.Matrix (truncatedMul translateJet)
open HahnSeries (C)
open ScalarGates
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### Power series and monomials -/

theorem rescale_C' {R : Type*} [CommSemiring R] (a x : R) :
    PowerSeries.rescale a (PowerSeries.C x) = PowerSeries.C x := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem constantCoeff_rescale {R : Type*} [CommSemiring R] (a : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem constantCoeff_map' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (φ : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map f φ) = f (PowerSeries.constantCoeff φ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem rescale_rescale_inv {β : ℂ} (hβ : β ≠ 0) (f : PowerSeries ℂ) :
    PowerSeries.rescale β (PowerSeries.rescale β⁻¹ f) = f := by
  rw [PowerSeries.rescale_rescale, inv_mul_cancel₀ hβ, PowerSeries.rescale_one, RingHom.id_apply]

theorem rescale_inv_rescale {β : ℂ} (hβ : β ≠ 0) (f : PowerSeries ℂ) :
    PowerSeries.rescale β⁻¹ (PowerSeries.rescale β f) = f := by
  rw [PowerSeries.rescale_rescale, mul_inv_cancel₀ hβ, PowerSeries.rescale_one, RingHom.id_apply]

/-- A monomial splits off the power of one coordinate. -/
theorem monoEval_eq_update {Q R : Type*} [Fintype Q] [DecidableEq Q] [CommMonoid R]
    (m : Q →₀ ℕ) (x : Q → R) (i : Q) :
    monoEval m x = monoEval m (Function.update x i 1) * x i ^ m i := by
  rw [monoEval_prod, monoEval_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, one_pow, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-! ### Values of the centres -/

variable {L K : Type} [Fintype L] [Field K] {W : Type} [NormedField W]
  {σ : K →+* W} {z : L → W}

theorem absolute_pow {F : Puiseux L K} (hF : Absolute σ z F) (n : ℕ) : Absolute σ z (F ^ n) :=
  (absoluteRing σ z).pow_mem hF n

theorem eval_pow' [CompleteSpace W] {F : Puiseux L K} (hF : Absolute σ z F) (n : ℕ) :
    eval σ z (F ^ n) = eval σ z F ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, eval_mul (absolute_pow hF n) hF, ih, pow_succ]

variable [CharZero K]

theorem ySlice_zero_yRoot_inv (N : ℕ) :
    ySlice 0 (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) = 1 := by
  have h1 : YNonneg (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) :=
    yNonneg_of_mem (by simpa using yRoot_zpow_mem (L := L) (K := K) N (-1))
  have h := ySlice_zero_mul h1 (yNonneg_yRoot N)
  rw [Units.inv_mul, ySlice_zero_yRoot, mul_one] at h
  rw [← h]
  simpa using ySlice_one (L := L) (K := K) 0

theorem ySlice_zero_zAt_inv (N : ℕ) (c : (Puiseux L K)ˣ) :
    ySlice 0 (↑(zAt N c)⁻¹ : Puiseux (Option L) K) = ↑c⁻¹ := by
  rw [zAt_inv_val, ySlice_zero_mul (yNonneg_lift _)
    (yNonneg_of_mem (by simpa using yRoot_zpow_mem (L := L) (K := K) N (-1))),
    ySlice_zero_lift, ySlice_zero_yRoot_inv, mul_one]

section Generic

variable {N : ℕ} {A : Type} {ζ : K} {γ : (Puiseux L K)ˣ} {mon : A → Puiseux L K}
  {deg : A → ℕ}

theorem ArcRootsConverge.absolute_root (h : ArcRootsConverge σ z N ζ γ mon deg) :
    Absolute σ z (γ : Puiseux L K) := by
  simpa [ySlice_zero_zAt] using absolute_ySlice_zero σ z h.root

theorem ArcRootsConverge.absolute_root_inv (h : ArcRootsConverge σ z N ζ γ mon deg) :
    Absolute σ z ((γ⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
  simpa [ySlice_zero_zAt_inv] using absolute_ySlice_zero σ z h.root_inv

theorem ArcRootsConverge.absolute_pow (h : ArcRootsConverge σ z N ζ γ mon deg) (n : ℕ) :
    Absolute σ z ((γ ^ n : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [Units.val_pow_eq_pow_val]
  exact ArcGates.absolute_pow h.absolute_root n

theorem ArcRootsConverge.absolute_pow_inv (h : ArcRootsConverge σ z N ζ γ mon deg) (n : ℕ) :
    Absolute σ z (((γ ^ n)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  exact ArcGates.absolute_pow h.absolute_root_inv n

/-! ### The evaluated roots -/

section Roots

variable [CompleteSpace W] (ι : W →+* ℂ) (h : ArcRootsConverge σ z N ζ γ mon deg)

include h in
theorem map_yEval_zAt_pow [NeZero N] :
    PowerSeries.map ι (yEval σ z ⟨_, h.root⟩) ^ N =
      PowerSeries.C (ι (eval σ z γ) ^ N) * (1 + PowerSeries.X) := by
  have hγ := h.absolute_root
  have e : (⟨_, h.root⟩ : yAbsRing σ z) ^ N =
      ⟨lift ((γ : Puiseux L K) ^ N), lift_mem_yAbsRing σ z (ArcGates.absolute_pow hγ N)⟩ *
        (1 + ⟨yVar, yVar_mem_yAbsRing σ z⟩) := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, Subring.coe_add, Subring.coe_one]
    exact zAt_pow N γ
  rw [← map_pow, ← map_pow, e, map_mul, map_add, map_one,
    yEval_lift σ z (ArcGates.absolute_pow hγ N), yEval_yVar, map_mul,
    map_add, map_one, PowerSeries.map_C, PowerSeries.map_X, eval_pow' hγ, map_pow]

include h in
theorem map_yEval_sheetRoot_pow [NeZero N] (hB : ∀ a, Based (arcRoot N γ mon deg a))
    (s : A × ZMod N) :
    PowerSeries.map ι (yEval σ z ⟨_, h.sheet s⟩) ^ N =
      1 - PowerSeries.C (ι (σ ζ) ^ (-s.2).val) *
        (PowerSeries.C (ι (eval σ z (mon s.1))) *
          PowerSeries.map ι (yEval σ z ⟨_, h.root⟩) ^ deg s.1) := by
  have hB' : Based (C (-(ζ ^ (-s.2).val)) * arcRoot N γ mon deg s.1) :=
    (hB s.1).mul_left (aground_C _)
  have e : (⟨_, h.sheet s⟩ : yAbsRing σ z) ^ N =
      1 + ⟨C (-(ζ ^ (-s.2).val)), C_mem_yAbsRing σ z _⟩ *
        (⟨lift (mon s.1), lift_mem_yAbsRing σ z (h.marked s.1)⟩ * ⟨_, h.root⟩ ^ deg s.1) := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, Subring.coe_add, Subring.coe_one]
    rw [sheetRoot, radical_pow hB', arcRoot]
  rw [← map_pow, ← map_pow, e, map_add, map_one, map_mul, map_mul, map_pow, yEval_C,
    yEval_lift σ z (h.marked s.1), map_add, map_one, map_mul, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C, map_neg,
    map_neg, map_pow, map_pow, map_neg, neg_mul, ← sub_eq_add_neg]

omit [CharZero K] in
/-- An inverse root is the rescaled inverse series. -/
theorem map_yEval_inv {X : (Puiseux (Option L) K)ˣ}
    (h1 : (X : Puiseux (Option L) K) ∈ yAbsRing σ z)
    (h2 : (↑X⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z) {u : PowerSeries ℂ}
    (hu : PowerSeries.constantCoeff u ≠ 0) {β : ℂ}
    (hX : PowerSeries.map ι (yEval σ z ⟨_, h1⟩) = PowerSeries.rescale β u) :
    PowerSeries.map ι (yEval σ z ⟨_, h2⟩) = PowerSeries.rescale β u⁻¹ := by
  have hmul : PowerSeries.map ι (yEval σ z ⟨_, h2⟩) * PowerSeries.map ι (yEval σ z ⟨_, h1⟩) =
      1 := by
    rw [← map_mul, ← map_mul,
      show (⟨_, h2⟩ * ⟨_, h1⟩ : yAbsRing σ z) = 1 from Subtype.ext X.inv_mul, map_one, map_one]
  calc PowerSeries.map ι (yEval σ z ⟨_, h2⟩)
      = PowerSeries.map ι (yEval σ z ⟨_, h2⟩) * PowerSeries.rescale β (u * u⁻¹) := by
        rw [PowerSeries.mul_inv_cancel u hu, map_one, mul_one]
    _ = PowerSeries.rescale β u⁻¹ := by
        rw [map_mul, ← mul_assoc, ← hX, hmul, one_mul]

end Roots

end Generic

/-! ### The endpoint roots -/

section Endpoints

variable [CompleteSpace W] (ι : W →+* ℂ) {N : ℕ} [NeZero N] {s : Polylogarithm.Shape}
  {c : s.Code} {i : s.Q} {ζ : K} {γ : (Puiseux L K)ˣ} {mon : s.active c i → Puiseux L K}
  {deg : s.active c i → ℕ} (h : ArcRootsConverge σ z N ζ γ mon deg)
  {a : EndpointRoots s c i N} (ha : a.Good (ι (σ ζ))) (hr : ι (eval σ z γ) = a.r i)

include h ha hr

/-- The evaluated moving root is openai/math's expansion of the endpoint root `r i`, in the
multiplicative displacement. -/
theorem map_yEval_zAt :
    PowerSeries.map ι (yEval σ z ⟨_, h.root⟩) =
      PowerSeries.rescale (a.r i ^ N) ((a.expand (ι (σ ζ))).v i).val := by
  have hβ : a.r i ^ N ≠ 0 := pow_ne_zero _ (ha.r_ne i)
  rw [ha.v_eq i (PowerSeries.rescale (a.r i ^ N)⁻¹ (PowerSeries.map ι (yEval σ z ⟨_, h.root⟩)))
    ?_ ?_, rescale_rescale_inv hβ]
  · rw [constantCoeff_rescale, constantCoeff_map', constantCoeff_yEval, ySlice_zero_zAt, hr]
  · rw [← map_pow, map_yEval_zAt_pow ι h, hr, map_mul, map_add, map_one, rescale_C',
      PowerSeries.rescale_X, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ,
      map_one, one_mul]
    simp

/-- The evaluated sheet radicals are openai/math's expansions of the endpoint roots `w`, in
the multiplicative displacement. -/
theorem map_yEval_sheetRoot (hB : ∀ e, Based (arcRoot N γ mon deg e))
    (hm : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update a.r i 1))
    (hdeg : ∀ e, deg e = e.val i)
    (hw : ∀ e, ι (eval σ z (sheetRoot N ζ (fun e => mon e * (γ : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = a.w e)
    (e : s.Sheet c i (ZMod N)) :
    PowerSeries.map ι (yEval σ z ⟨_, h.sheet e⟩) =
      PowerSeries.rescale (a.r i ^ N) ((a.expand (ι (σ ζ))).w e).val := by
  have hβ : a.r i ^ N ≠ 0 := pow_ne_zero _ (ha.r_ne i)
  have hv : PowerSeries.rescale (a.r i ^ N)⁻¹ (PowerSeries.map ι (yEval σ z ⟨_, h.root⟩)) =
      ((a.expand (ι (σ ζ))).v i).val := by
    rw [map_yEval_zAt ι h ha hr, rescale_inv_rescale hβ]
  have hmono : monoEval e.1.val (fun j => ((a.expand (ι (σ ζ))).v j).val) =
      PowerSeries.C (ι (eval σ z (mon e.1))) * ((a.expand (ι (σ ζ))).v i).val ^ deg e.1 := by
    rw [monoEval_eq_update _ _ i, hm, hdeg, map_monoEval]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, ha.v_of_ne hj]
  rw [ha.w_eq e (PowerSeries.rescale (a.r i ^ N)⁻¹
    (PowerSeries.map ι (yEval σ z ⟨_, h.sheet e⟩))) ?_ ?_, rescale_rescale_inv hβ]
  · rw [constantCoeff_rescale, constantCoeff_map', constantCoeff_yEval,
      ySlice_zero_sheetRoot N γ mon deg hB ζ e, hw e]
  · rw [← map_pow, map_yEval_sheetRoot_pow ι h hB e, map_sub, map_one, map_mul,
      rescale_C', map_mul, rescale_C', map_pow (PowerSeries.rescale _), hv, hmono]

end Endpoints

/-! ### The transition matrix -/

section Gate

variable {N : ℕ} [NeZero N] {s : Polylogarithm.Shape} {c : s.Code} {i : s.Q} {m : Type}
  [Fintype m] [DecidableEq m] (pc : Matrix.GeneralLinearGroup s.Wire (ZMod N) →* Perm m)

theorem rescale_algebraMap (β x : ℂ) :
    PowerSeries.rescale β (algebraMap ℂ (PowerSeries ℂ) x) = algebraMap ℂ (PowerSeries ℂ) x := by
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, rescale_C']

theorem frameMatrix_map_rescale (ζ' β : ℂ) (r : PowerSeries ℂ)
    (w : s.Sheet c i (ZMod N) → PowerSeries ℂ) :
    (frameMatrix pc ζ' r w).map (PowerSeries.rescale β) =
      characterMatrix ζ' (sheetAction pc c i) (fun e => PowerSeries.rescale β (w e)) *
        characterMatrix ζ' (translationAction pc i) (fun _ => PowerSeries.rescale β r) := by
  rw [frameMatrix, Matrix.map_mul, characterMatrix_map_ringHom _ (rescale_algebraMap β),
    characterMatrix_map_ringHom _ (rescale_algebraMap β)]

theorem frameMatrixInv_map_rescale (ζ' β : ℂ) (r : PowerSeries ℂ)
    (w : s.Sheet c i (ZMod N) → PowerSeries ℂ) :
    (frameMatrixInv pc ζ' r w).map (PowerSeries.rescale β) =
      characterMatrix ζ' (translationAction pc i) (fun _ => PowerSeries.rescale β r⁻¹) *
        characterMatrix ζ' (sheetAction pc c i) (fun e => PowerSeries.rescale β (w e)⁻¹) := by
  rw [frameMatrixInv, Matrix.map_mul, characterMatrix_map_ringHom _ (rescale_algebraMap β),
    characterMatrix_map_ringHom _ (rescale_algebraMap β)]
  rfl

omit [Fintype m] in
theorem kron_one_reindex (D : ℕ) (S : Matrix (Fin D) (Fin D) ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ S).reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) =
      S ⊗ₖ (1 : Matrix m m ℂ) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp [mul_comm]

omit [DecidableEq m] in
theorem reindex_mul_reindex (D : ℕ) (M M' : Matrix (m × Fin D) (m × Fin D) ℂ) :
    M.reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) *
        M'.reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) =
      (M * M').reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

variable [CompleteSpace W] (ι : W →+* ℂ)

/-- `arcGate_transition` for centre roots `γp, γq` that are only units, assuming only that
the marked roots `arcRoot` at each end are based. This covers a monomial centre
`γ = X^{1/N}`, whose inverse is not aground, and a constant stationary part `mon`, which is not
based by itself. The gate is written out as the `centreGate` of the arc frames at `γq` and
their inverses at `γp`. -/
theorem arcGate_transition_of_units (D : ℕ) {ζ : K} {mon : s.active c i → Puiseux L K}
    {deg : s.active c i → ℕ} {γp γq : (Puiseux L K)ˣ}
    (hBp : ∀ e, Based (arcRoot N γp mon deg e)) (hBq : ∀ e, Based (arcRoot N γq mon deg e))
    (hp : ArcRootsConverge σ z N ζ γp mon deg) (hq : ArcRootsConverge σ z N ζ γq mon deg)
    (hdeg : ∀ e, deg e = e.val i) {a b : EndpointRoots s c i N}
    (ha : a.Good (ι (σ ζ))) (hb : b.Good (ι (σ ζ)))
    (hra : ι (eval σ z γp) = a.r i) (hrb : ι (eval σ z γq) = b.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update a.r i 1))
    (hmb : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update b.r i 1))
    (hwa : ∀ e, ι (eval σ z (sheetRoot N ζ (fun e => mon e * (γp : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = a.w e)
    (hwb : ∀ e, ι (eval σ z (sheetRoot N ζ (fun e => mon e * (γq : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = b.w e) :
    ((evalM σ z (centreGate D (arcPhi ζ (sheetAction pc c i) (translationAction pc i) γq mon deg)
        (arcPsi ζ (sheetAction pc c i) (translationAction pc i) γp mon deg)
        (γp ^ N) (γq ^ N))).map ι).reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) *
        (modeScale D (a.r i ^ N) ⊗ₖ (1 : Matrix m m ℂ)) =
      (modeScale D (b.r i ^ N) ⊗ₖ (1 : Matrix m m ℂ)) *
        transitionMatrix D pc (ι (σ ζ)) (a.expand (ι (σ ζ))) (b.expand (ι (σ ζ))) := by
  have hF := arcFrame_mem_yAbsRing hq (sheetAction pc c i) (translationAction pc i)
  have hG := arcFrameInv_mem_yAbsRing hp (sheetAction pc c i) (translationAction pc i)
  set α : ℂˣ := Units.map ι.toMonoidHom
    (evalUnit σ z _ (hp.absolute_pow N) (hp.absolute_pow_inv N)) with hαdef
  set β : ℂˣ := Units.map ι.toMonoidHom
    (evalUnit σ z _ (hq.absolute_pow N) (hq.absolute_pow_inv N)) with hβdef
  have hα : (α : ℂ) = a.r i ^ N := by
    rw [hαdef, Units.coe_map, evalUnit_val, Units.val_pow_eq_pow_val,
      eval_pow' hp.absolute_root]
    simp [hra]
  have hβ : (β : ℂ) = b.r i ^ N := by
    rw [hβdef, Units.coe_map, evalUnit_val, Units.val_pow_eq_pow_val,
      eval_pow' hq.absolute_root]
    simp [hrb]
  have hΦ : (yEvalM σ z _ hF).map (PowerSeries.map ι) =
      (frameMatrix pc (ι (σ ζ)) ((b.expand (ι (σ ζ))).v i).val
        (fun e => ((b.expand (ι (σ ζ))).w e).val)).map (PowerSeries.rescale (β : ℂ)) := by
    rw [yEvalM_arcFrame hq _ _ ι hF, frameMatrix_map_rescale, hβ]
    congr 2
    · funext e
      exact map_yEval_sheetRoot ι hq hb hrb hBq hmb hdeg hwb e
    · funext _
      exact map_yEval_zAt ι hq hb hrb
  have hΨ : (yEvalM σ z _ hG).map (PowerSeries.map ι) =
      (frameMatrixInv pc (ι (σ ζ)) ((a.expand (ι (σ ζ))).v i).val
        (fun e => ((a.expand (ι (σ ζ))).w e).val)).map (PowerSeries.rescale (α : ℂ)) := by
    rw [yEvalM_arcFrameInv hp _ _ ι hG, frameMatrixInv_map_rescale, hα]
    congr 2
    · funext _
      exact map_yEval_inv ι hp.root hp.root_inv (by rw [ha.v_cc i]; exact ha.r_ne i)
        (map_yEval_zAt ι hp ha hra)
    · funext e
      exact map_yEval_inv ι (hp.sheet e) (hp.sheet_inv e) (by rw [ha.w_cc e]; exact ha.w_ne e)
        (map_yEval_sheetRoot ι hp ha hra hBp hma hdeg hwa e)
  have hgate : (evalM σ z (centreGate D
      (arcPhi ζ (sheetAction pc c i) (translationAction pc i) γq mon deg)
      (arcPsi ζ (sheetAction pc c i) (translationAction pc i) γp mon deg)
      (γp ^ N) (γq ^ N))).map ι =
      centreGate D ((frameMatrix pc (ι (σ ζ)) ((b.expand (ι (σ ζ))).v i).val
        (fun e => ((b.expand (ι (σ ζ))).w e).val)).map (PowerSeries.rescale (β : ℂ)))
        ((frameMatrixInv pc (ι (σ ζ)) ((a.expand (ι (σ ζ))).v i).val
        (fun e => ((a.expand (ι (σ ζ))).w e).val)).map (PowerSeries.rescale (α : ℂ))) α β := by
    rw [arcPhi, arcPsi, evalM_centreGate σ z D hF hG (hp.absolute_pow N) (hp.absolute_pow_inv N)
      (hq.absolute_pow N) (hq.absolute_pow_inv N), centreGate_map, hΦ, hΨ]
  rw [hgate, ← hα, ← hβ, ← kron_one_reindex, ← kron_one_reindex, reindex_mul_reindex,
    centreGate_rescale, ← reindex_mul_reindex, kron_one_reindex, taylorGate_reindex,
    transitionMatrix, EndpointRoots.expand_x, EndpointRoots.expand_x, ← hα, ← hβ]

/-- **The evaluated arc gate is openai/math's transition matrix.** At centres `p, q` of the
arc in the coordinate `i`, with endpoint roots `a, b` at the evaluated centres, the evaluated
arc gate, sent to `ℂ` by `ι` and with its ports reordered, is the transition matrix from
`a.expand` to `b.expand`, after rescaling the jets by `diag((r_i^N)^k)` at each end. -/
theorem arcGate_transition (D : ℕ) {ζ : K} {mon : s.active c i → Puiseux L K}
    {deg : s.active c i → ℕ} {p q : ArcCentre L K}
    (hp : ArcRootsConverge σ z N ζ p.root mon deg) (hq : ArcRootsConverge σ z N ζ q.root mon deg)
    (hmon : ∀ e, Based (mon e)) (hdeg : ∀ e, deg e = e.val i) {a b : EndpointRoots s c i N}
    (ha : a.Good (ι (σ ζ))) (hb : b.Good (ι (σ ζ)))
    (hra : ι (eval σ z p.root) = a.r i) (hrb : ι (eval σ z q.root) = b.r i)
    (hma : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update a.r i 1))
    (hmb : ∀ e, ι (eval σ z (mon e)) = monoEval e.val (Function.update b.r i 1))
    (hwa : ∀ e, ι (eval σ z (sheetRoot N ζ (fun e => mon e * (p.root : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = a.w e)
    (hwb : ∀ e, ι (eval σ z (sheetRoot N ζ (fun e => mon e * (q.root : Puiseux L K) ^ deg e) e :
      Puiseux L K)) = b.w e) :
    ((evalM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg p q)).map
        ι).reindex (Equiv.prodComm m (Fin D)) (Equiv.prodComm m (Fin D)) *
        (modeScale D (a.r i ^ N) ⊗ₖ (1 : Matrix m m ℂ)) =
      (modeScale D (b.r i ^ N) ⊗ₖ (1 : Matrix m m ℂ)) *
        transitionMatrix D pc (ι (σ ζ)) (a.expand (ι (σ ζ))) (b.expand (ι (σ ζ))) :=
  arcGate_transition_of_units pc ι D (based_arcRoot hmon p.aground) (based_arcRoot hmon q.aground)
    hp hq hdeg ha hb hra hrb hma hmb hwa hwb

end Gate

end

end SectionConjecture.LogBound.ArcGates
