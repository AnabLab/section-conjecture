import SectionConjecture.LogBound.ArcGates.Transition
import SectionConjecture.LogBound.ScalarGates.RootSlope

/-!
# The ramp gate is the arc gate at a monomial centre

The ramp gate (`rampGate`, [S] eq:energy-gate) expands its frames with openai/math's `slide`,
the relative displacement `X_a ↦ X_a (1+t)` of the endpoint variable `a`. The arc gates of
`ArcGates` expand theirs at `w₀ = c^N (1+y)` in an extra variable `y` (`arcPhi`, `arcPsi`).
For a ramp endpoint the moving root is the monomial `γ = X_a^{k/e_a}` with `N k = e_a`, so
`γ^N = X_a` is the centre (`centre_eq_pow`). If every marked root is `mon b · γ^{deg b}` with
`mon b` free of `X_a` (`RampSplit`), the two expansions agree:

* `frameAt_eq_arcPhi`, `frameInvAt_eq_arcPsi`: the expanded frames are `arcPhi`, `arcPsi` at
  the centre `γ`;
* `rampGate_eq_arc`: the ramp gate is the `centreGate` of the arc frames at `γ_p`, `γ_q`.

So every statement about the evaluated arc gate at a unit centre `γ` with `γ` (not
necessarily `γ⁻¹`) without negative exponents applies to the ramp gates, with nonunit ramp
centres. The roots are compared through their `N`-th powers and constant coefficients
(`eq_of_pow_of_isUnit`, the analogue over a ring of openai/math's `Radicals.eq_of_pow`).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ArcGates
open HahnSeries (C single)
open Equiv (Perm)

/-! ### `N`-th roots of power series -/

/-- Over an algebra over a field of characteristic zero, a power series is determined by its
`N`-th power and its constant coefficient, if that is a unit. -/
theorem eq_of_pow_of_isUnit {F R : Type*} [Field F] [CharZero F] [CommRing R] [Algebra F R]
    {N : ℕ} [NeZero N] {x y : PowerSeries R}
    (hc : PowerSeries.constantCoeff x = PowerSeries.constantCoeff y)
    (hu : IsUnit (PowerSeries.constantCoeff x)) (h : x ^ N = y ^ N) : x = y := by
  have hN : IsUnit (N : R) := by
    have e : (N : R) = algebraMap F R (N : F) := by simp
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))).map _
  have hG : IsUnit (∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_sum, map_mul, map_pow, ← hc, geom_sum₂_self]
    exact hN.mul (hu.pow _)
  have e := (Commute.all x y).geom_sum₂_mul N
  rw [h, sub_self] at e
  exact sub_eq_zero.mp (hG.mul_right_eq_zero.mp e)

/-! ### The expansion in `y` as an algebra map -/

section Expand

variable {L K : Type} [Field K]

/-- The series without negative powers of `y`, as a `K`-subalgebra. -/
def yNonnegAlg : Subalgebra K (Puiseux (Option L) K) where
  carrier := {F | YNonneg F}
  mul_mem' := YNonneg.mul
  add_mem' := YNonneg.add
  algebraMap_mem' x := by
    simpa [HahnSeries.algebraMap_apply] using
      yNonneg_of_aground (aground_C (J := Option L) (K := K) x)

/-- The expansion in `y`, an algebra map on the series without negative powers of `y`. -/
def yExpandAlg : yNonnegAlg (L := L) (K := K) →ₐ[K] PowerSeries (Puiseux L K) where
  toFun F := yExpand (F : Puiseux (Option L) K)
  map_one' := yExpand_one
  map_mul' F G := yExpand_mul F.2 G.2
  map_zero' := map_zero yExpand
  map_add' F G := map_add yExpand _ _
  commutes' x := by
    simpa [HahnSeries.algebraMap_apply, PowerSeries.algebraMap_apply] using yExpand_C (L := L) x

theorem yExpand_pow {F : Puiseux (Option L) K} (hF : YNonneg F) (n : ℕ) :
    yExpand (F ^ n) = yExpand F ^ n :=
  map_pow (yExpandAlg (L := L) (K := K)) ⟨F, hF⟩ n

theorem constantCoeff_yExpand (F : Puiseux (Option L) K) :
    PowerSeries.constantCoeff (yExpand F) = ySlice 0 F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_yExpand]
  rfl

theorem yExpand_yVar : yExpand (yVar : Puiseux (Option L) K) = PowerSeries.X := by
  ext n : 1
  rw [coeff_yExpand, ySlice_yVar, PowerSeries.coeff_X]

variable {N : ℕ} [NeZero N] {J m : Type} [Fintype J] [DecidableEq J] [DecidableEq m]

theorem charMatrix_yNonneg (ζ : K) (P : (J → ZMod N) → Perm m)
    {v : J → Puiseux (Option L) K} (hv : ∀ j, YNonneg (v j)) (x y : m) :
    YNonneg (charMatrix ζ P v x y) := by
  have h := congrFun (congrFun (charMatrix_map_algHom (yNonnegAlg (L := L) (K := K)).val ζ P
    (fun j => (⟨v j, hv j⟩ : yNonnegAlg (L := L) (K := K)))) x) y
  simp only [Matrix.map_apply, Subalgebra.coe_val] at h
  rw [← h]
  exact (charMatrix ζ P (fun j => (⟨v j, hv j⟩ : yNonnegAlg (L := L) (K := K))) x y).2

theorem map_yExpand_charMatrix (ζ : K) (P : (J → ZMod N) → Perm m)
    {v : J → Puiseux (Option L) K} (hv : ∀ j, YNonneg (v j)) :
    (charMatrix ζ P v).map yExpand = charMatrix ζ P (fun j => yExpand (v j)) := by
  have h := charMatrix_map_algHom (yNonnegAlg (L := L) (K := K)).val ζ P
    (fun j => (⟨v j, hv j⟩ : yNonnegAlg (L := L) (K := K)))
  simp only [Subalgebra.coe_val] at h
  rw [← h, Matrix.map_map]
  exact charMatrix_map_algHom (yExpandAlg (L := L) (K := K)) ζ P _

end Expand

/-! ### The moving root and the marked roots -/

section Roots

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {N : ℕ} [NeZero N]

/-- The marked root `X_a^{k/e_a}` of the moving coordinate, as a unit. -/
abbrev rampRoot (a : L) (k : ℤ) : (Puiseux L K)ˣ := monomial (Pi.single a k)

variable {e : L → ℕ+} {a : L} {k : ℤ}

omit [Fintype L] [CharZero K] [NeZero N] in
theorem aground_rampRoot (hk : (N : ℤ) * k = e a) :
    Aground ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) := by
  have hk0 : 0 ≤ k := by
    by_contra h
    have h1 : (N : ℤ) * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) (le_of_lt (not_le.mp h))
    have h2 : (0 : ℤ) < (e a : ℕ) := by exact_mod_cast (e a).pos
    linarith
  exact aground_single (Pi.single_nonneg.mpr hk0)

omit [Fintype L] [DecidableEq L] [NeZero N] in
theorem slide_inv_eq {j : L} {n : ℕ} {u : (Puiseux L K)ˣ} {u' : (Puiseux (Option L) K)ˣ}
    (h1 : YNonneg (u' : Puiseux (Option L) K)) (h2 : YNonneg (↑u'⁻¹ : Puiseux (Option L) K))
    (h : slide n j (u : Puiseux L K) = yExpand (u' : Puiseux (Option L) K)) :
    slide n j (↑u⁻¹ : Puiseux L K) = yExpand (↑u'⁻¹ : Puiseux (Option L) K) := by
  have e1 : slide n j (↑u⁻¹ : Puiseux L K) * slide n j (u : Puiseux L K) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have e2 : yExpand (u' : Puiseux (Option L) K) * yExpand (↑u'⁻¹ : Puiseux (Option L) K) = 1 := by
    rw [← yExpand_mul h1 h2, Units.mul_inv, yExpand_one]
  calc slide n j (↑u⁻¹ : Puiseux L K)
      = slide n j (↑u⁻¹ : Puiseux L K) *
          (yExpand (u' : Puiseux (Option L) K) * yExpand (↑u'⁻¹ : Puiseux (Option L) K)) := by
        rw [e2, mul_one]
    _ = yExpand (↑u'⁻¹ : Puiseux (Option L) K) := by rw [← mul_assoc, ← h, e1, one_mul]

omit [Fintype L] [DecidableEq L] [CharZero K] [NeZero N] in
theorem based_lift {F : Puiseux L K} (hF : Based F) : Based (lift F) := by
  intro i hi
  rw [lift, support_rename] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have := hF j hj
  exact lt_of_le_of_ne ((pad_nonneg _ j).mpr this.le)
    (fun h0 => this.ne ((pad_injective (someEmb L)) (h0.symm.trans (map_zero _).symm)).symm)

omit [Fintype L] [DecidableEq L] [CharZero K] [NeZero N] in
theorem Based.pow' {J : Type} {f : Puiseux J K} (hf : Based f) {n : ℕ} (hn : 0 < n) :
    Based (f ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, pow_succ]
  exact hf.mul_left (hf.aground.pow m)

omit [Fintype L] [CharZero K] [NeZero N] in
theorem based_rampRoot (hk : (N : ℤ) * k = e a) :
    Based ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) := by
  have hk0 : 0 < k := by
    by_contra h
    have h1 : (N : ℤ) * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) (not_lt.mp h)
    have h2 : (0 : ℤ) < (e a : ℕ) := by exact_mod_cast (e a).pos
    linarith
  refine based_single (lt_of_le_of_ne (Pi.single_nonneg.mpr hk0.le) fun h => ?_)
  have := congrFun h a
  simp only [Pi.zero_apply, Pi.single_eq_same] at this
  omega

omit [NeZero N] in
theorem based_zAt_rampRoot (hk : (N : ℤ) * k = e a) :
    Based ((zAt N (rampRoot a k) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) := by
  have hy : ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) ∈
      agroundRing (Option L) K := by
    simpa using yRoot_zpow_mem (L := L) (K := K) N 1
  rw [zAt_val]
  exact (based_lift (based_rampRoot hk)).mul hy

omit [Fintype L] [CharZero K] [NeZero N] in
/-- A marked root of positive ramp degree has positive exponents at `y = 0`, -/
theorem based_rampMarked (hk : (N : ℤ) * k = e a) {A : Type} {mon : A → Puiseux L K}
    {deg : A → ℕ} (hmon : ∀ b, Aground (mon b)) (hdeg : ∀ b, 0 < deg b) (b : A) :
    Based (mon b * ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) ^ deg b) :=
  (Based.pow' (based_rampRoot hk) (hdeg b)).mul_left (hmon b)

omit [NeZero N] in
/-- and after the displacement. -/
theorem based_arcRoot_ramp (hk : (N : ℤ) * k = e a) {A : Type} {mon : A → Puiseux L K}
    {deg : A → ℕ} (hmon : ∀ b, Aground (mon b)) (hdeg : ∀ b, 0 < deg b) (b : A) :
    Based (arcRoot N (rampRoot a k) mon deg b) :=
  (Based.pow' (based_zAt_rampRoot hk) (hdeg b)).mul_left (lift_mem_agroundRing (hmon b))

variable (e) in
/-- The slid moving root is the expanded `zAt` at the centre `γ = X_a^{k/e_a}`. -/
theorem slide_rampRoot (hk : (N : ℤ) * k = e a) :
    slide (e a : ℕ) a ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) =
      yExpand ((zAt N (rampRoot a k) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) := by
  apply eq_of_pow_of_isUnit (F := K) (N := N)
  · rw [constantCoeff_slide, constantCoeff_yExpand, ySlice_zero_zAt]
  · rw [constantCoeff_slide]
    exact Units.isUnit _
  · have hr : ((N • Pi.single a k : L → ℤ) a : ℚ) / ((e a : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
      have he : ((e a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (e a).ne_zero
      rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, div_eq_iff he, Nat.cast_one, one_mul]
      exact_mod_cast hk
    rw [← map_pow, ← yExpand_pow (yNonneg_zAt N _), zAt_pow,
      yExpand_mul (yNonneg_lift _)
        (yNonneg_one.add (fun i hi => (le_of_lt (based_yVar i hi)) none)), yExpand_lift, map_add, yExpand_one,
      yExpand_yVar, ← Units.val_pow_eq_pow_val, val_monomial_pow, slide_single, hr,
      PowerSeries.binomialSeries_nat, pow_one]

variable (e) in
/-- The slid marked root is the expanded `arcRoot` at the centre `γ = X_a^{k/e_a}`. -/
theorem slide_root (hk : (N : ℤ) * k = e a) {A : Type} {mon : A → Puiseux L K} {deg : A → ℕ}
    (hfree : ∀ b, ∀ i ∈ (mon b).support, i a = 0) (b : A) :
    slide (e a : ℕ) a (mon b * ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) ^ deg b) =
      yExpand (arcRoot N (rampRoot a k) mon deg b) := by
  rw [map_mul, map_pow, slide_stationary _ _ (hfree b), slide_rampRoot e hk, arcRoot,
    yExpand_mul (yNonneg_lift _) (yNonneg_pow (yNonneg_zAt N _) _), yExpand_lift,
    yExpand_pow (yNonneg_zAt N _)]

omit [DecidableEq L] [NeZero N] in
/-- `ArcGates.ySlice_zero_sheetRoot` for marked roots with positive exponents. -/
theorem ySlice_zero_sheetRoot_of_based {A : Type} {c : (Puiseux L K)ˣ} {mon : A → Puiseux L K}
    {deg : A → ℕ} (hB : ∀ b, Based (arcRoot N c mon deg b)) (ζ : K) (s : A × ZMod N) :
    ySlice 0 (sheetRoot N ζ (arcRoot N c mon deg) s : Puiseux (Option L) K) =
      sheetRoot N ζ (fun b => mon b * (c : Puiseux L K) ^ deg b) s := by
  rw [sheetRoot, sheetRoot, ySlice_zero_radical N ((hB s.1).mul_left (aground_C _)),
    ySlice_zero_mul (yNonneg_of_aground (aground_C _)) (yNonneg_arcRoot N c mon deg s.1),
    ySlice_zero_C, ySlice_zero_arcRoot]

variable (e) in
/-- The slid sheet radicals are the expanded sheet radicals of the arc frame. -/
theorem slide_sheetRoot (hk : (N : ℤ) * k = e a) (ζ : K) {A : Type}
    {mon : A → Puiseux L K} {deg : A → ℕ} (hmon : ∀ b, Aground (mon b)) (hdeg : ∀ b, 0 < deg b)
    (hfree : ∀ b, ∀ i ∈ (mon b).support, i a = 0) (s : A × ZMod N) :
    slide (e a : ℕ) a (sheetRoot N ζ
        (fun b => mon b * ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) ^ deg b) s :
        Puiseux L K) =
      yExpand (sheetRoot N ζ (arcRoot N (rampRoot a k) mon deg) s : Puiseux (Option L) K) := by
  apply eq_of_pow_of_isUnit (F := K) (N := N)
  · rw [constantCoeff_slide, constantCoeff_yExpand,
      ySlice_zero_sheetRoot_of_based (based_arcRoot_ramp hk hmon hdeg)]
  · rw [constantCoeff_slide]
    exact Units.isUnit _
  · have hB : Based (C (-(ζ ^ (-s.2).val)) *
        (mon s.1 * ((rampRoot a k : (Puiseux L K)ˣ) : Puiseux L K) ^ deg s.1)) :=
      (based_rampMarked hk hmon hdeg s.1).mul_left (aground_C _)
    have hB' : Based (C (-(ζ ^ (-s.2).val)) * arcRoot N (rampRoot a k) mon deg s.1) :=
      (based_arcRoot_ramp hk hmon hdeg s.1).mul_left (aground_C _)
    have hY : YNonneg (sheetRoot N ζ (arcRoot N (rampRoot a k) mon deg) s :
        Puiseux (Option L) K) :=
      yNonneg_of_mem (by simpa using sheetRoot_zpow_mem ζ (arcRoot N (rampRoot a k) mon deg) s 1)
    rw [← map_pow, ← yExpand_pow hY]
    simp only [sheetRoot]
    rw [radical_pow hB, radical_pow hB', map_add, map_one, map_mul, slide_C, map_add,
      yExpand_one, yExpand_mul (yNonneg_of_aground (aground_C _)) (yNonneg_arcRoot N _ mon deg s.1),
      yExpand_C, slide_root e hk hfree s.1]

end Roots

/-! ### The frames and the gate -/

section Gate

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {Λ A : Type} [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]

/-- A ramp endpoint whose marked roots are `mon b · γ^{deg b}` for the moving root
`γ = X_a^{k/e_a}` with `N k = e_a`, where `mon b` does not involve `X_a`. -/
structure RampSplit (e : L → ℕ+) (N : ℕ) (q : Endpoint L K A) (mon : A → Puiseux L K)
    (deg : A → ℕ) : Prop where
  root : q.root = fun b => mon b * ((rampRoot q.var q.k : (Puiseux L K)ˣ) : Puiseux L K) ^ deg b
  k : (N : ℤ) * q.k = e q.var
  free : ∀ b, ∀ i ∈ (mon b).support, i q.var = 0

variable (e : L → ℕ+) (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
  (T : (Unit → ZMod N) → Perm Λ) {mon : A → Puiseux L K} {deg : A → ℕ}
  (hmon : ∀ b, Aground (mon b)) (hdeg : ∀ b, 0 < deg b)
include hmon hdeg

omit [Fintype L] [DecidableEq L] [CharZero K] [NeZero N] [Fintype A] [DecidableEq A]
  [DecidableEq Λ] hmon hdeg in
theorem map_algHom_mul {R S : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (g : R →ₐ[K] S) (M M' : Matrix Λ Λ R) : (M * M').map g = M.map g * M'.map g := by
  ext x y
  simp [Matrix.mul_apply, map_sum]

/-- The expanded frame at a split ramp endpoint is the arc frame at `γ`. -/
theorem frameAt_eq_arcPhi {q : Endpoint L K A} (hq : RampSplit e N q mon deg) :
    frameAt e ζ P T q = arcPhi ζ P T (rampRoot q.var q.k) mon deg := by
  have hS : ∀ s, YNonneg (sheetRoot N ζ (arcRoot N (rampRoot q.var q.k) mon deg) s :
      Puiseux (Option L) K) := fun s =>
    yNonneg_of_mem (by simpa using sheetRoot_zpow_mem ζ (arcRoot N (rampRoot q.var q.k) mon deg) s 1)
  have hZ : ∀ _ : Unit, YNonneg ((zAt N (rampRoot q.var q.k) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) :=
    fun _ => yNonneg_zAt N _
  rw [frameAt, rampFrame, monomialFrame, transFrame, map_algHom_mul, charMatrix_map_algHom,
    charMatrix_map_algHom, arcPhi, arcFrame, monomialFrame,
    map_yExpand_mul (charMatrix_yNonneg ζ P hS) (charMatrix_yNonneg ζ T hZ),
    map_yExpand_charMatrix ζ P hS, map_yExpand_charMatrix ζ T hZ, hq.root]
  congr 2
  · funext s
    exact slide_sheetRoot e hq.k ζ hmon hdeg hq.free s
  · funext _
    exact slide_rampRoot e hq.k

/-- The expanded inverse frame at a split ramp endpoint is the inverse arc frame at `γ`. -/
theorem frameInvAt_eq_arcPsi {p : Endpoint L K A} (hp : RampSplit e N p mon deg) :
    frameInvAt e ζ P T p = arcPsi ζ P T (rampRoot p.var p.k) mon deg := by
  have hS : ∀ s, YNonneg (↑(sheetRoot N ζ (arcRoot N (rampRoot p.var p.k) mon deg) s)⁻¹ :
      Puiseux (Option L) K) := fun s =>
    yNonneg_of_mem (by simpa using
      sheetRoot_zpow_mem ζ (arcRoot N (rampRoot p.var p.k) mon deg) s (-1))
  have hS1 : ∀ s, YNonneg (sheetRoot N ζ (arcRoot N (rampRoot p.var p.k) mon deg) s :
      Puiseux (Option L) K) := fun s =>
    yNonneg_of_mem (by simpa using sheetRoot_zpow_mem ζ (arcRoot N (rampRoot p.var p.k) mon deg) s 1)
  have hZ1 : YNonneg ((zAt N (rampRoot p.var p.k) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) := yNonneg_zAt N _
  have hZ : ∀ _ : Unit, YNonneg (↑(zAt N (rampRoot (K := K) p.var p.k))⁻¹ : Puiseux (Option L) K) :=
    fun _ => by
      rw [zAt_inv_val]
      exact (yNonneg_lift _).mul
        (yNonneg_of_mem (by simpa using yRoot_zpow_mem (L := L) (K := K) N (-1)))
  rw [frameInvAt, rampFrameInv, monomialFrameInv, transFrameInv, map_algHom_mul,
    charMatrix_map_algHom, charMatrix_map_algHom, arcPsi, arcFrameInv, monomialFrameInv,
    map_yExpand_mul (charMatrix_yNonneg ζ T hZ) (charMatrix_yNonneg ζ P hS),
    map_yExpand_charMatrix ζ T hZ, map_yExpand_charMatrix ζ P hS, hp.root]
  congr 2
  · funext _
    rw [← monomial_inv]
    exact slide_inv_eq hZ1 (hZ ()) (slide_rampRoot e hp.k)
  · funext s
    exact slide_inv_eq (hS1 s) (hS s) (slide_sheetRoot e hp.k ζ hmon hdeg hp.free s)

omit hmon hdeg [CharZero K] [NeZero N] [Fintype A] [DecidableEq A] in
/-- The centre `X_a` is `γ^N`. -/
theorem centre_eq_pow {q : Endpoint L K A} (hk : (N : ℤ) * q.k = e q.var) :
    centre e q = rampRoot q.var q.k ^ N := by
  have he : (Pi.single q.var ((e q.var : ℕ) : ℤ) : L → ℤ) = N • Pi.single q.var q.k := by
    ext j
    by_cases hj : j = q.var
    · subst hj
      simp [hk]
    · simp [hj]
  apply Units.ext
  rw [centre, val_monomial_pow]
  show single (Pi.single q.var ((e q.var : ℕ) : ℤ) : L → ℤ) (1 : K) = _
  rw [he]

/-- **The ramp gate is the arc gate at the monomial centres.** Between two split ramp
endpoints with the same `mon` and `deg`, the ramp gate is the `centreGate` of the arc frames
at `γ_p = X_{a_p}^{k_p/e}` and `γ_q = X_{a_q}^{k_q/e}`, with centres `γ_p^N`, `γ_q^N`. -/
theorem rampGate_eq_arc (D : ℕ) {p q : Endpoint L K A} (hp : RampSplit e N p mon deg)
    (hq : RampSplit e N q mon deg) :
    rampGate e D ζ P T p q =
      centreGate D (arcPhi ζ P T (rampRoot q.var q.k) mon deg)
        (arcPsi ζ P T (rampRoot p.var p.k) mon deg)
        (rampRoot p.var p.k ^ N) (rampRoot q.var q.k ^ N) := by
  rw [rampGate, frameAt_eq_arcPhi e ζ P T hmon hdeg hq, frameInvAt_eq_arcPsi e ζ P T hmon hdeg hp,
    centre_eq_pow e hp.k, centre_eq_pow e hq.k]

end Gate

/-! ### Shapes -/

section Shape

open Polylogarithm

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] {N : ℕ}
  {s : Shape} {c : s.Code} {i : s.Q}

/-- The series not involving the variable `a`. -/
def freeOf (a : L) : Subring (Puiseux L K) where
  carrier := {F | ∀ x ∈ F.support, x a = 0}
  mul_mem' {F G} hF hG x hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := HahnSeries.support_mul_subset hx
    simp [hF u hu, hG v hv]
  one_mem' x hx := by
    rw [← HahnSeries.single_zero_one] at hx
    rw [HahnSeries.support_single_subset hx]
    rfl
  add_mem' {F G} hF hG x hx := by
    rcases HahnSeries.support_add_subset F G hx with h | h
    · exact hF x h
    · exact hG x h
  zero_mem' x hx := by simp at hx
  neg_mem' {F} hF x hx := hF x (by simpa using hx)

omit [Fintype L] [DecidableEq L] in
theorem C_mem_freeOf (a : L) (x : K) : C x ∈ freeOf (K := K) a := by
  intro y hy
  rw [HahnSeries.C_apply] at hy
  rw [HahnSeries.support_single_subset hy]
  rfl

/-- The stationary part `∏_{j ≠ i} r_j^{a_j}` of the marked root of the monomial `a`. -/
def stationaryPart (r : s.Q → Puiseux L K) (a : s.active c i) : Puiseux L K :=
  (a.val.erase i).prod fun j n => r j ^ n

/-- A shape endpoint whose moving root is `X_var^{k/e_var}`, with `N k = e_var`, and whose
stationary roots do not involve `X_var`, is split, with the stationary parts of the marked
roots and the degrees in the moving coordinate. -/
theorem rampSplit_shapeEndpoint (e : L → ℕ+) {var : L} {k : ℤ} (hk : (N : ℤ) * k = e var)
    {r : s.Q → Puiseux L K} (hri : r i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (hfree : ∀ j, j ≠ i → r j ∈ freeOf var) :
    RampSplit e N (shapeEndpoint (c := c) (i := i) var k r) (stationaryPart r)
      (fun a => a.val i) where
  root := by
    funext a
    have hi : i ∈ a.val.support := Finsupp.mem_support_iff.2 (active_ne_zero a)
    simp only [shapeEndpoint]
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hi, mul_comm, stationaryPart, Finsupp.prod,
      Finsupp.support_erase, hri]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hj)]
  k := hk
  free b := by
    show stationaryPart r b ∈ freeOf var
    refine Subring.prod_mem _ fun j hj => Subring.pow_mem _ (hfree j ?_) _
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj

omit [Fintype L] [DecidableEq L] in
theorem aground_stationaryPart {r : s.Q → Puiseux L K} (hr : ∀ j, j ≠ i → Aground (r j))
    (a : s.active c i) : Aground (stationaryPart r a) := by
  show stationaryPart r a ∈ agroundRing L K
  refine Subring.prod_mem _ fun j hj => Subring.pow_mem _ (hr j ?_) _
  rw [Finsupp.support_erase] at hj
  exact Finset.ne_of_mem_erase hj

omit [Fintype L] [DecidableEq L] [Field K] in
theorem active_pos (a : s.active c i) : 0 < a.val i :=
  Nat.pos_of_ne_zero (active_ne_zero a)

/-- With constant stationary coordinates the endpoint is split. -/
theorem rampSplit_constRoots (e : L → ℕ+) {var : L} {k : ℤ} (hk : (N : ℤ) * k = e var)
    (x : s.Q → K) :
    RampSplit e N (shapeEndpoint (c := c) (i := i) var k (constRoots i var k x))
      (stationaryPart (constRoots i var k x)) (fun a => a.val i) :=
  rampSplit_shapeEndpoint e hk (by simp [constRoots]; rfl) fun j hj => by
    simpa [constRoots, hj] using C_mem_freeOf var (x j)

omit [Fintype L] [DecidableEq L] in
theorem stationaryPart_congr {r r' : s.Q → Puiseux L K} (hr : ∀ j, j ≠ i → r' j = r j) :
    stationaryPart (c := c) (i := i) r' = stationaryPart r := by
  funext a
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finsupp.support_erase] at hj
  simp only [hr j (Finset.ne_of_mem_erase hj)]

end Shape

section ShapeGate

open Polylogarithm FourierFrames

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {s : Shape} {c : s.Code} {i : s.Q} {Y : Type} [Fintype Y] [DecidableEq Y]
  (play : GL s.Wire (ZMod N) →* Perm Y)

/-- **The gate of a shape is the arc gate at the monomial centres.** From the endpoint
`X_var` to `X_var'`, with moving roots `X^{k/e}`, `N k = e`, and the same stationary roots,
free of both endpoint variables and without negative exponents. -/
theorem shapeGate_eq_arc (e : L → ℕ+) (D : ℕ) (ζ : K) {var var' : L} {k k' : ℤ}
    (hk : (N : ℤ) * k = e var) (hk' : (N : ℤ) * k' = e var') {r r' : s.Q → Puiseux L K}
    (hri : r i = ((rampRoot var k : (Puiseux L K)ˣ) : Puiseux L K))
    (hri' : r' i = ((rampRoot var' k' : (Puiseux L K)ˣ) : Puiseux L K))
    (hr : ∀ j, j ≠ i → r' j = r j) (hfree : ∀ j, j ≠ i → r j ∈ freeOf var)
    (hfree' : ∀ j, j ≠ i → r j ∈ freeOf var') (hag : ∀ j, j ≠ i → Aground (r j)) :
    shapeGate play e D ζ (shapeEndpoint (c := c) (i := i) var k r)
        (shapeEndpoint (c := c) (i := i) var' k' r') =
      centreGate D
        (arcPhi ζ (sheetAction play c i) (translationAction play i) (rampRoot var' k')
          (stationaryPart r) (fun a => a.val i))
        (arcPsi ζ (sheetAction play c i) (translationAction play i) (rampRoot var k)
          (stationaryPart r) (fun a => a.val i))
        (rampRoot var k ^ N) (rampRoot var' k' ^ N) := by
  have hq := rampSplit_shapeEndpoint (c := c) e hk' hri'
    (fun j hj => (hr j hj).symm ▸ hfree' j hj)
  rw [stationaryPart_congr hr] at hq
  exact rampGate_eq_arc e ζ _ _ (aground_stationaryPart hag) (fun a => active_pos a) D
    (rampSplit_shapeEndpoint e hk hri hfree) hq

end ShapeGate

end

end SectionConjecture.LogBound.ScalarGates
