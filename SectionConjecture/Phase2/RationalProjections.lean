import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import SectionConjecture.Phase2.ScaledProjectors
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Standard.Endomorphisms
import SectionConjecture.Standard.RosatiPositivity
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational orthogonal projectors onto abelian subvarieties

The faithful polarized realization of §2, `lemma:real-calculus`, in *The Abelian
Zilber–Pink Conjecture* (24 September 2026), and the rational orthogonal projectors
used in the proof of `prop:sequence-implies-nondensity`.

Fix a `ℤ`-basis `E` of the integral endomorphisms. A polarization gives a faithful
real realization `L` of `End(G) ⊗ ℝ` on a Euclidean space (the real Lie algebra with
the polarization metric), in which the adjoint is the Rosati involution, hence rational.
Every abelian subvariety `B` has a rational idempotent with image `B` (Poincaré
reducibility). The orthogonal projector onto its image is then rational as well, by
Kaplansky's formula `Q = P P⋆ (1 + (P - P⋆)⋆ (P - P⋆))⁻¹`. That last step is linear
algebra and is proved here, as is the choice of the basis. The realization is built on
Euclidean space from the Gram matrix of the Rosati trace form (`exists_rosati_gram`), whose
positivity is the positivity of the Rosati involution, `Standard.exists_positive_involution`;
the idempotent comes from `Phase2.PoincareIdempotent`.
-/

open SAV

noncomputable section

namespace SectionConjecture.Phase2

open AV

section LinearAlgebra

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W))

/-- An operator in the rational span of the realization `L`. -/
def IsRationalIn (X : W →L[ℝ] W) : Prop :=
  ∃ c : Fin m → ℚ, L (fun a => (c a : ℝ)) = X

/-- Rational coordinates have a common denominator. -/
theorem exists_common_denominator (c : Fin m → ℚ) :
    ∃ (M : ℕ) (v : Fin m → ℤ), 0 < M ∧ ∀ a, c a = (v a : ℚ) / M := by
  refine ⟨∏ a, (c a).den, fun a => (c a).num * ((∏ b, (c b).den) / (c a).den : ℕ),
    Finset.prod_pos fun a _ => (c a).den_pos, fun a => ?_⟩
  have hd : (c a).den ∣ ∏ b, (c b).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have hM : ((∏ b, (c b).den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun a _ => (c a).den_pos).ne'
  have ht : ((c a).den : ℚ) * ((((∏ b, (c b).den) / (c a).den : ℕ) : ℤ) : ℚ) =
      ((∏ b, (c b).den : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  rw [eq_div_iff hM, ← ht, Int.cast_mul, ← Rat.mul_den_eq_num]
  ring

variable {L}

/-- Rational coordinates, with the denominator cleared. -/
theorem isRationalIn_iff {X : W →L[ℝ] W} : IsRationalIn L X ↔
    ∃ (M : ℕ) (v : Fin m → ℤ), 0 < M ∧ X = (M : ℝ)⁻¹ • L (fun a => (v a : ℝ)) := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨M, v, hM, hc⟩ := exists_common_denominator c
    refine ⟨M, v, hM, ?_⟩
    rw [← map_smul]
    congr 1
    funext a
    simp [hc, div_eq_inv_mul]
  · rintro ⟨M, v, -, rfl⟩
    refine ⟨fun a => (v a : ℚ) / M, ?_⟩
    rw [← map_smul]
    congr 1
    funext a
    simp [div_eq_inv_mul]

/-- Integral coordinates are rational. -/
theorem isRationalIn_int (u : Fin m → ℤ) : IsRationalIn L (L fun a => (u a : ℝ)) :=
  ⟨fun a => (u a : ℚ), congrArg L (funext fun a => by simp)⟩

namespace IsRationalIn

variable {X Y : W →L[ℝ] W}

/-- The rational span is closed under addition. -/
theorem add (hX : IsRationalIn L X) (hY : IsRationalIn L Y) : IsRationalIn L (X + Y) := by
  obtain ⟨c, rfl⟩ := hX
  obtain ⟨d, rfl⟩ := hY
  exact ⟨c + d, by rw [← map_add]; congr 1; funext a; simp⟩

/-- The rational span is closed under rational scalars. -/
theorem smul (hX : IsRationalIn L X) (q : ℚ) : IsRationalIn L ((q : ℝ) • X) := by
  obtain ⟨c, rfl⟩ := hX
  exact ⟨q • c, by rw [← map_smul]; congr 1; funext a; simp⟩

/-- The rational span is closed under subtraction. -/
theorem sub (hX : IsRationalIn L X) (hY : IsRationalIn L Y) : IsRationalIn L (X - Y) := by
  have := hX.add (hY.smul (-1))
  simpa [sub_eq_add_neg] using this

/-- The rational span is closed under products if the integral span is. -/
theorem mul (hmul : ∀ u v : Fin m → ℤ, ∃ w : Fin m → ℤ,
      L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ)))
    (hX : IsRationalIn L X) (hY : IsRationalIn L Y) : IsRationalIn L (X * Y) := by
  obtain ⟨M, u, hM, rfl⟩ := isRationalIn_iff.mp hX
  obtain ⟨M', v, hM', rfl⟩ := isRationalIn_iff.mp hY
  obtain ⟨w, hw⟩ := hmul u v
  refine isRationalIn_iff.mpr ⟨M * M', w, Nat.mul_pos hM hM', ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hw, Nat.cast_mul, mul_inv]

/-- The rational span is closed under adjoints if integral adjoints are rational. -/
theorem star [CompleteSpace W] (hadj : ∀ u : Fin m → ℤ, ∃ (N : ℕ) (v : Fin m → ℤ), 0 < N ∧
      star (L fun a => (u a : ℝ)) = (N : ℝ)⁻¹ • L (fun a => (v a : ℝ)))
    (hX : IsRationalIn L X) : IsRationalIn L (star X) := by
  obtain ⟨M, u, hM, rfl⟩ := isRationalIn_iff.mp hX
  obtain ⟨N, v, hN, hv⟩ := hadj u
  refine isRationalIn_iff.mpr ⟨M * N, v, Nat.mul_pos hM hN, ?_⟩
  rw [star_smul, star_trivial, hv, smul_smul, Nat.cast_mul, mul_inv]

end IsRationalIn

/-- The real realization is injective on rational coordinates. -/
theorem injective_rat (hL : Function.Injective L) :
    Function.Injective fun c : Fin m → ℚ => L (fun a => (c a : ℝ)) := by
  intro c d h
  funext a
  exact_mod_cast congr_fun (hL h) a

/-- The rational span is closed under inverses: an injective rational operator has a
rational right inverse. Left multiplication is injective on the finite-dimensional
rational span, hence surjective. -/
theorem IsRationalIn.exists_mul_eq_one (hL : Function.Injective L)
    (hmul : ∀ u v : Fin m → ℤ, ∃ w : Fin m → ℤ,
      L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ)))
    (hone : ∃ u : Fin m → ℤ, L (fun a => (u a : ℝ)) = 1)
    {X : W →L[ℝ] W} (hX : IsRationalIn L X) (hinj : Function.Injective X) :
    ∃ Y, IsRationalIn L Y ∧ X * Y = 1 := by
  set Lq : (Fin m → ℚ) → (W →L[ℝ] W) := fun c => L (fun a => (c a : ℝ)) with hLq
  have hLqi : Function.Injective Lq := injective_rat hL
  have hadd (c d : Fin m → ℚ) : Lq (c + d) = Lq c + Lq d := by
    simp only [hLq, ← map_add]
    congr 1
    funext a
    simp
  have hsmul (q : ℚ) (c : Fin m → ℚ) : Lq (q • c) = (q : ℝ) • Lq c := by
    simp only [hLq, ← map_smul]
    congr 1
    funext a
    simp
  have hX' : ∀ A B : W →L[ℝ] W, X * A = X * B → A = B := fun A B h =>
    ContinuousLinearMap.ext fun w => hinj (by
      simpa using congr($h w))
  have h (c : Fin m → ℚ) : ∃ d, Lq d = X * Lq c := hX.mul hmul ⟨c, rfl⟩
  choose g hg using h
  let μ : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := g
      map_add' := fun c d => hLqi (by rw [hg, hadd, hadd, hg, hg, mul_add])
      map_smul' := fun q c => hLqi (by
        rw [hg, RingHom.id_apply, hsmul, hsmul, hg, mul_smul_comm]) }
  have hμ : Function.Injective μ := fun c d h => hLqi (hX' _ _ (by
    rw [← hg, ← hg]
    exact congrArg Lq h))
  obtain ⟨u, hu⟩ := hone
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hμ fun a => (u a : ℚ)
  refine ⟨Lq c, ⟨c, rfl⟩, ?_⟩
  rw [← hg]
  change Lq (μ c) = 1
  rw [hc, ← hu]
  exact congrArg L (funext fun a => by simp)

/-- **Kaplansky's formula.** In a rational `⋆`-closed span, the orthogonal projector
onto the image of a rational idempotent is rational. This is the linear algebra in the
proof of `prop:sequence-implies-nondensity` that makes the projectors of §2
rational. -/
theorem exists_rational_starProjection [CompleteSpace W] (hL : Function.Injective L)
    (hmul : ∀ u v : Fin m → ℤ, ∃ w : Fin m → ℤ,
      L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ)))
    (hone : ∃ u : Fin m → ℤ, L (fun a => (u a : ℝ)) = 1)
    (hadj : ∀ u : Fin m → ℤ, ∃ (N : ℕ) (v : Fin m → ℤ), 0 < N ∧
      star (L fun a => (u a : ℝ)) = (N : ℝ)⁻¹ • L (fun a => (v a : ℝ)))
    {P : W →L[ℝ] W} (hPR : IsRationalIn L P) (hP : P * P = P) :
    ∃ Q, IsRationalIn L Q ∧ IsStarProjection Q ∧ Q * P = P ∧ P * Q = Q := by
  have hone' : IsRationalIn L 1 := by
    obtain ⟨u, hu⟩ := hone
    exact hu ▸ isRationalIn_int u
  set S := star P with hSdef
  have hS : S * S = S := by rw [hSdef, ← star_mul, hP]
  have hSs : star S = P := by rw [hSdef, star_star]
  have hPP (Z : W →L[ℝ] W) : P * (P * Z) = P * Z := by rw [← mul_assoc, hP]
  have hSS (Z : W →L[ℝ] W) : S * (S * Z) = S * Z := by rw [← mul_assoc, hS]
  set D := P - S with hD
  set X := 1 + star D * D with hXdef
  have hXR : IsRationalIn L X :=
    hone'.add (((hPR.sub (hPR.star hadj)).star hadj).mul hmul (hPR.sub (hPR.star hadj)))
  have hXs : star X = X := by
    rw [hXdef, star_add, star_one, star_mul, star_star]
  have hinj : Function.Injective X := by
    refine (injective_iff_map_eq_zero X).mpr fun w hw => ?_
    have h : inner ℝ (X w) w = ‖w‖ ^ 2 + ‖D w‖ ^ 2 := by
      rw [hXdef, add_apply, one_apply_eq_self,
        mul_apply_eq_comp, inner_add_left, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [hw, inner_zero_left] at h
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w, norm_nonneg (D w)]
    exact norm_eq_zero.mp this
  have hXP : X * P = P * S * P := by
    simp only [hXdef, hD, star_sub, hSs, hSdef.symm, add_mul, sub_mul, mul_sub, one_mul,
      mul_assoc, hP, hS]
    abel
  have hPX : P * X = P * S * P := by
    simp only [hXdef, hD, star_sub, hSs, hSdef.symm, mul_add, sub_mul, mul_sub, mul_one,
      mul_assoc, hP, hPP, hS]
    abel
  obtain ⟨Y, hYR, hXY⟩ := hXR.exists_mul_eq_one hL hmul hone hinj
  have hYX : Y * X = 1 := by
    have h : X * (Y * X - 1) = 0 := by rw [mul_sub, ← mul_assoc, hXY, one_mul, mul_one, sub_self]
    have : Y * X - 1 = 0 := ContinuousLinearMap.ext fun w => hinj (by
      simpa using congr($h w))
    exact sub_eq_zero.mp this
  -- `Y` commutes with everything `X` commutes with
  have hcomm (A : W →L[ℝ] W) (hA : X * A = A * X) : Y * A = A * Y := by
    calc Y * A = Y * A * (X * Y) := by rw [hXY, mul_one]
      _ = Y * (A * X) * Y := by simp only [mul_assoc]
      _ = Y * X * A * Y := by rw [← hA]; simp only [mul_assoc]
      _ = A * Y := by rw [hYX, one_mul]
  have hXP' : X * P = P * X := by rw [hXP, hPX]
  have hXS : X * S = S * X := by
    have := congrArg star hXP'
    rw [star_mul, star_mul, hXs, ← hSdef] at this
    exact this.symm
  have hYP := hcomm P hXP'
  have hYS := hcomm S hXS
  have hYs : star Y = Y := by
    have h := congrArg star hXY
    rw [star_mul, hXs, star_one] at h
    calc star Y = star Y * (X * Y) := by rw [hXY, mul_one]
      _ = Y := by rw [← mul_assoc, h, one_mul]
  refine ⟨P * S * Y, (hPR.mul hmul (hPR.star hadj)).mul hmul hYR, ?_, ?_, ?_⟩
  · have hQP : P * S * Y * P = P := by
      rw [mul_assoc, hYP, ← mul_assoc, ← hPX, mul_assoc, hXY, mul_one]
    refine (isStarProjection_iff' (p := P * S * Y)).mpr ⟨?_, ?_⟩
    · calc P * S * Y * (P * S * Y) = (P * S * Y * P) * S * Y := by simp only [mul_assoc]
        _ = P * S * Y := by rw [hQP]
    · rw [star_mul, star_mul, hYs, hSdef, star_star, ← hSdef, ← mul_assoc, hYP, mul_assoc,
        hYS, ← mul_assoc]
  · rw [mul_assoc, hYP, ← mul_assoc, ← hPX, mul_assoc, hXY, mul_one]
  · rw [← mul_assoc, ← mul_assoc, hP]

end LinearAlgebra

section GramRealization

open scoped Matrix MatrixOrder

/-- **A Euclidean realization from an invariant Gram matrix.** Let `E` be a `ℤ`-basis of a
ring of endomorphisms, and `B` a positive definite matrix on the real coordinates for which
left multiplication by `u` and by `N⁻¹ ρ u` are adjoint. Then left multiplication on
coordinates, conjugated by the square root of `B`, is a faithful unital multiplicative real
realization on Euclidean space in which the adjoint of `u` is `N⁻¹ ρ u`. -/
theorem exists_star_realization_of_gram {P : Type*} [AddCommGroup P] {m : ℕ} (E : Fin m → (P →+ P))
    (hind : ∀ u : Fin m → ℤ, ∑ a, u a • E a = 0 → u = 0)
    (hbasis : ∀ a b, ∃ w : Fin m → ℤ, (E a).comp (E b) = ∑ d, w d • E d)
    (hid : ∃ e : Fin m → ℤ, ∑ a, e a • E a = AddMonoidHom.id P)
    {N : ℕ} (hN : 0 < N) (ρ : (Fin m → ℤ) → (Fin m → ℤ)) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef)
    (hinv : ∀ u v w x y : Fin m → ℤ, (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a →
        (∑ a, ρ u a • E a).comp (∑ a, x a • E a) = ∑ a, y a • E a →
        (N : ℝ) * ((fun a => (w a : ℝ)) ⬝ᵥ B *ᵥ fun a => (x a : ℝ)) =
          (fun a => (v a : ℝ)) ⬝ᵥ B *ᵥ fun a => (y a : ℝ)) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      Function.Injective L ∧
      (∀ u v w : Fin m → ℤ, (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a →
        L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ))) ∧
      (∀ u : Fin m → ℤ, ∑ a, u a • E a = AddMonoidHom.id _ → L (fun a => (u a : ℝ)) = 1) ∧
      ∀ u : Fin m → ℤ,
        star (L fun a => (u a : ℝ)) = (N : ℝ)⁻¹ • L (fun a => (ρ u a : ℝ)) := by
  classical
  set cast : (Fin m → ℤ) → (Fin m → ℝ) := fun u a => (u a : ℝ) with hcast
  have hcoord (u v : Fin m → ℤ) (h : ∑ a, u a • E a = ∑ a, v a • E a) : u = v :=
    sub_eq_zero.mp (hind _ (by simp [sub_smul, Finset.sum_sub_distrib, h]))
  have happ (u : Fin m → ℤ) (p : P) : (∑ a, u a • E a) p = ∑ a, u a • E a p := by
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  choose c hc using hbasis
  -- coordinates of a product
  let prod : (Fin m → ℤ) → (Fin m → ℤ) → (Fin m → ℤ) :=
    fun u y d => ∑ a, ∑ b, u a * y b * c a b d
  have key1 (u y : Fin m → ℤ) :
      (∑ a, u a • E a).comp (∑ a, y a • E a) = ∑ a, prod u y a • E a := by
    ext p
    have hcp (a b : Fin m) : E a (E b p) = ∑ d, c a b d • E d p := by
      rw [← AddMonoidHom.comp_apply, hc, happ]
    simp only [AddMonoidHom.comp_apply, happ, map_sum, map_zsmul, hcp, prod,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc]
  let T : Fin m → Matrix (Fin m) (Fin m) ℝ := fun a => Matrix.of fun d b => (c a b d : ℝ)
  let M : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    ∑ a, (LinearMap.proj a : (Fin m → ℝ) →ₗ[ℝ] ℝ).smulRight (T a)
  have hM (x : Fin m → ℝ) : M x = ∑ a, x a • T a := by simp [M]
  have key2 (u y : Fin m → ℤ) : M (cast u) *ᵥ cast y = cast (prod u y) := by
    ext d
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, T,
      Matrix.of_apply, hcast, prod, Int.cast_sum, Int.cast_mul, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  -- the matrix of left multiplication by `u` sends the coordinates of `y` to those of `u y`
  have key (u y z : Fin m → ℤ)
      (h : (∑ a, u a • E a).comp (∑ a, y a • E a) = ∑ a, z a • E a) :
      M (cast u) *ᵥ cast y = cast z := by
    rw [key2, hcoord _ _ ((key1 u y).symm.trans h)]
  have hsingle (j : Fin m) : cast (Pi.single j 1) = Pi.single j 1 := by
    ext a
    by_cases h : a = j
    · subst h; simp [hcast]
    · simp [hcast, h]
  -- matrices and vectors are determined by integral test vectors
  have hext (A A' : Matrix (Fin m) (Fin m) ℝ) (h : ∀ y, A *ᵥ cast y = A' *ᵥ cast y) :
      A = A' := by
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    rwa [hsingle, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  have hvec (p q : Fin m → ℝ) (h : ∀ y, cast y ⬝ᵥ p = cast y ⬝ᵥ q) : p = q := by
    ext i
    have := h (Pi.single i 1)
    rwa [hsingle, single_one_dotProduct, single_one_dotProduct] at this
  have hmul (u v w : Fin m → ℤ)
      (h : (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a) :
      M (cast u) * M (cast v) = M (cast w) := by
    refine hext _ _ fun y => ?_
    rw [← Matrix.mulVec_mulVec, key2 v y, key2 u (prod v y), key2 w y,
      hcoord (prod w y) (prod u (prod v y))
        (by rw [← key1, ← key1, ← h, AddMonoidHom.comp_assoc, key1])]
  have hone (u : Fin m → ℤ) (h : ∑ a, u a • E a = AddMonoidHom.id _) : M (cast u) = 1 :=
    hext _ _ fun y => by rw [key u y y (by rw [h]; rfl), Matrix.one_mulVec]
  obtain ⟨e, he⟩ := hid
  have hMe (x : Fin m → ℝ) : M x *ᵥ cast e = x := by
    have hx : x = ∑ a, x a • cast (Pi.single a 1) := by
      ext d
      simp [hcast, Pi.single_apply]
    have h1 (a : Fin m) : M (cast (Pi.single a 1)) *ᵥ cast e = cast (Pi.single a 1) :=
      key _ _ _ (by rw [he, AddMonoidHom.comp_id])
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, h1]
    exact hx.symm
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hadj (u : Fin m → ℤ) : star (M (cast u)) * B = (N : ℝ)⁻¹ • (B * M (cast (ρ u))) := by
    refine hext _ _ fun q => hvec _ _ fun p => ?_
    have h := hinv u p (prod u p) q (prod (ρ u) q) (key1 u p) (key1 (ρ u) q)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose, key2,
      Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, key2, ← h, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN', one_mul]
  -- a square root of the Gram matrix
  set S := CFC.sqrt B
  have hS : B = star S * S := by
    have h1 : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
    have h2 : star S = S :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
    rw [h2, h1]
  have hSu : IsUnit S.det := by
    have := hB.det_pos
    rw [hS, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      star_trivial] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at this
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSu
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSu
  have hSS'' : star S⁻¹ * star S = 1 := by rw [← star_mul, hSS, star_one]
  let L : (Fin m → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (S * M x * S⁻¹)
      map_add' := fun x y => by rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun r x => by
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  have hL (x : Fin m → ℝ) : L x = Matrix.toEuclideanCLM (𝕜 := ℝ) (S * M x * S⁻¹) := rfl
  refine ⟨L, fun x y hxy => ?_, fun u v w h => ?_, fun u h => ?_, fun u => ?_⟩
  · have h1 : S * M x * S⁻¹ = S * M y * S⁻¹ := Matrix.toEuclideanCLM.injective hxy
    have h2 (A : Matrix (Fin m) (Fin m) ℝ) : S⁻¹ * (S * A * S⁻¹) * S = A := by
      calc S⁻¹ * (S * A * S⁻¹) * S = (S⁻¹ * S) * A * (S⁻¹ * S) := by
            simp only [Matrix.mul_assoc]
        _ = A := by rw [hSS', Matrix.one_mul, Matrix.mul_one]
    rw [← hMe x, ← hMe y, ← h2 (M x), h1, h2]
  · rw [hL, hL, hL, ← map_mul, ← hmul u v w h]
    congr 1
    calc S * M (cast u) * S⁻¹ * (S * M (cast v) * S⁻¹)
        = S * M (cast u) * (S⁻¹ * S) * M (cast v) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (M (cast u) * M (cast v)) * S⁻¹ := by
          rw [hSS', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · rw [hL, hone u h, Matrix.mul_one, hSS, map_one]
  · rw [hL, hL, ← map_star, ← map_smul]
    congr 1
    calc star (S * M (cast u) * S⁻¹) = star S⁻¹ * (star (M (cast u)) * B) * S⁻¹ := by
          rw [hS, star_mul, star_mul]
          simp only [Matrix.mul_assoc, hSS, Matrix.mul_one]
      _ = star S⁻¹ * ((N : ℝ)⁻¹ • (B * M (cast (ρ u)))) * S⁻¹ := by rw [hadj]
      _ = (N : ℝ)⁻¹ • (S * M (cast (ρ u)) * S⁻¹) := by
          rw [hS, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [← Matrix.mul_assoc, hSS'', Matrix.one_mul]

end GramRealization

section RosatiGram

open scoped Matrix

/-- A rational symmetric matrix that is positive on nonzero rational vectors is positive
definite over `ℝ`. -/
theorem posDef_map_ratCast {m : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} (hS : S.IsSymm)
    (hpos : ∀ q : Fin m → ℚ, q ≠ 0 → 0 < q ⬝ᵥ S *ᵥ q) :
    (S.map (Rat.cast : ℚ → ℝ)).PosDef := by
  set B := S.map (Rat.cast : ℚ → ℝ) with hB
  have hcast (q : Fin m → ℚ) :
      (fun a => (q a : ℝ)) ⬝ᵥ B *ᵥ (fun a => (q a : ℝ)) = ((q ⬝ᵥ S *ᵥ q : ℚ) : ℝ) := by
    simp [hB, dotProduct, Matrix.mulVec]
  have hherm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hB,
      ← Matrix.transpose_map, hS.eq]
  have hnonneg (z : Fin m → ℝ) : 0 ≤ z ⬝ᵥ B *ᵥ z := by
    have hd : DenseRange (fun q : Fin m → ℚ => fun a => (q a : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    refine hd.induction_on (p := fun z => 0 ≤ z ⬝ᵥ B *ᵥ z) z
      (isClosed_le continuous_const
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
      fun q => ?_
    rw [hcast]
    by_cases hq : q = 0
    · simp [hq]
    · exact_mod_cast (hpos q hq).le
  have hpsd : B.PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun z => by simpa using hnonneg z⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz => ?_
  rw [star_trivial]
  refine (hnonneg z).lt_of_ne fun h0 => ?_
  have hBz : B *ᵥ z = 0 := hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  have hdet : S.det = 0 := by
    have h1 : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz, hBz⟩
    have h2 : B.det = (S.det : ℝ) := by
      rw [hB]
      exact ((Rat.castHom ℝ).map_det S).symm
    exact_mod_cast h2 ▸ h1
  obtain ⟨q, hq, hSq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have := hpos q hq
  rw [hSq, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- Cyclicity of the trace of the left regular representation. -/
theorem trace_mulLeft_mul_comm {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (x y : A) :
    LinearMap.trace ℚ A (LinearMap.mulLeft ℚ (x * y)) =
      LinearMap.trace ℚ A (LinearMap.mulLeft ℚ (y * x)) := by
  rw [LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_comp_comm' _ _

/-- The Gram matrix of a positive involution in integral coordinates: the witnesses of
`exists_rosati_gram` for an algebra `A` with a basis `e`. The matrix is the symmetrized form
`(x, y) ↦ Tr (x σ(y))`, `N` clears the denominators of `σ` on the basis, and the identity is
cyclicity of the trace. -/
theorem exists_gram_of_positive_involution {A : Type*} [Ring A] [Algebra ℚ A] {m : ℕ}
    (e : Module.Basis (Fin m) ℚ A) (σ : A →ₗ[ℚ] A) (hσ : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : ∀ x, σ (σ x) = x)
    (hpos : ∀ x, x ≠ 0 → 0 < LinearMap.trace ℚ A (LinearMap.mulLeft ℚ (x * σ x))) :
    ∃ (N : ℕ) (ρ : (Fin m → ℤ) → (Fin m → ℤ)) (B : Matrix (Fin m) (Fin m) ℝ),
      0 < N ∧ B.PosDef ∧
      ∀ u v w x y : Fin m → ℤ, (∑ a, u a • e a) * (∑ a, v a • e a) = ∑ a, w a • e a →
        (∑ a, ρ u a • e a) * (∑ a, x a • e a) = ∑ a, y a • e a →
        (N : ℝ) * ((fun a => (w a : ℝ)) ⬝ᵥ B *ᵥ fun a => (x a : ℝ)) =
          (fun a => (v a : ℝ)) ⬝ᵥ B *ᵥ fun a => (y a : ℝ) := by
  have : FiniteDimensional ℚ A := Module.Finite.of_basis e
  let τ : A →ₗ[ℚ] ℚ := (LinearMap.trace ℚ A).comp (LinearMap.mul ℚ A)
  have hτ (x : A) : τ x = LinearMap.trace ℚ A (LinearMap.mulLeft ℚ x) := rfl
  have hτc (x y : A) : τ (x * y) = τ (y * x) := by
    rw [hτ, hτ, trace_mulLeft_mul_comm]
  let T (x y : A) : ℚ := τ (x * σ y)
  let ec (q : Fin m → ℚ) : A := ∑ a, q a • e a
  have hT (q r : Fin m → ℚ) : T (ec q) (ec r) = ∑ a, ∑ b, q a * r b * T (e a) (e b) := by
    simp only [T, ec, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      smul_eq_mul]
    exact Finset.sum_comm
  let S : Matrix (Fin m) (Fin m) ℚ := fun a b => (T (e a) (e b) + T (e b) (e a)) / 2
  have hS (q r : Fin m → ℚ) : q ⬝ᵥ S *ᵥ r = (T (ec q) (ec r) + T (ec r) (ec q)) / 2 := by
    have hc : ∑ a, ∑ b, r a * q b * T (e a) (e b) = ∑ a, ∑ b, r b * q a * T (e b) (e a) :=
      Finset.sum_comm
    rw [hT, hT, hc]
    simp only [S, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hec (q : Fin m → ℚ) : ec q = 0 → q = 0 := fun h =>
    funext (Fintype.linearIndependent_iff.mp e.linearIndependent q h)
  have hSpos (q : Fin m → ℚ) (hq : q ≠ 0) : 0 < q ⬝ᵥ S *ᵥ q := by
    rw [hS, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    exact hpos _ fun h => hq (hec q h)
  have hSsymm : S.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply]
    simp only [S]
    ring
  obtain ⟨N, M', hN, hM'⟩ := exists_common_denominator
    fun i => e.repr (σ (e (finProdFinEquiv.symm i).1)) (finProdFinEquiv.symm i).2
  let M (a b : Fin m) : ℤ := M' (finProdFinEquiv (a, b))
  have hM (a b : Fin m) : e.repr (σ (e a)) b = (M a b : ℚ) / N := by
    simpa using hM' (finProdFinEquiv (a, b))
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hzs (u : Fin m → ℤ) : ∑ a, u a • e a = ec (fun a => (u a : ℚ)) := by
    simp only [ec, Int.cast_smul_eq_zsmul]
  let ρ (u : Fin m → ℤ) : Fin m → ℤ := fun b => ∑ a, u a * M a b
  have hρ (u : Fin m → ℤ) : ∑ b, ρ u b • e b = (N : ℚ) • σ (∑ a, u a • e a) := by
    have hσe (a : Fin m) : (N : ℚ) • σ (e a) = ∑ b, (M a b : ℚ) • e b := by
      conv_lhs => rw [← e.sum_repr (σ (e a))]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_smul, hM, mul_div_cancel₀ _ hNQ]
    simp_rw [← Int.cast_smul_eq_zsmul ℚ, map_sum, map_smul, Finset.smul_sum,
      smul_comm (N : ℚ), hσe, Finset.smul_sum, smul_smul, ρ]
    push_cast
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
  refine ⟨N, ρ, S.map (Rat.cast : ℚ → ℝ), hN, posDef_map_ratCast hSsymm hSpos,
    fun u v w x y hw hy => ?_⟩
  have hcast (q r : Fin m → ℤ) : ((fun a => (q a : ℝ)) ⬝ᵥ S.map (Rat.cast : ℚ → ℝ) *ᵥ
      fun a => (r a : ℝ)) = (((fun a => (q a : ℚ)) ⬝ᵥ S *ᵥ fun a => (r a : ℚ) : ℚ) : ℝ) := by
    simp [dotProduct, Matrix.mulVec]
  rw [hcast, hcast]
  rw [hρ, hzs, hzs, hzs] at hy
  rw [hzs, hzs, hzs] at hw
  set eu := ec fun a => (u a : ℚ)
  set ev := ec fun a => (v a : ℚ)
  set ew := ec fun a => (w a : ℚ)
  set ex := ec fun a => (x a : ℚ)
  set ey := ec fun a => (y a : ℚ)
  have h1 : T ev ey = N * T ew ex := by
    simp only [T]
    rw [← hy, ← hw, hσ, map_smul, hσσ, mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul,
      ← mul_assoc, hτc, ← mul_assoc]
  have h2 : T ey ev = N * T ex ew := by
    simp only [T]
    rw [← hy, ← hw, hσ, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc,
      hτc, mul_assoc]
  have key : (N : ℚ) * ((fun a => (w a : ℚ)) ⬝ᵥ S *ᵥ fun a => (x a : ℚ)) =
      (fun a => (v a : ℚ)) ⬝ᵥ S *ᵥ fun a => (y a : ℚ) := by
    rw [hS, hS, h1, h2]
    ring
  exact_mod_cast key


end RosatiGram

section Abelian

variable {k : Type} [Field k]

/-- Integer multiples of represented homomorphisms are represented. -/
theorem _root_.SectionConjecture.AV.Represented.zsmul {G : AbVar k}
    {f : G.Point k →+ G.Point k} (hf : Represented f) (n : ℤ) : Represented (n • f) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact hf.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (hf.nsmul _).neg

/-- Integral combinations of represented endomorphisms are represented. -/
theorem represented_sum_zsmul {G : AbVar k} {m : ℕ} {E : Fin m → (G.Point k →+ G.Point k)}
    (hE : ∀ a, Represented (E a)) (u : Fin m → ℤ) : Represented (∑ a, u a • E a) :=
  Represented.sum _ fun a _ => (hE a).zsmul (u a)

/-- **Finiteness of endomorphisms.** The integral endomorphisms of an abelian variety,
acting on its geometric points, form a free `ℤ`-module of finite rank; choose a basis.
Finite generation is `Standard.finite_endomorphisms`; divisibility of the points makes the
module torsion-free.
This is the choice of "a basis of rational endomorphisms chosen integral" in the proof
of `prop:sequence-implies-nondensity`, §2 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026); see Mumford, *Abelian Varieties*, §19, Theorem 3. -/
theorem exists_endomorphism_basis [CharZero k] [IsAlgClosed k] (G : AbVar k) :
    ∃ (m : ℕ) (E : Fin m → (G.Point k →+ G.Point k)), (∀ a, Represented (E a)) ∧
      (∀ u : Fin m → ℤ, ∑ a, u a • E a = 0 → u = 0) ∧
      ∀ f, Represented f → ∃ u : Fin m → ℤ, f = ∑ a, u a • E a := by
  have := Standard.finite_endomorphisms G k
  let R := LogBound.Projection.ring G k
  have : IsAddTorsionFree R := ⟨fun n hn f g h => by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := PowAPI.surj G k (Nat.pos_of_ne_zero hn) x
    change f.val (n • y) = g.val (n • y)
    rw [map_nsmul, map_nsmul]
    exact congrArg (fun φ : R => φ.val y) h⟩
  have : Module.IsTorsionFree ℤ R :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mpr inferInstance
  let b := (Module.Free.chooseBasis ℤ R).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ R))
  have hval (u : Fin _ → ℤ) : ((∑ a, u a • b a : R) : AddMonoid.End (G.Point k)) =
      ∑ a, u a • (b a).val := by
    simp
  refine ⟨_, fun a => (b a).val, fun a => (b a).2, fun u hu => ?_, fun f hf => ?_⟩
  · have h0 : (∑ a, u a • b a : R) = 0 := Subtype.ext (by rw [hval]; exact hu)
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent u h0)
  · refine ⟨fun a => b.repr ⟨f, hf⟩ a, ?_⟩
    have e := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [hval] at e
    exact e.symm

open scoped Matrix in
/-- **Positivity of the Rosati involution, in coordinates**: the polarization metric of §2,
`lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`02-sequences.tex`, lines 24–29 and 65–69: polarizations give Hermitian forms on the Lie
algebras, and the polarization adjoint belongs to rational homomorphisms). Embed `k` into
`ℂ`, fix a polarization `φ` with Rosati involution `f ↦ f†` on `End(G) ⊗ ℚ`, and let `Tr` be
the trace on `H₁(G(ℂ), ℚ)`. The witnesses are `N = deg φ`, `ρ u` the coordinates of the
integral endomorphism `N f_u†` (`N` kills `ker φ`), and `B a b = Tr (E a ∘ (E b)†)`, the
Gram matrix of the form `(x, y) ↦ Tr (x y†)`. That form is positive definite on
`End(G) ⊗ ℝ` (Mumford, *Abelian Varieties*, §21, Theorem 1; Milne, *Abelian Varieties*,
Chapter I, §14): on the Lie algebra `x†` acts by the adjoint of `x` for the Hermitian form of
`φ`, so `Tr (x x†)` is twice a Hilbert–Schmidt norm, and the analytic representation is
faithful on `End(G) ⊗ ℝ`. Cyclicity of the trace gives `N Tr (u v x†) = Tr (v (N u† x)†)`,
which is the identity below for `w = u v` and `y = (N u†) x`. -/
theorem exists_rosati_gram [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (G : AbVar k) {m : ℕ}
    (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (hind : ∀ u : Fin m → ℤ, ∑ a, u a • E a = 0 → u = 0)
    (hspan : ∀ f, Represented f → ∃ u : Fin m → ℤ, f = ∑ a, u a • E a) :
    ∃ (N : ℕ) (ρ : (Fin m → ℤ) → (Fin m → ℤ)) (B : Matrix (Fin m) (Fin m) ℝ),
      0 < N ∧ B.PosDef ∧
      ∀ u v w x y : Fin m → ℤ, (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a →
        (∑ a, ρ u a • E a).comp (∑ a, x a • E a) = ∑ a, y a • E a →
        (N : ℝ) * ((fun a => (w a : ℝ)) ⬝ᵥ B *ᵥ fun a => (x a : ℝ)) =
          (fun a => (v a : ℝ)) ⬝ᵥ B *ᵥ fun a => (y a : ℝ) := by
  obtain ⟨σ, hσ, hσσ, hpos⟩ := Standard.exists_positive_involution G
  let R := LogBound.Projection.ring G k
  let r : Fin m → R := fun a => ⟨E a, hE a⟩
  have hval (u : Fin m → ℤ) : (∑ a, u a • r a : R).val = ∑ a, u a • E a := by
    simp only [r, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul]
    rfl
  have hli : LinearIndependent ℤ r := Fintype.linearIndependent_iff.mpr fun u hu =>
    congrFun (hind u (by rw [← hval, hu]; rfl))
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range r) := by
    rintro f -
    obtain ⟨u, hu⟩ := hspan f.1 f.2
    have hf : f = ∑ a, u a • r a := Subtype.ext (by rw [hval]; exact hu)
    rw [hf]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let e := Algebra.TensorProduct.basis ℚ (Module.Basis.mk hli hsp)
  have he (u : Fin m → ℤ) : ∑ a, u a • e a =
      Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (∑ a, u a • r a) := by
    simp only [e, Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, map_sum, map_zsmul,
      Algebra.TensorProduct.includeRight_apply]
  have hmul (u v w : Fin m → ℤ)
      (h : (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a) :
      (∑ a, u a • e a) * (∑ a, v a • e a) = ∑ a, w a • e a := by
    rw [he, he, he, ← map_mul]
    congr 1
    exact Subtype.ext (by rw [Subring.coe_mul, hval, hval, hval]; exact h)
  obtain ⟨N, ρ, B, hN, hB, hid⟩ := exists_gram_of_positive_involution e σ hσ hσσ hpos
  exact ⟨N, ρ, B, hN, hB, fun u v w x y hw hy => hid u v w x y (hmul u v w hw) (hmul _ x y hy)⟩

/-- **Polarized faithful realization**, §2, `lemma:real-calculus`, of *The Abelian
Zilber–Pink Conjecture* (24 September 2026). Fix an embedding of `k` into `ℂ` and a
polarization. The real Lie algebra `W` of `G(ℂ)` with the real part of the
polarization's Hermitian form is a Euclidean space, and `End(G) ⊗ ℝ` acts on it
faithfully and multiplicatively. The adjoint of the action of `f` is the action of the
Rosati involute `f†`, and `n f†` is integral when `n` kills the kernel of the
polarization. Stated for any basis of the integral endomorphisms. -/
theorem exists_polarized_realization [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (G : AbVar k) {m : ℕ}
    (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (hind : ∀ u : Fin m → ℤ, ∑ a, u a • E a = 0 → u = 0)
    (hspan : ∀ f, Represented f → ∃ u : Fin m → ℤ, f = ∑ a, u a • E a) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W)),
      Function.Injective L ∧
      (∀ u v w : Fin m → ℤ, (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a →
        L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ))) ∧
      (∀ u : Fin m → ℤ, ∑ a, u a • E a = AddMonoidHom.id _ → L (fun a => (u a : ℝ)) = 1) ∧
      ∀ u : Fin m → ℤ, ∃ (N : ℕ) (v : Fin m → ℤ), 0 < N ∧
        star (L fun a => (u a : ℝ)) = (N : ℝ)⁻¹ • L (fun a => (v a : ℝ)) := by
  obtain ⟨N, ρ, B, hN, hB, hinv⟩ := exists_rosati_gram G E hE hind hspan
  obtain ⟨e, he⟩ := hspan _ Represented.id
  obtain ⟨L, hL, hmul, hone, hadj⟩ := exists_star_realization_of_gram E hind
    (fun a b => hspan _ ((hE a).comp (hE b))) ⟨e, he.symm⟩ hN ρ hB hinv
  exact ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, inferInstance, L, hL, hmul,
    hone, fun u => ⟨N, ρ u, hN, hadj u⟩⟩

/-- Integral combinations are additive in the coefficients. -/
theorem sum_nsmul_zsmul {G : AbVar k} {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k))
    (n : ℕ) (u : Fin m → ℤ) : ∑ a, (n • u) a • E a = n • ∑ a, u a • E a := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_assoc]

/-- Evaluation of an integral combination. -/
theorem sum_zsmul_apply {G : AbVar k} {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k))
    (u : Fin m → ℤ) (y : G.Point k) : (∑ a, u a • E a) y = ∑ a, u a • E a y := by
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]

/-- The rational orthogonal projectors, given a basis and a polarized realization.
Apply Kaplansky's formula to the rational idempotent onto `B`, and transfer the
operator identities back to points through faithfulness. -/
theorem exists_projectsOnto_starProjection [CharZero k] [IsAlgClosed k] {G : AbVar k} {m : ℕ}
    (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (hspan : ∀ f, Represented f → ∃ u : Fin m → ℤ, f = ∑ a, u a • E a)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (L : (Fin m → ℝ) →ₗ[ℝ] (W →L[ℝ] W)) (hL : Function.Injective L)
    (hmul : ∀ u v w : Fin m → ℤ, (∑ a, u a • E a).comp (∑ a, v a • E a) = ∑ a, w a • E a →
      L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ)))
    (hone : ∀ u : Fin m → ℤ, ∑ a, u a • E a = AddMonoidHom.id _ → L (fun a => (u a : ℝ)) = 1)
    (hadj : ∀ u : Fin m → ℤ, ∃ (N : ℕ) (v : Fin m → ℤ), 0 < N ∧
      star (L fun a => (u a : ℝ)) = (N : ℝ)⁻¹ • L (fun a => (v a : ℝ)))
    (B : Subvariety G) : ∃ z, ProjectsOnto E z B ∧ IsStarProjection (L z) := by
  have hczi (u v : Fin m → ℤ) (h : L (fun a => (u a : ℝ)) = L (fun a => (v a : ℝ))) :
      u = v :=
    funext fun a => by exact_mod_cast congr_fun (hL h) a
  have hczn (n : ℕ) (u : Fin m → ℤ) :
      L (fun a => ((n • u) a : ℝ)) = n • L (fun a => (u a : ℝ)) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n (L _), ← map_smul]
    exact congrArg L (funext fun a => by simp)
  have hmul' (u v : Fin m → ℤ) : ∃ w : Fin m → ℤ,
      L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = L (fun a => (w a : ℝ)) := by
    obtain ⟨w, hw⟩ := hspan _ ((represented_sum_zsmul hE u).comp (represented_sum_zsmul hE v))
    exact ⟨w, hmul u v w hw⟩
  have hone' : ∃ u : Fin m → ℤ, L (fun a => (u a : ℝ)) = 1 := by
    obtain ⟨u, hu⟩ := hspan _ Represented.id
    exact ⟨u, hone u hu.symm⟩
  -- transfer an operator identity `L u * L v = n • L w` to the endomorphisms
  have htrans (u v w : Fin m → ℤ) (n : ℕ)
      (h : L (fun a => (u a : ℝ)) * L (fun a => (v a : ℝ)) = n • L (fun a => (w a : ℝ))) :
      (∑ a, u a • E a).comp (∑ a, v a • E a) = n • ∑ a, w a • E a := by
    obtain ⟨w', hw'⟩ := hspan _ ((represented_sum_zsmul hE u).comp (represented_sum_zsmul hE v))
    have h' := hmul u v w' hw'
    rw [h, ← hczn] at h'
    rw [hw', ← hczi _ _ h', sum_nsmul_zsmul]
  obtain ⟨f, N, hf, hN, himg, hfix⟩ := exists_subvariety_idempotent B
  obtain ⟨p, rfl⟩ := hspan f hf
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpp : L (fun a => (p a : ℝ)) * L (fun a => (p a : ℝ)) =
      N • L (fun a => (p a : ℝ)) := by
    rw [hmul p p (N • p) (by
      ext y
      rw [AddMonoidHom.comp_apply, hfix _ (himg y), sum_nsmul_zsmul, AddMonoidHom.smul_apply]),
      hczn]
  have hPR : IsRationalIn L ((N : ℝ)⁻¹ • L (fun a => (p a : ℝ))) :=
    isRationalIn_iff.mpr ⟨N, p, hN, rfl⟩
  have hP : ((N : ℝ)⁻¹ • L (fun a => (p a : ℝ))) * ((N : ℝ)⁻¹ • L (fun a => (p a : ℝ))) =
      (N : ℝ)⁻¹ • L (fun a => (p a : ℝ)) := by
    rw [smul_mul_assoc, mul_smul_comm, hpp, ← Nat.cast_smul_eq_nsmul ℝ N (L _), smul_smul,
      smul_smul]
    congr 1
    field_simp
  obtain ⟨Q, hQR, hQ, hQP, hPQ⟩ :=
    exists_rational_starProjection hL hmul' hone' hadj hPR hP
  obtain ⟨M, v, hM, rfl⟩ := isRationalIn_iff.mp hQR
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hvp : L (fun a => (v a : ℝ)) * L (fun a => (p a : ℝ)) = M • L (fun a => (p a : ℝ)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul] at hQP
    have := congrArg (fun X => ((M : ℝ) * N) • X) hQP
    simp only [smul_smul] at this
    rw [show (M : ℝ) * N * ((M : ℝ)⁻¹ * (N : ℝ)⁻¹) = 1 by field_simp, one_smul,
      show (M : ℝ) * N * (N : ℝ)⁻¹ = M by field_simp] at this
    rw [this, Nat.cast_smul_eq_nsmul]
  have hpv : L (fun a => (p a : ℝ)) * L (fun a => (v a : ℝ)) = N • L (fun a => (v a : ℝ)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul] at hPQ
    have := congrArg (fun X => ((M : ℝ) * N) • X) hPQ
    simp only [smul_smul] at this
    rw [show (M : ℝ) * N * ((N : ℝ)⁻¹ * (M : ℝ)⁻¹) = 1 by field_simp, one_smul,
      show (M : ℝ) * N * (M : ℝ)⁻¹ = N by field_simp] at this
    rw [this, Nat.cast_smul_eq_nsmul]
  have hgf := htrans v p p M hvp
  have hfg := htrans p v v N hpv
  set g := ∑ a, v a • E a with hg
  set f := ∑ a, p a • E a with hf'
  have hfgy (y : G.Point k) : f (g y) = N • g y := by
    rw [← AddMonoidHom.comp_apply, hfg, AddMonoidHom.smul_apply]
  have hgfy (y : G.Point k) : g (f y) = M • f y := by
    rw [← AddMonoidHom.comp_apply, hgf, AddMonoidHom.smul_apply]
  have hNv (y : G.Point k) : ∑ a, (N • v) a • E a y = N • g y := by
    rw [← sum_zsmul_apply, sum_nsmul_zsmul, AddMonoidHom.smul_apply]
  refine ⟨fun a => (v a : ℝ) / M, ⟨N * M, N • v, Nat.mul_pos hN hM, fun a => ?_, fun y => ?_,
    fun y hy => ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  · rw [hNv, ← hfgy]
    exact himg _
  · rw [hNv, ← map_nsmul, ← hfix y hy, hgfy, hfix y hy, smul_smul, mul_comm]
  · have e : L (fun a => (v a : ℝ) / M) = (M : ℝ)⁻¹ • L (fun a => (v a : ℝ)) := by
      rw [← map_smul]
      exact congrArg L (funext fun a => by simp [div_eq_inv_mul])
    rw [e]
    exact hQ

end Abelian

end SectionConjecture.Phase2
