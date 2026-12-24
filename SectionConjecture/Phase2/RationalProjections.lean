import Mathlib.Analysis.InnerProductSpace.Adjoint
import SectionConjecture.Phase2.ScaledProjectors
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Standard.Endomorphisms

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
algebra and is proved here, as is the choice of the basis. The realization is stated with
`sorry`; the idempotent comes from `Phase2.PoincareIdempotent`.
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
  sorry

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
