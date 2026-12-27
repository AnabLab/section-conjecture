import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import SectionConjecture.Standard.BrauerLattice
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.CrossedProduct.Splitting.Class

/-!
# Cocycles of Brauer classes that vanish at a point

Let `A` be a central simple algebra over the function field `K` of a curve. If near a closed point
`x` it comes from an Azumaya algebra whose fibre at `x` is a matrix algebra, then for every finite
Galois extension `E/K` that splits `A`, the class of `A` is given by a two-cocycle of `E/K` whose
values are `≡ 1` modulo the maximal ideals over `x` (`hasTrivialCocycleAt_of_isAzumaya`).
-/

open IsLocalRing TauCeti TauCeti.BrauerGroup Matrix
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- Let `O` be a valuation ring of `K` and `E/K` a finite Galois extension. A class of `Br(K)`
**has a cocycle for `E/K` that is trivial at `O`** if it is the class of the crossed product of a
two-cocycle `w : Gal(E/K)² → Eˣ` such that `w(σ, τ) ≡ 1` modulo the maximal ideal of every
valuation ring of `E` over `O`. If `O` is the local ring of a curve over a field of characteristic
zero at a closed point `x`, this implies that `E` splits the class, and that the class is unramified
at `x` with value zero in the Brauer group of the residue field of `x`. -/
def HasTrivialCocycleAt {K : Type} [Field K] (O : ValuationSubring K) (E : Type) [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] (x : _root_.BrauerGroup.{0, 0} K) :
    Prop :=
  ∃ w : TwoCocycle K E, crossedProductClass w = x ∧
    ∀ (σ τ : E ≃ₐ[K] E) (W : ValuationSubring E), W.comap (algebraMap K E) = O →
      W.valuation ((w.toFun σ τ : E) - 1) < 1

namespace BrauerLocalCocycle

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem twist_aux {G : Type*} [CommGroup G] {c₁ c₂ c₃ c₄ p q r s t u : G}
    (h : c₁ * c₂ = c₃ * c₄) :
    c₁ * p * q⁻¹ * r * (c₂ * s * r⁻¹ * t) = c₃ * p * u⁻¹ * s * (c₄ * u * q⁻¹ * t) := by
  calc _ = c₁ * c₂ * (p * q⁻¹ * s * t) * (r * r⁻¹) := by ac_rfl
    _ = c₃ * c₄ * (p * q⁻¹ * s * t) * (u⁻¹ * u) := by rw [h, mul_inv_cancel, inv_mul_cancel]
    _ = _ := by ac_rfl

/-- A cocycle may be changed by the coboundary of any cochain. -/
theorem exists_twist (c : TwoCocycle K E) (y : (E ≃ₐ[K] E) → Eˣ) :
    ∃ w : TwoCocycle K E, c.Cohomologous w ∧ ∀ σ τ,
      (w.toFun σ τ : E) = c.toFun σ τ * σ (y τ : E) * (↑(y (σ * τ))⁻¹ : E) * y σ := by
  let f : (E ≃ₐ[K] E) → (E ≃ₐ[K] E) → Eˣ := fun σ τ ↦
    c.toFun σ τ * (σ • y τ) * (y (σ * τ))⁻¹ * y σ
  have hf (σ τ : E ≃ₐ[K] E) :
      (f σ τ : E) = c.toFun σ τ * σ (y τ : E) * (↑(y (σ * τ))⁻¹ : E) * y σ := by
    simp only [f, Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe]
  let w : TwoCocycle K E := ⟨f, fun σ τ ρ ↦ by
    have h := c.isMulCocycle₂ σ τ ρ
    dsimp only at h ⊢
    simp only [f, smul_mul', smul_inv', mul_assoc σ τ ρ, ← mul_smul]
    exact twist_aux h⟩
  exact ⟨w, TwoCocycle.cohomologous_iff.mpr ⟨y, hf⟩, hf⟩

variable (O : ValuationSubring K)

/-- The elements of the integral closure of `O` in `E` that lie in the maximal ideal of a valuation
ring `W` over `O` form a maximal ideal. -/
theorem exists_isMaximal_of_comap_eq [FiniteDimensional K E] (W : ValuationSubring E)
    (hW : W.comap (algebraMap K E) = O) :
    ∃ M : Ideal (integralClosure O E), M.IsMaximal ∧ ∀ x ∈ M, W.valuation (x : E) < 1 := by
  have hOW' (a : K) : a ∈ O ↔ algebraMap K E a ∈ W := by
    rw [← hW]
    rfl
  have hOW (a : O) : algebraMap K E a ∈ W := (hOW' a).mp a.2
  have hSW (x : integralClosure O E) : (x : E) ∈ W := by
    have hx : IsIntegral O (x : E) := x.2
    let i : O →+* W := ((algebraMap K E).comp O.subtype).codRestrict W hOW
    have hx' : IsIntegral W (x : E) := by
      obtain ⟨f, hf, hfx⟩ := hx
      refine ⟨f.map i, hf.map i, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hfx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
    rw [← hy]
    exact y.2
  let j : integralClosure O E →+* W :=
    ((integralClosure O E).val : integralClosure O E →+* E).codRestrict W hSW
  let M : Ideal (integralClosure O E) := (maximalIdeal W).comap j
  have hMO : M.comap (algebraMap O (integralClosure O E)) = maximalIdeal O := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, not_iff_not]
    constructor
    · rintro ⟨u, hu⟩
      by_cases ha : (a : K) = 0
      · exfalso
        have h0 : (u : W) = 0 := by
          rw [hu, show a = 0 from Subtype.ext ha, map_zero, map_zero]
        exact u.ne_zero h0
      · have h1 : (algebraMap K E a) * ((↑u⁻¹ : W) : E) = 1 := by
          have h2 := congrArg Subtype.val u.mul_inv
          rw [hu] at h2
          exact h2
        have h3 : (a : K)⁻¹ ∈ O := by
          rw [hOW', map_inv₀, ← eq_inv_of_mul_eq_one_right h1]
          exact (↑u⁻¹ : W).2
        exact IsUnit.of_mul_eq_one ⟨_, h3⟩ (Subtype.ext (mul_inv_cancel₀ ha))
    · exact fun h ↦ (h.map (algebraMap O (integralClosure O E))).map j
  have : (M.comap (algebraMap O (integralClosure O E))).IsMaximal := hMO ▸ inferInstance
  refine ⟨M, Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) M this, fun x hx ↦ ?_⟩
  exact (W.valuation_lt_one_iff ⟨x, hSW x⟩).mp hx

/-- The integral closure of a discrete valuation ring in a finite separable extension is a
principal ideal domain with finitely many maximal ideals. -/
theorem integralClosure_semilocal [IsDiscreteValuationRing O] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] : IsFractionRing (integralClosure O E) E ∧
      Module.Finite O (integralClosure O E) ∧ Finite (MaximalSpectrum (integralClosure O E)) ∧
      IsPrincipalIdealRing (integralClosure O E) := by
  have h1 : IsFractionRing (integralClosure O E) E :=
    integralClosure.isFractionRing_of_finite_extension K E
  have h2 : Module.Finite O (integralClosure O E) := IsIntegralClosure.finite O K E _
  have h3 : IsDedekindDomain (integralClosure O E) := integralClosure.isDedekindDomain O K E
  have : Module.IsTorsionFree O (integralClosure O E) := inferInstance
  have h4 : {I : Ideal (integralClosure O E) | I.IsMaximal}.Finite := by
    refine (IsDedekindDomain.primesOver_finite (maximalIdeal O) (integralClosure O E)).subset ?_
    intro I hI
    have hI' : I.IsMaximal := hI
    have : (I.comap (algebraMap O (integralClosure O E))).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := O) I
    exact ⟨hI'.isPrime, ⟨(eq_maximalIdeal this).symm⟩⟩
  refine ⟨h1, h2, ?_, IsPrincipalIdealRing.of_finite_maximals h4⟩
  have := h4.to_subtype
  exact Finite.of_injective (fun M : MaximalSpectrum (integralClosure O E) ↦
    (⟨M.1, M.2⟩ : {I : Ideal (integralClosure O E) | I.IsMaximal}))
    fun M N h ↦ MaximalSpectrum.ext (congrArg Subtype.val h)

/-- If `a` and `b` are `≡ 1` modulo the maximal ideal of a valuation ring, so is `b / a`. -/
theorem valuation_div_sub_one_lt {W : ValuationSubring E} {a b : E} (ha : W.valuation (a - 1) < 1)
    (hb : W.valuation (b - 1) < 1) {w : E} (h : w * a = b) : W.valuation (w - 1) < 1 := by
  have ha1 : W.valuation a = 1 := by
    have := Valuation.map_one_add_of_lt W.valuation ha
    rwa [add_sub_cancel] at this
  have h1 : (w - 1) * a = (b - 1) - (a - 1) := by rw [sub_mul, h]; ring
  have h2 := congrArg W.valuation h1
  rw [map_mul, ha1, mul_one] at h2
  rw [h2]
  exact Valuation.map_sub_lt _ hb ha

/-- Congruences with constant matrices modulo all maximal ideals are preserved by automorphisms. -/
theorem map_equiv_map_mk {S : Type*} [CommRing S] {m : Type*} (s : S ≃+* S) {Y D : Matrix m m S}
    (hD : D.map s = D)
    (hY : ∀ M : Ideal S, M.IsMaximal → Y.map (Ideal.Quotient.mk M) = D.map (Ideal.Quotient.mk M))
    (M : Ideal S) (hM : M.IsMaximal) :
    (Y.map s).map (Ideal.Quotient.mk M) = D.map (Ideal.Quotient.mk M) := by
  have hM' : (M.comap (s : S →+* S)).IsMaximal := Ideal.comap_isMaximal_of_surjective _ s.surjective
  rw [← hD]
  ext u v
  have h1 := congrFun (congrFun (hY _ hM') u) v
  have h2 : s (Y u v) - s (D u v) ∈ M := by
    rw [← map_sub]
    exact Ideal.Quotient.eq.mp h1
  exact Ideal.Quotient.eq.mpr h2

/-- **Normalizing descent data.** Let `S` be a principal ideal domain with fraction field `E`, on
which `Gal(E/K)` acts, and `c` the cocycle of the descent data `g_σ ∈ GL_m(E)` of a splitting `φ`.
Suppose that matrices `R i j` over `E` with `g_σ σ(R i j) = R i j g_σ` are, in some basis `W`,
integral and equal to the matrix units modulo every maximal ideal of `S`. Then `c` is cohomologous
to a cocycle with values `b / a`, where `a, b ∈ S` are `≡ 1` modulo every maximal ideal. -/
theorem exists_cohomologous_of_single [FiniteDimensional K E] [IsGalois K E] {A : Type} [Ring A]
    [Algebra K A] {m : ℕ} [NeZero m] (φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin m) (Fin m) E)
    {S : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra S E]
    [IsFractionRing S E] (s : (E ≃ₐ[K] E) → S ≃+* S)
    (hs : ∀ σ y, algebraMap S E (s σ y) = σ (algebraMap S E y))
    (R : Fin m → Fin m → Matrix (Fin m) (Fin m) E)
    (hg : ∀ σ i j, (splittingConjugator φ σ : Matrix (Fin m) (Fin m) E) * (R i j).map σ =
      R i j * splittingConjugator φ σ)
    (W : GL (Fin m) E) (x : Fin m → Fin m → Matrix (Fin m) (Fin m) S)
    (hx : ∀ i j, ∀ M : Ideal S, M.IsMaximal →
      (x i j).map (Ideal.Quotient.mk M) = Matrix.single i j 1)
    (hρx : ∀ i j, R i j * W = W * (x i j).map (algebraMap S E)) :
    ∃ w : TwoCocycle K E, (cocycleOfSplitting φ).Cohomologous w ∧ ∀ σ τ, ∃ a b : S,
      (∀ M : Ideal S, M.IsMaximal → a - 1 ∈ M ∧ b - 1 ∈ M) ∧
        (w.toFun σ τ : E) * algebraMap S E a = algebraMap S E b := by
  classical
  let z : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  let x' (σ : E ≃ₐ[K] E) (i j : Fin m) : Matrix (Fin m) (Fin m) S := (x i j).map (s σ)
  have hx' (σ : E ≃ₐ[K] E) (i j : Fin m) (M : Ideal S) (hM : M.IsMaximal) :
      (x' σ i j).map (Ideal.Quotient.mk M) = Matrix.single i j 1 := by
    refine (map_equiv_map_mk (s σ) (D := Matrix.single i j 1) (by simp [Matrix.map_single])
      (fun M hM ↦ ?_) M hM).trans ?_
    · rw [hx i j M hM, Matrix.map_single, map_one]
    · rw [Matrix.map_single, map_one]
  -- the descent data
  let g := splittingConjugator φ
  let mσ (σ : E ≃ₐ[K] E) : GL (Fin m) E →* GL (Fin m) E :=
    Matrix.GeneralLinearGroup.map (σ : E →+* E)
  have hmσ (σ : E ≃ₐ[K] E) (Y : GL (Fin m) E) : ((mσ σ Y : GL (Fin m) E) :
      Matrix (Fin m) (Fin m) E) = (Y : Matrix (Fin m) (Fin m) E).map σ := rfl
  let h (σ : E ≃ₐ[K] E) : GL (Fin m) E := W⁻¹ * g σ * mσ σ W
  have hh (σ : E ≃ₐ[K] E) (i j : Fin m) :
      (h σ : Matrix (Fin m) (Fin m) E) * (x' σ i j).map (algebraMap S E) =
        (x i j).map (algebraMap S E) * h σ := by
    have h1 : (x' σ i j).map (algebraMap S E) = ((x i j).map (algebraMap S E)).map σ := by
      ext u v
      exact hs σ _
    have h2 : (W : Matrix (Fin m) (Fin m) E).map σ * ((x i j).map (algebraMap S E)).map σ =
        (R i j).map σ * (W : Matrix (Fin m) (Fin m) E).map σ := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hρx]
    have h3 : ((W⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) * R i j =
        (x i j).map (algebraMap S E) * ((W⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) := by
      calc _ = ((W⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) * (R i j * W) *
            ((W⁻¹ : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) := by
              rw [mul_assoc, mul_assoc (R i j), Units.mul_inv, mul_one]
        _ = _ := by rw [hρx, ← mul_assoc, Units.inv_mul, one_mul]
    simp only [h, Units.val_mul, hmσ]
    rw [h1, mul_assoc, h2, ← mul_assoc, mul_assoc _ (g σ : Matrix (Fin m) (Fin m) E), hg,
      ← mul_assoc, h3]
    simp only [mul_assoc, g]
  choose y H hyH hH using fun σ ↦ BrauerLattice.exists_smul_one_mod z (h σ) x (x' σ) hx (hx' σ)
    (hh σ)
  obtain ⟨w, hcw, hw⟩ := exists_twist (cocycleOfSplitting φ) y
  refine ⟨w, hcw, fun σ τ ↦ ?_⟩
  -- the cocycle relation for the `h σ`
  have hrel : Matrix.GeneralLinearGroup.scalar (Fin m) ((cocycleOfSplitting φ).toFun σ τ) *
      (h σ * mσ σ (h τ)) = h (σ * τ) := by
    have h1 := scalar_cocycleOfSplitting_mul φ σ τ
    have h2 : mσ σ (mσ τ W) = mσ (σ * τ) W := by
      ext u v
      rfl
    have h3 (c : Eˣ) (Y : GL (Fin m) E) : Matrix.GeneralLinearGroup.scalar (Fin m) c * Y =
        Y * Matrix.GeneralLinearGroup.scalar (Fin m) c :=
      Units.ext (Matrix.scalar_commute (c : E) (fun _ ↦ mul_comm _ _)
        (Y : Matrix (Fin m) (Fin m) E)).eq
    simp only [h, g]
    rw [← h1, map_mul, map_mul, map_inv, h2]
    change _ = W⁻¹ * (_ * (splittingConjugator φ σ * mσ σ (splittingConjugator φ τ))) * _
    simp only [mul_assoc]
    rw [mul_inv_cancel_left, ← mul_assoc, h3, mul_assoc]
  have hrel' : (w.toFun σ τ : E) • (H σ * (H τ).map (s σ)).map (algebraMap S E) =
      (H (σ * τ)).map (algebraMap S E) := by
    have h1 := congrArg (Units.val : GL (Fin m) E → Matrix (Fin m) (Fin m) E) hrel
    have h2 : ((H τ).map (s σ)).map (algebraMap S E) = ((H τ).map (algebraMap S E)).map σ := by
      ext u v
      exact hs σ _
    have h3 : (((y τ : E) • (H τ).map (algebraMap S E))).map σ =
        σ (y τ : E) • ((H τ).map (algebraMap S E)).map σ := Matrix.map_smul' _ _ _ (map_mul σ)
    simp only [Units.val_mul, hmσ] at h1
    rw [hyH, hyH, hyH, h3] at h1
    have h4 : ((Matrix.GeneralLinearGroup.scalar (Fin m) ((cocycleOfSplitting φ).toFun σ τ) :
        GL (Fin m) E) : Matrix (Fin m) (Fin m) E) =
          ((cocycleOfSplitting φ).toFun σ τ : E) • 1 := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [h4, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at h1
    rw [Matrix.map_mul, h2, hw]
    have h5 := congrArg (((y (σ * τ))⁻¹ : Eˣ) • ·) h1
    simp only [Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h5
    rw [← h5]
    congr 1
    ring
  have hmap (M : Ideal S) (hM : M.IsMaximal) :
      ((H τ).map (s σ)).map (Ideal.Quotient.mk M) = 1 := by
    refine (map_equiv_map_mk (s σ) (D := 1) (by simp) (fun M hM ↦ ?_) M hM).trans (by simp)
    rw [hH τ M hM]
    simp
  have key (Y : Matrix (Fin m) (Fin m) S) (M : Ideal S)
      (hY : Y.map (Ideal.Quotient.mk M) = 1) : Y z z - 1 ∈ M := by
    have h1 := congrFun (congrFun hY z) z
    rwa [Matrix.map_apply, Matrix.one_apply_eq, ← map_one (Ideal.Quotient.mk M),
      Ideal.Quotient.eq] at h1
  refine ⟨(H σ * (H τ).map (s σ)) z z, H (σ * τ) z z, fun M hM ↦ ⟨key _ M ?_, key _ M
    (hH _ M hM)⟩, congrFun (congrFun hrel' z) z⟩
  rw [Matrix.map_mul, hH σ M hM, hmap M hM, one_mul]

section Main

variable [FiniteDimensional K E] [IsGalois K E] {A : Type} [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  {B : Type} [Ring B] [Algebra O B]

variable (K) in
/-- The elements of an `O`-algebra `B` as matrices over a field that splits its generic fibre. -/
noncomputable def orderRep {m : ℕ} (e : K ⊗[O] B ≃ₐ[K] A)
    (φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin m) (Fin m) E) : B →+* Matrix (Fin m) (Fin m) E :=
  ((φ : E ⊗[K] A →+* Matrix (Fin m) (Fin m) E).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[K] E ⊗[K] A).toRingHom).comp
      ((e : K ⊗[O] B →+* A).comp
        (Algebra.TensorProduct.includeRight : B →ₐ[O] K ⊗[O] B).toRingHom)

omit [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] in
/-- The matrix of `b` is the image of `1 ⊗ e (1 ⊗ b)` under the splitting. -/
theorem orderRep_apply {m : ℕ} (e : K ⊗[O] B ≃ₐ[K] A)
    (φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin m) (Fin m) E) (b : B) :
    orderRep K O e φ b = φ (1 ⊗ₜ e (1 ⊗ₜ b)) := rfl

omit [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] in
/-- The matrices of the elements of `B` are compatible with multiplication by `O`. -/
theorem orderRep_smul {m : ℕ} (e : K ⊗[O] B ≃ₐ[K] A)
    (φ : E ⊗[K] A ≃ₐ[E] Matrix (Fin m) (Fin m) E) (a : O) (b : B) :
    orderRep K O e φ (a • b) = algebraMap K E a • orderRep K O e φ b := by
  have h1 : (1 : K) ⊗ₜ[O] (a • b) = (a : K) • ((1 : K) ⊗ₜ[O] b) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  rw [orderRep_apply, orderRep_apply, h1, map_smul, TensorProduct.tmul_smul, ← map_smul,
    algebraMap_smul]

end Main

end BrauerLocalCocycle

open BrauerLocalCocycle in
/-- **An Azumaya algebra with split closed fibre gives a cocycle that is trivial at the point.**
Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`, and `A` a
central simple `K`-algebra that is the generic fibre of an Azumaya algebra `B` over `O` whose closed
fibre is a matrix algebra over `κ`. If a finite Galois extension `E/K` splits `A`, then the class of
`A` is that of a two-cocycle of `E/K` that is `≡ 1` modulo the maximal ideal of every valuation ring
of `E` over `O`. (`E/K` may ramify at `O`.)

Proof. Let `S` be the integral closure of `O` in `E`, a semilocal principal ideal domain. `B` acts
on `Eⁿ` through a splitting of `E ⊗ A`. It stabilizes a free `S`-lattice of rank `n`, and as
`κ ⊗ B = M_n(κ)`, one can choose the basis such that lifts `b_{ij} ∈ B` of the matrix units act as
matrix units modulo every maximal ideal of `S`. The descent data `g_σ ∈ GL_n(E)`, for which
`g_σ σ(g_τ) = c(σ, τ)⁻¹ g_{στ}`, commute with the action of `B` in the semilinear sense. So up to
scalars they have entries in `S`, and are the identity modulo every maximal ideal. -/
theorem hasTrivialCocycleAt_of_isAzumaya {K : Type} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] {B : Type} [Ring B] [Algebra O B] [IsAzumaya O B]
    (e : K ⊗[O] B ≃ₐ[K] A) {n : ℕ}
    (e' : ResidueField O ⊗[O] B ≃ₐ[ResidueField O] Matrix (Fin n) (Fin n) (ResidueField O))
    (hE : TauCeti.Algebra.IsSplittingField K A E) :
    HasTrivialCocycleAt O E (mk (CSA.of K A)) := by
  classical
  obtain ⟨m, ⟨φ⟩⟩ := hE
  have hm0 : m ≠ 0 := ne_zero_of_algEquiv_matrix E φ
  have : NeZero m := ⟨hm0⟩
  obtain rfl : m = n := by
    have : Module.Free O B := Module.free_of_flat_of_isLocalRing
    have h1 := φ.toLinearEquiv.finrank_eq
    have h2 := e'.toLinearEquiv.finrank_eq
    have h3 := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange] at h1 h2 h3
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at h1 h2
    exact Nat.mul_self_inj.mp (h1.symm.trans (h3.symm.trans h2))
  obtain ⟨hfrac, hfin, hmax, hpid⟩ := integralClosure_semilocal (E := E) O
  let S := integralClosure O E
  let ρ := orderRep K O e φ
  -- a stable lattice
  obtain ⟨F, hF⟩ := (Module.Finite.fg_top : (⊤ : Submodule O B).FG)
  let L : Submodule S (Matrix (Fin m) (Fin m) E) := Submodule.span S (ρ '' F)
  have hL (b : B) : ρ b ∈ L := by
    have hb : b ∈ Submodule.span O (F : Set B) := hF ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have h : ρ (a • x) = algebraMap O S a • ρ x := by
        rw [← algebraMap_smul E (algebraMap O S a)]
        exact orderRep_smul O e φ a x
      rw [h]
      exact Submodule.smul_mem _ _ hx
  obtain ⟨U, r, hr⟩ := BrauerLattice.exists_conj_integral ρ L
    (Submodule.fg_span (F.finite_toSet.image _)) hL
  have hrsmul (a : O) (b : B) : r (a • b) = algebraMap O S a • r b := by
    apply Matrix.map_injective (IsFractionRing.injective S E)
    apply (Units.isUnit U).mul_left_cancel
    dsimp only
    rw [← hr, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, ← hr]
    change orderRep K O e φ (a • b) * _ = _
    rw [orderRep_smul, Matrix.smul_mul]
    rfl
  -- the closed fibre
  let q : B →+* Matrix (Fin m) (Fin m) (ResidueField O) :=
    (e' : ResidueField O ⊗[O] B →+* _).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[O] ResidueField O ⊗[O] B).toRingHom
  have hqsurj : Function.Surjective q :=
    e'.surjective.comp (TensorProduct.mk_surjective O B (ResidueField O)
      IsLocalRing.residue_surjective)
  have hker (b : B) (hb : q b = 0) (M : Ideal S) (hM : M.IsMaximal) (i j : Fin m) :
      r b i j ∈ M := by
    have h1 : (1 : ResidueField O) ⊗ₜ[O] b = 0 := (map_eq_zero_iff e' e'.injective).mp hb
    have h2 : b ∈ maximalIdeal O • (⊤ : Submodule O B) := by
      rw [← LinearMap.ker_tensorProductMk]
      exact h1
    clear h1 hb
    induction h2 using Submodule.smul_induction_on' with
    | smul a ha x _ =>
      rw [hrsmul, Matrix.smul_apply, smul_eq_mul]
      refine Ideal.mul_mem_right _ _ ?_
      have h3 : (M.under O).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
      have h4 : a ∈ M.under O := by rwa [eq_maximalIdeal h3]
      exact h4
    | add x _ y _ hx hy =>
      rw [map_add, Matrix.add_apply]
      exact add_mem hx hy
  choose b hb using fun i j ↦ hqsurj (Matrix.single i j 1)
  obtain ⟨V, hV⟩ := BrauerLattice.exists_conj_single r q hker b hb
  let V' : GL (Fin m) E := Matrix.GeneralLinearGroup.map (algebraMap S E) V
  let W : GL (Fin m) E := U * V'
  let x (i j : Fin m) : Matrix (Fin m) (Fin m) S := (V⁻¹ : GL (Fin m) S) * r (b i j) * V
  have hx (i j : Fin m) (M : Ideal S) (hM : M.IsMaximal) :
      (x i j).map (Ideal.Quotient.mk M) = Matrix.single i j 1 := by
    simp only [x]
    rw [mul_assoc, Matrix.map_mul, hV i j M hM, ← Matrix.map_mul, ← mul_assoc, Units.inv_mul,
      one_mul]
    ext s t
    simp [Matrix.single_apply, apply_ite]
  have hρx (i j : Fin m) : ρ (b i j) * W = W * (x i j).map (algebraMap S E) := by
    have h1 : ((V' : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) =
      (V : Matrix (Fin m) (Fin m) S).map (algebraMap S E) := rfl
    simp only [W, x, Units.val_mul]
    rw [← mul_assoc, hr, mul_assoc, mul_assoc, h1, ← Matrix.map_mul, ← Matrix.map_mul,
      ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hg (σ : E ≃ₐ[K] E) (y : B) :
      (splittingConjugator φ σ : Matrix (Fin m) (Fin m) E) * (ρ y).map σ =
        ρ y * splittingConjugator φ σ := by
    have h1 := splittingConjugator_mul_mul_inv φ σ ((ρ y).map σ)
    have h2 : splittingAut φ σ ((ρ y).map σ) = ρ y := by
      rw [splittingAut_map]
      change φ (Algebra.TensorProduct.congr σ .refl (φ.symm (φ (1 ⊗ₜ e (1 ⊗ₜ y))))) = _
      rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      change φ (σ 1 ⊗ₜ _) = _
      rw [map_one]
      rfl
    rw [h2, ← Matrix.coe_units_inv] at h1
    conv_rhs => rw [← h1]
    rw [mul_assoc _ _ (splittingConjugator φ σ : Matrix (Fin m) (Fin m) E)]
    change _ = _ * (((splittingConjugator φ σ)⁻¹ : GL (Fin m) E) *
      (splittingConjugator φ σ : Matrix (Fin m) (Fin m) E))
    rw [Units.inv_mul, mul_one]
  let s (σ : E ≃ₐ[K] E) : S ≃+* S := (σ.restrictScalars O).mapIntegralClosure.toRingEquiv
  obtain ⟨w, hcw, hw⟩ := exists_cohomologous_of_single φ s (fun _ _ ↦ rfl) (fun i j ↦ ρ (b i j))
    (fun σ i j ↦ hg σ _) W x hx hρx
  refine ⟨w, ?_, fun σ τ W₀ hW₀ ↦ ?_⟩
  · rw [← crossedProductClass_eq_of_cohomologous hcw, crossedProductClass_cocycleOfSplitting]
  obtain ⟨M, hM, hMW⟩ := exists_isMaximal_of_comap_eq O W₀ hW₀
  obtain ⟨a, b, hab, h⟩ := hw σ τ
  exact valuation_div_sub_one_lt (hMW _ (hab M hM).1) (hMW _ (hab M hM).2) h

end SectionConjecture.Standard
