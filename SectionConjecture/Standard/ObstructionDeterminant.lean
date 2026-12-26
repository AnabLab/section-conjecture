import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.Standard.BrauerObstruction

/-!
# The Brauer obstruction is killed by the dimension of the Riemann–Roch space

Let `D` be a divisor on `X_{K̄}` with invariant class, `σ D - D = div g_σ`, and obstruction cocycle
`c(σ, τ) = g_σ · σ g_τ / g_{στ}`. Then `f ↦ g_σ · σ f` maps the Riemann–Roch space `L(D)` to
itself, and these semilinear maps compose up to the scalars `c(σ, τ)`. Their matrices `M_σ` in a
basis satisfy `M_σ · σ(M_τ) = c(σ, τ) M_{στ}`, and the determinants show that `c ^ dim L(D)` is a
coboundary (`IsObstruction.isUnitCoboundary_pow_dim`).

This is the divisibility `ord b(L) ∣ χ(L)` used by S. Lichtenbaum, *Duality theorems for curves over
p-adic fields*, Invent. Math. 7 (1969), 120–136, for the relation between period, index and genus:
`H⁰(X_{K̄}, L)` is a module of rank `h⁰(L)` twisted by the obstruction of `L`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- `σ ↦ σ x` is locally constant for `x ∈ L`. -/
theorem isLocallyConstant_extendConstants [IsAlgClosure k Kb] (x : L) :
    IsLocallyConstant fun σ : Gal(Kb/k) ↦ extendConstants (E := F) (L := L) σ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero]
    exact IsLocallyConstant.const _
  · exact (isLocallyConstant_funAct F (Units.mk0 x hx)).comp Units.val

namespace IsObstruction

variable {hL : TauCeti.IsFunctionField Kb L} {D : TauCeti.Divisor Kb L}
  {g : Gal(Kb/k) → Lˣ} {c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}

/-- `f ↦ g_σ · σ f` preserves the Riemann–Roch space of `D`. -/
theorem mul_extendConstants_mem (h : IsObstruction F hL D g c) (σ : Gal(Kb/k)) {f : L}
    (hf : f ∈ TauCeti.riemannRochSpace D) :
    (g σ : L) * extendConstants (E := F) (L := L) σ f ∈ TauCeti.riemannRochSpace D := by
  have h1 : extendConstants (E := F) (L := L) σ f ∈ TauCeti.riemannRochSpace (divAct F σ D) := by
    intro P
    obtain ⟨Q, rfl⟩ := (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
      (extendConstants (E := F) (L := L) σ) (extendConstants_algebraMap_const σ)).surjective P
    rw [TauCeti.Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply]
    exact (hf Q).trans_eq (congrArg _ (coeff_transport_equiv _ _ _ D Q).symm)
  have h2 := TauCeti.mul_mem_riemannRochSpace_sub_principal hL (g σ) h1
  rwa [h.principal_eq, sub_sub_cancel] at h2

/-- **The dimension of the Riemann–Roch space kills the obstruction.** -/
theorem isUnitCoboundary_pow_dim [IsAlgClosure k Kb] (h : IsObstruction F hL D g c) :
    IsUnitCoboundary (c ^ TauCeti.Divisor.dim D) := by
  classical
  have : FiniteDimensional Kb (TauCeti.riemannRochSpace D) :=
    TauCeti.finiteDimensional_riemannRochSpace hL D
  let V := TauCeti.riemannRochSpace D
  let n := TauCeti.Divisor.dim D
  let v : Module.Basis (Fin n) Kb V := Module.finBasis Kb V
  let ev (σ : Gal(Kb/k)) : L ≃+* L := extendConstants (E := F) (L := L) σ
  -- the semilinear maps on the Riemann–Roch space
  let Φ (σ : Gal(Kb/k)) (x : V) : V := ⟨(g σ : L) * ev σ x, h.mul_extendConstants_mem σ x.2⟩
  have hΦadd (σ) (x y : V) : Φ σ (x + y) = Φ σ x + Φ σ y := Subtype.ext (by
    simp only [Φ, Submodule.coe_add, map_add, mul_add])
  have hΦsmul (σ) (a : Kb) (x : V) : Φ σ (a • x) = σ a • Φ σ x := Subtype.ext (by
    simp only [Φ, Submodule.coe_smul, Algebra.smul_def, map_mul, ev,
      extendConstants_algebraMap_const]
    ring)
  have hΦsum (σ) (a : Fin n → Kb) (w : Fin n → V) :
      Φ σ (∑ i, a i • w i) = ∑ i, σ (a i) • Φ σ (w i) := by
    have h1 := map_sum (AddMonoidHom.mk' (Φ σ) (hΦadd σ)) (fun i ↦ a i • w i) Finset.univ
    simpa only [AddMonoidHom.mk'_apply, hΦsmul] using h1
  have hΦmul (σ τ) (x : V) : Φ σ (Φ τ x) = (c (σ, τ) : Kb) • Φ (σ * τ) x := Subtype.ext (by
    have h1 := congrArg Units.val (h.mul_eq σ τ)
    change (g σ : L) * ev σ (g τ) = algebraMap Kb L (c (σ, τ)) * g (σ * τ) at h1
    simp only [Φ, Submodule.coe_smul, Algebra.smul_def, map_mul]
    rw [← mul_assoc, h1, show ev (σ * τ) x = ev σ (ev τ x) from extendConstants_mul σ τ _]
    ring)
  -- their matrices
  let M (σ : Gal(Kb/k)) : Matrix (Fin n) (Fin n) Kb := Matrix.of fun i j ↦ v.repr (Φ σ (v j)) i
  have hM (σ j) : Φ σ (v j) = ∑ i, M σ i j • v i := (v.sum_repr _).symm
  have hMmul (σ τ) : M σ * (M τ).map σ = (c (σ, τ) : Kb) • M (σ * τ) := by
    ext i j
    have h1 : Φ σ (Φ τ (v j)) = ∑ l, σ (M τ l j) • Φ σ (v l) := by rw [hM τ, hΦsum]
    rw [hΦmul] at h1
    have h2 := congrArg (fun x ↦ v.repr x i) h1
    simp only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      smul_eq_mul] at h2
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    refine Eq.trans ?_ h2.symm
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hdet (σ τ) : (M σ).det * σ (M τ).det = (c (σ, τ) : Kb) ^ n * (M (σ * τ)).det := by
    have h1 := congrArg Matrix.det (hMmul σ τ)
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at h1
    rw [← h1]
    congr 1
    exact (σ.toRingEquiv : Kb →+* Kb).map_det (M τ)
  have hg1 : g 1 = constL (c (1, 1)) := by
    have h1 := h.mul_eq 1 1
    have h2 : funAct F (1 : Gal(Kb/k)) (g 1) = g 1 := by
      have h3 := funAct_mul F (1 : Gal(Kb/k)) 1 (g 1)
      rw [mul_one] at h3
      exact ((Units.map_injective (extendConstants (E := F) (L := L) (1 : Gal(Kb/k))).injective)
        h3).symm
    rw [mul_one, h2] at h1
    exact mul_right_cancel h1
  have hM1 : (M 1).det ≠ 0 := by
    have h1 : M 1 = (c (1, 1) : Kb) • (1 : Matrix (Fin n) (Fin n) Kb) := by
      ext i j
      have h2 : Φ 1 (v j) = (c (1, 1) : Kb) • v j := Subtype.ext (by
        have h3 (x : L) : ev 1 x = x := (ev 1).injective (by
          rw [show ev 1 (ev 1 x) = ev (1 * 1) x from (extendConstants_mul 1 1 x).symm, mul_one])
        simp only [Φ, h3, hg1, Submodule.coe_smul, Algebra.smul_def]
        rfl)
      change v.repr (Φ 1 (v j)) i = _
      rw [h2, map_smul, Finsupp.smul_apply, v.repr_self, Matrix.smul_apply, Matrix.one_apply,
        Finsupp.single_apply]
      congr 1
      simp only [eq_comm]
    rw [h1, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (c (1, 1)).ne_zero
  have hMσ (σ) : (M σ).det ≠ 0 := by
    have h1 := hdet σ σ⁻¹
    rw [mul_inv_cancel] at h1
    exact left_ne_zero_of_mul (h1.trans_ne (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hM1))
  have hloc : IsLocallyConstant fun σ ↦ Units.mk0 _ (hMσ σ) := by
    have h1 : IsLocallyConstant fun σ : Gal(Kb/k) ↦ fun j ↦ Φ σ (v j) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
      have h2 (j) : IsLocallyConstant fun σ : Gal(Kb/k) ↦ ((Φ σ (v j) : V) : L) :=
        (h.isLocallyConstant.comp Units.val).mul (isLocallyConstant_extendConstants _)
      filter_upwards [Filter.eventually_all.mpr
        fun j ↦ (IsLocallyConstant.iff_eventually_eq _).mp (h2 j) τ] with σ hσ
      exact funext fun j ↦ Subtype.ext (hσ j)
    refine IsLocallyConstant.desc _ (fun u : Kbˣ ↦ (u : Kb)) ?_ Units.val_injective
    exact h1.comp fun w : Fin n → V ↦ (Matrix.of fun i j ↦ v.repr (w j) i).det
  refine ⟨_, hloc, fun σ τ ↦ Units.ext ?_⟩
  exact (hdet σ τ).symm.trans (mul_comm _ _)

end IsObstruction

end SectionConjecture.Standard
