import SectionConjecture.Standard.BrauerDecompositionField
import SectionConjecture.Standard.CyclicNorm
import TauCeti.Algebra.CentralSimple.Centralizer
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Division algebras of prime degree as cyclic algebras

Let `D` be a central division algebra of prime degree `ℓ` over a field `k` that does not stay a
domain over a cyclic extension `L/k` of degree `ℓ`. Then `L` embeds into `D`, conjugation by some
`Π ∈ D` induces a generator `σ` of `Gal(L/k)` on `L`, and `a = Π ^ ℓ` lies in `k`: `D` is the cyclic
algebra `(L/k, σ, a)` (R. S. Pierce, *Associative Algebras*, GTM 88, §15.1). For a field `E ⊇ k`,
`D ⊗_k E` is not a domain exactly when `a` is a norm from `L ⊗_k E` (Wedderburn; loc. cit.).

Here this is stated for the fixed fields `E` of subgroups `H` of a Galois group, with `L = k(ω)`:
see `isDomain_tensor_fixedField_iff`.
-/

namespace SectionConjecture.Standard.CyclicPresentation

open scoped TensorProduct
open TauCeti

section Presentation

variable {k D L : Type*} [Field k] [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
  [FiniteDimensional k D] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- If `D ⊗_k L` is not a domain and `[L : k] = ℓ` is the degree of `D`, then `L` embeds into
`D`. -/
theorem exists_algHom_of_not_isDomain {ℓ : ℕ} (hℓ : ℓ.Prime) (hD : Module.finrank k D = ℓ ^ 2)
    (hL : Module.finrank k L = ℓ) (h : ¬ IsDomain (L ⊗[k] D)) : Nonempty (L →ₐ[k] D) := by
  obtain ⟨n, ⟨e⟩⟩ := BrauerDecompositionField.exists_matrix_algEquiv_of_not_isDomain (K := L)
    (L ⊗[k] D) hℓ (by rw [Module.finrank_baseChange, hD]) h
  have hn : n = ℓ := by
    have := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, hD, Module.finrank_matrix] at this
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at this
    exact (Nat.pow_left_injective two_ne_zero this).symm
  subst hn
  -- `D` acts on `V = L ^ n`
  let ρ : D →ₐ[k] Module.End L (Fin n → L) :=
    ((Matrix.toLinAlgEquiv' (R := L) (n := Fin n)).toAlgHom.restrictScalars k).comp
      ((e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight)
  have : NeZero n := ⟨hℓ.ne_zero⟩
  let v : Fin n → L := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let f : D →ₗ[k] (Fin n → L) :=
    ((LinearMap.applyₗ (R := L) v).restrictScalars k).comp ρ.toLinearMap
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    refine hv ?_
    have : ρ d⁻¹ (ρ d v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel₀ hd0, map_one, Module.End.one_apply]
    rw [← this, show ρ d v = 0 from hd, map_zero]
  have hrank : Module.finrank k D = Module.finrank k (Fin n → L) := by
    rw [hD, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hL,
      smul_eq_mul, sq]
  have hfs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hf
  choose j hj using fun x : L => hfs (x • v)
  have hj' (x : L) : ρ (j x) v = x • v := hj x
  have hinj {d d' : D} (h : ρ d v = ρ d' v) : d = d' := hf h
  have hmul (x y : L) : j (x * y) = j x * j y := by
    refine hinj ?_
    rw [map_mul, Module.End.mul_apply, hj', hj', map_smul, hj', smul_smul, mul_comm]
  exact ⟨{ toFun := j
           map_one' := hinj (by rw [hj', map_one, Module.End.one_apply, one_smul])
           map_mul' := hmul
           map_zero' := hinj (by rw [hj', map_zero, LinearMap.zero_apply, zero_smul])
           map_add' := fun x y => hinj (by
             rw [hj', map_add, LinearMap.add_apply, hj', hj', add_smul])
           commutes' := fun c => hinj (by
             rw [hj', AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul]) }⟩

/-- **Skolem–Noether** for a subfield of a central simple algebra. -/
theorem exists_mul_eq_mul (j : L →ₐ[k] D) (σ : L ≃ₐ[k] L) :
    ∃ P : D, P ≠ 0 ∧ ∀ x : L, P * j x = j (σ x) * P := by
  have : IsSimpleRing (L ⊗[k] Dᵐᵒᵖ) := inferInstance
  let g : L →ₐ[k] D := j.comp σ.toAlgHom
  have hrank : Module.finrank k (Bimodule j) = Module.finrank k (Bimodule g) :=
    ((Bimodule.of j).symm.trans (Bimodule.of g)).finrank_eq
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := L ⊗[k] Dᵐᵒᵖ) k hrank
  refine ⟨(Bimodule.of g).symm (φ.toLinearMap (Bimodule.of j 1)), ?_, fun x =>
    Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one φ.toLinearMap x⟩
  simp

/-- `D` as a cyclic algebra. -/
theorem exists_cyclic_presentation [IsGalois k L] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hD : Module.finrank k D = ℓ ^ 2) (hL : Module.finrank k L = ℓ)
    (h : ¬ IsDomain (L ⊗[k] D)) (σ : L ≃ₐ[k] L) (hσ : ∀ g : L ≃ₐ[k] L, g ∈ Subgroup.zpowers σ) :
    ∃ (j : L →ₐ[k] D) (P : D) (a : k), P ≠ 0 ∧ (∀ x : L, P * j x = j (σ x) * P) ∧
      P ^ ℓ = algebraMap k D a := by
  obtain ⟨j⟩ := exists_algHom_of_not_isDomain hℓ hD hL h
  obtain ⟨P, hP, hPj⟩ := exists_mul_eq_mul j σ
  have hpow (n : ℕ) (x : L) : P ^ n * j x = j ((σ ^ n) x) * P ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hPj, mul_assoc, ← pow_succ', pow_succ' σ]
      rfl
  have hσℓ : σ ^ ℓ = 1 := by
    rw [← hL, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hjr : Module.finrank k j.range = ℓ := by
    rw [← hL]
    exact (AlgEquiv.ofInjective j j.toRingHom.injective).toLinearEquiv.finrank_eq.symm
  have hfield : IsField j.range :=
    (AlgEquiv.ofInjective j j.toRingHom.injective).toMulEquiv.symm.isField
      (Field.toIsField L)
  have hcent := finrank_mul_finrank_centralizer_of_isField j.range hfield
  rw [hjr, hD, sq] at hcent
  have hcent' := Nat.eq_of_mul_eq_mul_left hℓ.pos hcent
  have hle : j.range ≤ Subalgebra.centralizer k (j.range : Set D) := by
    rintro _ ⟨x, rfl⟩
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩
    change j y * j x = j x * j y
    rw [← map_mul, mul_comm, map_mul]
  have heq : j.range = Subalgebra.centralizer k (j.range : Set D) :=
    Subalgebra.eq_of_le_of_finrank_eq hle (hjr.trans hcent'.symm)
  have hmem : P ^ ℓ ∈ j.range := by
    rw [heq, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩
    change j y * P ^ ℓ = P ^ ℓ * j y
    rw [hpow, hσℓ, AlgEquiv.one_apply]
  obtain ⟨c, hc⟩ := hmem
  have hc' : j c = P ^ ℓ := hc
  have hσc : σ c = c := by
    refine j.toRingHom.injective (mul_right_cancel₀ hP ?_)
    change j (σ c) * P = j c * P
    rw [← hPj, hc', ← pow_succ', pow_succ]
  have hcbot : c ∈ (⊥ : IntermediateField k L) := by
    refine (InfiniteGalois.mem_bot_iff_fixed c).mpr fun g => ?_
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[k] L) c :=
      Subgroup.zpowers_le.mpr hσc
    exact this (hσ g)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hcbot
  exact ⟨j, P, a, hP, hPj, by rw [← hc', ← ha, j.commutes]⟩

end Presentation

section Norm

variable {E A C : Type*} [Field E] [Ring A] [Algebra E A] [Field C] [Algebra E C]
  (i : C →ₐ[E] A) (τ : C ≃ₐ[E] C) {P : A} {b : E} {ℓ : ℕ}

include i in
/-- If the cyclic algebra `A` is a matrix algebra, then `b = P ^ ℓ` is a norm. -/
theorem exists_norm_of_matrix_algEquiv [FiniteDimensional E C] (hℓ : 0 < ℓ)
    (hC : Module.finrank E C = ℓ) (hP : ∀ c, P * i c = i (τ c) * P)
    (hPb : P ^ ℓ = algebraMap E A b) (e : A ≃ₐ[E] Matrix (Fin ℓ) (Fin ℓ) E) :
    ∃ z : C, ∏ j ∈ Finset.range ℓ, (τ ^ j) z = algebraMap E C b := by
  let ρ : A →ₐ[E] Module.End E (Fin ℓ → E) :=
    (Matrix.toLinAlgEquiv' (R := E) (n := Fin ℓ)).toAlgHom.comp e.toAlgHom
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  let v : Fin ℓ → E := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let f : C →ₗ[E] (Fin ℓ → E) := (LinearMap.applyₗ (R := E) v).comp (ρ.comp i).toLinearMap
  have hfv (c : C) : f c = ρ (i c) v := rfl
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    refine hv ?_
    have : ρ (i c⁻¹) (ρ (i c) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one,
        Module.End.one_apply]
    rw [← this, ← hfv, hc, map_zero]
  have hfs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hC])).mp hf
  obtain ⟨z, hz⟩ := hfs (ρ P v)
  refine ⟨z, hf ?_⟩
  have key (n : ℕ) : ρ (P ^ n) v = f (∏ j ∈ Finset.range n, (τ ^ j) z) := by
    induction n with
    | zero => simp [hfv]
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hfv, ← Module.End.mul_apply, ← map_mul,
        hP, map_mul, Module.End.mul_apply, ← hz, hfv, ← Module.End.mul_apply, ← map_mul,
        ← map_mul, hfv, Finset.prod_range_succ', map_prod]
      simp [pow_succ']
  rw [← key, hPb, hfv, i.commutes]

/-- If `A` is a domain and `τ` has order `ℓ`, then `b = P ^ ℓ` is not a norm. -/
theorem prod_ne_of_isDomain [IsDomain A] (hP : ∀ c, P * i c = i (τ c) * P)
    (hPb : P ^ ℓ = algebraMap E A b) (hb : b ≠ 0) (hℓ : 1 < ℓ) {ω : C}
    (hω : ∀ j < ℓ, 0 < j → (τ ^ j) ω ≠ ω) (z : C) :
    ∏ j ∈ Finset.range ℓ, (τ ^ j) z ≠ algebraMap E C b := by
  intro hz
  set y := i z⁻¹ * P with hy
  have hyc (c : C) : y * i c = i (τ c) * y := by
    rw [hy, mul_assoc, hP, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]
  have hyn (n : ℕ) (c : C) : y ^ n * i c = i ((τ ^ n) c) * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hyc, mul_assoc, ← pow_succ', pow_succ' τ]
      rfl
  have hyP (n : ℕ) : y ^ n = i (∏ j ∈ Finset.range n, (τ ^ j) z⁻¹) * P ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ih, hy, mul_assoc, ← mul_assoc P, hP, mul_assoc, ← mul_assoc, ← map_mul,
        ← pow_succ', Finset.prod_range_succ', map_prod, mul_comm z⁻¹]
      simp [pow_succ']
  have hyℓ : y ^ ℓ = 1 := by
    rw [hyP, hPb, ← i.commutes, ← map_mul, ← hz, ← Finset.prod_mul_distrib]
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < ℓ)) (by simp)] at hz
      exact hb ((algebraMap E C).injective (by rw [← hz, map_zero]))
    rw [Finset.prod_congr rfl fun j _ => by
      rw [← map_mul, inv_mul_cancel₀ hz0, map_one], Finset.prod_const_one, map_one]
  have hy1 : y ≠ 1 := by
    intro h
    have := hyc ω
    rw [h, one_mul, mul_one] at this
    have h1 := i.toRingHom.injective this
    exact hω 1 hℓ one_pos (by rw [pow_one]; exact h1.symm)
  have hsum : ∑ m ∈ Finset.range ℓ, y ^ m = 0 := by
    have := mul_geom_sum y ℓ
    rw [hyℓ, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hy1)
  -- a polynomial that vanishes at the conjugates of `ω` other than `ω`
  let g : Polynomial C :=
    ∏ m ∈ (Finset.range ℓ).erase 0, (Polynomial.X - Polynomial.C ((τ ^ m) ω))
  have hg (m : ℕ) (hm : m ∈ Finset.range ℓ) (hm0 : m ≠ 0) : g.eval ((τ ^ m) ω) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm0, hm⟩) (by simp)
  have hg0 : g.eval ω ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro m hm
    rw [Finset.mem_erase, Finset.mem_range] at hm
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (hω m hm.2 (Nat.pos_of_ne_zero hm.1)).symm
  have h1 : ∑ n ∈ g.support, i (g.coeff n) * ((∑ m ∈ Finset.range ℓ, y ^ m) * i (ω ^ n)) =
      ∑ m ∈ Finset.range ℓ, i (g.eval ((τ ^ m) ω)) * y ^ m := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, hyn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_assoc, ← map_mul, map_pow]
  rw [hsum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
    fun m hm hm0 => by rw [hg m hm hm0, map_zero, zero_mul]] at h1
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, pow_zero, AlgEquiv.one_apply,
    mul_one] at h1
  exact hg0 (i.toRingHom.injective (h1.symm.trans (map_zero i).symm))

end Norm

open IntermediateField in
theorem algHom_ext_gen {k Ω R : Type*} [Field k] [Field Ω] [Algebra k Ω] [Ring R] [Algebra k R]
    {ω : Ω} (hω : IsIntegral k ω) {φ ψ : k⟮ω⟯ →ₐ[k] R}
    (h : φ (AdjoinSimple.gen k ω) = ψ (AdjoinSimple.gen k ω)) : φ = ψ :=
  (adjoin.powerBasis hω).algHom_ext h

set_option maxHeartbeats 400000 in
open IntermediateField in
/-- **Wedderburn's norm criterion.** Let `D` be a central division `k`-algebra of prime degree `ℓ`
that `k(ω)` splits, where `k(ω)/k` is cyclic of degree `ℓ`. There is `a ∈ kˣ` such that, for every
closed subgroup `H` of `Gal(Ω/F)` with fixed field `E`, the algebra `D ⊗_k E` is a domain exactly
when `ω ∉ E` and `a` is not a norm from `E(ω)`. -/
theorem exists_isDomain_tensor_fixedField_iff {k F Ω D : Type*} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [IsGalois F Ω]
    [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D] [FiniteDimensional k D] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hD : Module.finrank k D = ℓ ^ 2) (ω : Ω) [FiniteDimensional k k⟮ω⟯]
    [IsGalois k k⟮ω⟯] (hω : Module.finrank k k⟮ω⟯ = ℓ) (h : ¬ IsDomain (k⟮ω⟯ ⊗[k] D)) :
    ∃ a : k, a ≠ 0 ∧ ∀ H : Subgroup Gal(Ω/F), IsClosed (H : Set Gal(Ω/F)) →
      (IsDomain (D ⊗[k] fixedField H) ↔ ¬ CyclicNorm.IsNormAt H ω ℓ (algebraMap k Ω a)) := by
  classical
  have hℓ' : Fact ℓ.Prime := ⟨hℓ⟩
  have hcard : Nat.card (k⟮ω⟯ ≃ₐ[k] k⟮ω⟯) = ℓ := by rw [IsGalois.card_aut_eq_finrank, hω]
  have : IsCyclic (k⟮ω⟯ ≃ₐ[k] k⟮ω⟯) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := k⟮ω⟯ ≃ₐ[k] k⟮ω⟯)
  obtain ⟨j, P, a, hP, hPj, hPa⟩ := exists_cyclic_presentation hℓ hD hω h σ hσ
  have ha : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero ℓ hP (by rw [hPa, map_zero])
  have hPi (n : ℕ) (x : k⟮ω⟯) : P ^ n * j x = j ((σ ^ n) x) * P ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hPj, mul_assoc, ← pow_succ', pow_succ' σ]
      rfl
  refine ⟨a, ha, fun H hH => ?_⟩
  set E := fixedField H with hE
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k F Ω, IsScalarTower.algebraMap_apply k F E]
    rfl
  have hEfix (τ : H) (x : E) : τ • (x : Ω) = x := x.2 τ
  let gen : k⟮ω⟯ := AdjoinSimple.gen k ω
  have hint : IsIntegral k ω := (Algebra.IsIntegral.isIntegral (R := k) gen).map
    (IsScalarTower.toAlgHom k k⟮ω⟯ Ω)
  -- the restriction of `Gal(Ω/F)` to `k(ω)`
  let r (τ : H) : k⟮ω⟯ ≃ₐ[k] k⟮ω⟯ :=
    AlgEquiv.restrictNormal ((τ : Gal(Ω/F)).restrictScalars k) k⟮ω⟯
  have hr (τ : H) (x : k⟮ω⟯) : ((r τ x : k⟮ω⟯) : Ω) = τ • (x : Ω) :=
    AlgEquiv.restrictNormal_commutes ((τ : Gal(Ω/F)).restrictScalars k) k⟮ω⟯ x
  have hrpow (τ : H) (m : ℕ) (x : k⟮ω⟯) : (((r τ ^ m) x : k⟮ω⟯) : Ω) = τ ^ m • (x : Ω) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, hr, ih, pow_succ', mul_smul]
  have hr1 {g : k⟮ω⟯ ≃ₐ[k] k⟮ω⟯} (hg : ((g gen : k⟮ω⟯) : Ω) = ω) : g = 1 :=
    AlgEquiv.coe_toAlgHom_injective (algHom_ext_gen hint (Subtype.ext hg))
  by_cases hfix : ∀ τ : H, τ • ω = ω
  · refine iff_of_false (fun hdom => h ?_) (not_not.mpr fun τ hτ => absurd (hfix τ) hτ)
    have hmem (x : k⟮ω⟯) : (x : Ω) ∈ E := fun τ => by
      have := hr τ x
      rw [hr1 ((hr τ gen).trans (hfix τ))] at this
      exact this.symm
    let φ : k⟮ω⟯ →ₐ[k] E := (IsScalarTower.toAlgHom k k⟮ω⟯ Ω).codRestrict
      (E.toSubalgebra.restrictScalars k) hmem
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k D) φ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := D) φ.toLinearMap φ.injective
    have : IsDomain (D ⊗[k] k⟮ω⟯) :=
      hinj.isDomain (Algebra.TensorProduct.map (AlgHom.id k D) φ).toRingHom
    exact (Algebra.TensorProduct.comm k k⟮ω⟯ D).toMulEquiv.isDomain
  push Not at hfix
  obtain ⟨τ₀, hτ₀⟩ := hfix
  have hord {τ : H} (hτ : τ • ω ≠ ω) : orderOf (r τ) = ℓ := by
    refine orderOf_eq_prime ?_ fun h => hτ ?_
    · rw [← hcard]
      exact pow_card_eq_one'
    · have := hr τ gen
      rw [h] at this
      exact this.symm
  have hmove {τ : H} (hτ : τ • ω ≠ ω) (m : ℕ) (hm : m < ℓ) (hm0 : 0 < m) : τ ^ m • ω ≠ ω := by
    intro h
    have h1 := hr1 ((hrpow τ m gen).trans h)
    rw [← hord hτ] at hm
    exact pow_ne_one_of_lt_orderOf hm0.ne' hm h1
  have hintE : IsIntegral E ω := hint.tower_top
  have hdeg : (minpoly k ω).natDegree = ℓ := by rw [← hω, adjoin.finrank hint]
  have hmin : minpoly E ω = (minpoly k ω).map (algebraMap k E) := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintE)
      ((minpoly.monic hint).map _) (minpoly.dvd_map_of_isScalarTower k E ω) ?_).symm
    rw [Polynomial.natDegree_map, hdeg]
    have hsub : (Finset.range ℓ).image (fun m => τ₀ ^ m • ω) ⊆
        ((minpoly E ω).map (algebraMap E Ω)).roots.toFinset := by
      intro x hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.map_ne_zero (minpoly.ne_zero hintE)), Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap]
      let g : Ω →ₐ[E] Ω := { MulSemiringAction.toRingHom H Ω (τ₀ ^ m) with
        commutes' := fun x => hEfix (τ₀ ^ m) x }
      change Polynomial.aeval (g ω) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hinj : Set.InjOn (fun m => τ₀ ^ m • ω) (Finset.range ℓ : Set ℕ) := by
      intro m hm m' hm' hmm
      wlog hlt : m ≤ m' generalizing m m'
      · exact (this hm' hm hmm.symm (le_of_not_ge hlt)).symm
      by_contra hne
      simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
      refine hmove hτ₀ (m' - m) (by omega) (by omega) ?_
      have : τ₀ ^ m • τ₀ ^ (m' - m) • ω = τ₀ ^ m • ω := by
        rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hlt]
        exact hmm.symm
      exact smul_left_cancel _ this
    calc ℓ = ((Finset.range ℓ).image (fun m => τ₀ ^ m • ω)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = _ := Polynomial.natDegree_map _
  have hC : Module.finrank E E⟮ω⟯ = ℓ := by
    rw [adjoin.finrank hintE, hmin, Polynomial.natDegree_map, hdeg]
  have : FiniteDimensional E E⟮ω⟯ := adjoin.finiteDimensional hintE
  let pb := adjoin.powerBasis hintE
  have hpb : (pb.gen : Ω) = ω := by simp [pb]
  let incl : D →ₐ[k] E ⊗[k] D := Algebra.TensorProduct.includeRight
  have hroot : Polynomial.aeval (incl (j gen)) (minpoly E pb.gen) = 0 := by
    have : minpoly E pb.gen = (minpoly k ω).map (algebraMap k E) := by
      rw [← hmin]
      exact minpoly_gen E ω
    rw [this, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_algHom_apply]
    have : Polynomial.aeval gen (minpoly k ω) = 0 := by
      rw [← minpoly_gen k ω]
      exact minpoly.aeval k gen
    rw [this, map_zero, map_zero]
  let i : E⟮ω⟯ →ₐ[E] E ⊗[k] D := pb.lift (incl (j gen)) hroot
  have hle : k⟮ω⟯ ≤ E⟮ω⟯.restrictScalars k :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self E ω))
  let κ : k⟮ω⟯ →ₐ[k] E⟮ω⟯ := IntermediateField.inclusion hle
  have hκ (x : k⟮ω⟯) : ((κ x : E⟮ω⟯) : Ω) = x := rfl
  have hiκ (x : k⟮ω⟯) : i (κ x) = incl (j x) := by
    have : (i.restrictScalars k).comp κ = incl.comp j :=
      algHom_ext_gen hint (pb.lift_gen _ hroot)
    exact DFunLike.congr_fun this x
  -- the restriction of `H` to `E(ω)`
  let g (τ : H) : Ω →ₐ[E] Ω := { MulSemiringAction.toRingHom H Ω τ with
    commutes' := fun x => hEfix τ x }
  have hgC (τ : H) (x : E⟮ω⟯) : g τ x ∈ E⟮ω⟯ := by
    have : E⟮ω⟯ ≤ E⟮ω⟯.comap (g τ) := by
      refine adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      change τ • ω ∈ E⟮ω⟯
      rw [show τ • ω = (r τ gen : k⟮ω⟯) from (hr τ gen).symm]
      exact hle (r τ gen).2
    exact this x.2
  let t₀ (τ : H) : E⟮ω⟯ →ₐ[E] E⟮ω⟯ := ((g τ).comp E⟮ω⟯.val).codRestrict E⟮ω⟯.toSubalgebra (hgC τ)
  let t (τ : H) : E⟮ω⟯ ≃ₐ[E] E⟮ω⟯ := AlgEquiv.ofBijective (t₀ τ)
    ⟨(t₀ τ).toRingHom.injective, (LinearMap.injective_iff_surjective
      (f := (t₀ τ).toLinearMap)).mp (t₀ τ).toRingHom.injective⟩
  have ht (τ : H) (m : ℕ) (x : E⟮ω⟯) : (((t τ ^ m) x : E⟮ω⟯) : Ω) = τ ^ m • (x : Ω) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  have hprod (τ : H) (z : E⟮ω⟯) : ((∏ m ∈ Finset.range ℓ, (t τ ^ m) z : E⟮ω⟯) : Ω) =
      ∏ m ∈ Finset.range ℓ, τ ^ m • (z : Ω) := by
    rw [← Finset.prod_congr rfl fun m _ => ht τ m z]
    exact map_prod E⟮ω⟯.val _ _
  have hdata {τ : H} (hτ : τ • ω ≠ ω) : ∃ n : ℕ, n.Coprime ℓ ∧
      (∀ c, incl (P ^ n) * i c = i (t τ c) * incl (P ^ n)) ∧
      incl (P ^ n) ^ ℓ = algebraMap E (E ⊗[k] D) (algebraMap k E (a ^ n)) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, σ ^ n = r τ := by
      have := mem_zpowers_iff_mem_range_orderOf.mp (hσ (r τ))
      obtain ⟨n, -, hn⟩ := Finset.mem_image.mp this
      exact ⟨n, hn⟩
    refine ⟨n, ?_, fun c => ?_, ?_⟩
    · refine (hℓ.coprime_iff_not_dvd.mpr fun ⟨m, hm⟩ => hτ ?_).symm
      have h1 : r τ = 1 := by
        rw [← hn, hm, pow_mul, ← hcard, pow_card_eq_one', one_pow]
      have := hr τ gen
      rw [h1] at this
      exact this.symm
    · have hbase : incl (P ^ n) * i pb.gen = i (t τ pb.gen) * incl (P ^ n) := by
        have h1 : pb.gen = κ gen := rfl
        have h2 : t τ (κ gen) = κ (r τ gen) := Subtype.ext (hr τ gen).symm
        rw [h1, h2, hiκ, hiκ, ← map_mul, ← map_mul, hPi, hn]
      obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' c
      induction f using Polynomial.induction_on' with
      | add f f' hf hf' => simp only [map_add, mul_add, add_mul, hf, hf']
      | monomial m e =>
        have hpow : incl (P ^ n) * i pb.gen ^ m = i (t τ pb.gen) ^ m * incl (P ^ n) :=
          SemiconjBy.pow_right (show SemiconjBy _ _ _ from hbase) m
        rw [map_pow] at hpow
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
          AlgEquiv.commutes]
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hpow, mul_assoc]
    · rw [← map_pow, ← pow_mul, mul_comm n, pow_mul, hPa, ← map_pow, AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply k E (E ⊗[k] D) _
  have hcomm : IsDomain (D ⊗[k] E) ↔ IsDomain (E ⊗[k] D) :=
    ⟨fun _ => (Algebra.TensorProduct.comm k E D).toMulEquiv.isDomain,
      fun _ => (Algebra.TensorProduct.comm k D E).toMulEquiv.isDomain⟩
  have hkΩ (x : k) : algebraMap E Ω (algebraMap k E x) = algebraMap k Ω x :=
    (IsScalarTower.algebraMap_apply k E Ω x).symm
  rw [hcomm, iff_not_comm]
  constructor
  · intro hN hdom
    obtain ⟨z, hz, hza⟩ := hN τ₀ hτ₀
    have hzC : z ∈ E⟮ω⟯ := by
      change z ∈ E⟮ω⟯.restrictScalars F
      rw [← InfiniteGalois.fixedField_fixingSubgroup (E⟮ω⟯.restrictScalars F)]
      rintro ⟨ρ, hρ⟩
      rw [IntermediateField.mem_fixingSubgroup_iff] at hρ
      have hρH : ρ ∈ H := by
        have h1 : E.fixingSubgroup = H :=
          InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup Gal(Ω/F))
        rw [← h1]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
          hρ x (E⟮ω⟯.algebraMap_mem ⟨x, hx⟩)
      exact hz ⟨ρ, hρH⟩ (hρ ω (mem_adjoin_simple_self E ω))
    obtain ⟨n, -, hP1, hP2⟩ := hdata hτ₀
    refine prod_ne_of_isDomain i (t τ₀) hP1 hP2 ((map_ne_zero _).mpr (pow_ne_zero n ha))
      hℓ.one_lt (ω := pb.gen) (fun m hm hm0 h => hmove hτ₀ m hm hm0 ?_) (⟨z, hzC⟩ ^ n) ?_
    · have := congrArg Subtype.val h
      rwa [ht, hpb] at this
    · refine Subtype.ext ?_
      rw [hprod]
      simp only [SubmonoidClass.mk_pow, smul_pow', Finset.prod_pow, hza]
      rw [← map_pow]
      exact (hkΩ _).symm
  · intro hdom τ hτ
    obtain ⟨n, hn, hP1, hP2⟩ := hdata hτ
    obtain ⟨m, ⟨e⟩⟩ := BrauerDecompositionField.exists_matrix_algEquiv_of_not_isDomain (K := E)
      (E ⊗[k] D) hℓ (by rw [Module.finrank_baseChange, hD]) hdom
    have hm : m = ℓ := by
      have := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_baseChange, hD, Module.finrank_matrix] at this
      simp only [Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at this
      exact (Nat.pow_left_injective two_ne_zero this).symm
    rw [hm] at e
    obtain ⟨z, hz⟩ := exists_norm_of_matrix_algEquiv i (t τ) hℓ.pos hC hP1 hP2 e
    refine CyclicNorm.exists_norm_of_pow (fun ρ => ?_) ((map_ne_zero _).mpr ha) hn (z := z)
      (fun ρ hρ => ?_) ?_
    · rw [← hkΩ]
      exact hEfix ρ _
    · have : E⟮ω⟯ ≤ (AlgHom.equalizer (g ρ) (AlgHom.id E Ω)).toIntermediateField
          (fun x hx => by
            change g ρ x⁻¹ = x⁻¹
            rw [map_inv₀]
            exact congrArg _ hx) :=
        adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hρ)
      exact this z.2
    · rw [← hprod, hz, ← map_pow]
      exact hkΩ _

end SectionConjecture.Standard.CyclicPresentation
