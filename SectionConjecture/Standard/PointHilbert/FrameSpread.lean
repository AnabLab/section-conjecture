import SectionConjecture.Standard.PointHilbert.ChartAlgebra
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Frames spread out

If finitely many elements of a finite flat `B`-algebra `C` of rank `g` give a basis over a field
`K` over `B`, then they give a basis after inverting an element of `B` that is not `0` in `K`
(`PointHilbert.exists_isFrame_away`).
-/

noncomputable section

open TensorProduct CategoryTheory

namespace SectionConjecture.PointHilbert

/-- Nakayama's lemma: a finite module that vanishes over a field `K` vanishes after inverting an
element that is not `0` in `K`. -/
lemma exists_smul_eq_zero {B K M : Type} [CommRing B] [Field K] [Algebra B K] [AddCommGroup M]
    [Module B M] [Module.Finite B M] [Subsingleton (K ⊗[B] M)] :
    ∃ s : B, algebraMap B K s ≠ 0 ∧ ∀ m : M, s • m = 0 := by
  let p : PrimeSpectrum B := ⟨RingHom.ker (algebraMap B K), RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let φ : p.asIdeal.ResidueField →+* K := Ideal.ResidueField.lift p.asIdeal (algebraMap B K)
    (fun x hx ↦ hx) (fun x hx ↦ isUnit_iff_ne_zero.mpr hx)
  let := φ.toAlgebra
  have : IsScalarTower B p.asIdeal.ResidueField K := .of_algebraMap_eq fun x ↦
    (Ideal.ResidueField.lift_algebraMap _ _ _ _ x).symm
  have h : Subsingleton (K ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[B] M)) :=
    (AlgebraTensorModule.cancelBaseChange B p.asIdeal.ResidueField K K M).subsingleton
  have h' : Subsingleton (p.asIdeal.ResidueField ⊗[B] M) :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _).mp h
  have hp : p ∉ Module.support B M := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr h'
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hp
  obtain ⟨s, hs, hsp⟩ := hp
  exact ⟨s, hsp, Module.mem_annihilator.mp hs⟩

variable {R A B C K D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Field K]
  [CommRing D] [Algebra R A] [Algebra R B] [Algebra B C] [Algebra R K] [Algebra K D] {g : ℕ}
  {b : Fin g → A} {α : A →+* C} {αK : A →+* D}

/-- **Frames spread out.** -/
theorem exists_isFrame_away [Module.Finite B C] [Module.Flat B C]
    (hr : ∀ p, Module.rankAtStalk (R := B) C p = g)
    (h : ∀ r, α (algebraMap R A r) = algebraMap B C (algebraMap R B r))
    (hK : IsFrame (R := R) (B := K) b αK) (q : B →ₐ[R] K) (θ : C →+* D)
    (hθ : ∀ a, θ (α a) = αK a)
    (hp : IsPushout (CommRingCat.ofHom (algebraMap B C)) (CommRingCat.ofHom q.toRingHom)
      (CommRingCat.ofHom θ) (CommRingCat.ofHom (algebraMap K D))) :
    ∃ s : B, q s ≠ 0 ∧ IsFrame (R := R) (B := Localization.Away s) b
      ((Algebra.TensorProduct.includeRight (R := B) (A := Localization.Away s)
        (B := C)).toRingHom.comp α) := by
  let := q.toRingHom.toAlgebra
  let := θ.toAlgebra
  let : Algebra B D := (θ.comp (algebraMap B C)).toAlgebra
  have : IsScalarTower B C D := .of_algebraMap_eq fun _ ↦ rfl
  have hw (x : B) : θ (algebraMap B C x) = algebraMap K D (q x) :=
    congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of D ↦ k.hom x) hp.w
  have : IsScalarTower B K D := .of_algebraMap_eq hw
  have : Algebra.IsPushout B C K D := (CommRingCat.isPushout_iff_isPushout).mp hp
  let φ : (Fin g → B) →ₗ[B] C := Fintype.linearCombination B fun k ↦ α (b k)
  let N := LinearMap.range φ
  have hαN (k : Fin g) : N.mkQ (α (b k)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨Pi.single k 1, by simp [φ, Fintype.linearCombination_apply_single]⟩
  have : Subsingleton (K ⊗[B] (C ⧸ N)) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective K N.mkQ_surjective y
    have hbc : IsBaseChange K (IsScalarTower.toAlgHom B C D).toLinearMap :=
      (Algebra.IsPushout.symm (R := B) (S := C) (R' := K) (S' := D) inferInstance).out
    obtain ⟨-, e, he⟩ := hK
    have hx : x = ∑ k, e.repr (hbc.equiv x) k ⊗ₜ α (b k) := by
      apply hbc.equiv.injective
      rw [map_sum]
      refine (e.sum_repr (hbc.equiv x)).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [hbc.equiv_tmul, he, ← hθ]
      rfl
    rw [hx, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [LinearMap.lTensor_tmul, hαN, tmul_zero]
  obtain ⟨s, hs, hsN⟩ := exists_smul_eq_zero (B := B) (K := K) (M := C ⧸ N)
  refine ⟨s, hs, ?_⟩
  let B' := Localization.Away s
  let φ' : (Fin g → B') →ₗ[B'] B' ⊗[B] C := Fintype.linearCombination B' fun k ↦ 1 ⊗ₜ α (b k)
  have hφ'v (x : B') (v : Fin g → B) : φ' (fun k ↦ x * algebraMap B B' (v k)) = x ⊗ₜ φ v := by
    simp only [φ', φ, Fintype.linearCombination_apply, tmul_sum, smul_tmul', smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_comm]
  have hφ' : Function.Surjective φ' := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro z -
    induction z with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul x c =>
      obtain ⟨v, hv⟩ : s • c ∈ N := by
        have := hsN (N.mkQ c)
        rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      refine ⟨_, (hφ'v (x * IsLocalization.Away.invSelf s) v).trans ?_⟩
      rw [hv, tmul_smul, smul_tmul', Algebra.smul_def]
      congr 1
      rw [mul_comm, mul_assoc, mul_comm _ (algebraMap _ _ s), IsLocalization.Away.mul_invSelf,
        mul_one]
  have hb : Function.Bijective φ' := by
    refine Module.bijective_of_surjective_of_rankAtStalk_eq hφ' fun m _ ↦ ?_
    have : Nontrivial B' := ⟨0, 1, fun h ↦ Ideal.IsPrime.one_notMem (I := m) inferInstance
      (h ▸ m.zero_mem)⟩
    rw [Module.rankAtStalk_baseChange, hr, Module.rankAtStalk_eq_finrank_of_free]
    exact (Module.finrank_fin_fun B')
  refine ⟨fun r ↦ ?_, Module.Basis.ofEquivFun (LinearEquiv.ofBijective φ' hb).symm, fun k ↦ ?_⟩
  · change Algebra.TensorProduct.includeRight (α _) = _
    rw [h]
    refine (Algebra.TensorProduct.includeRight.commutes (algebraMap R B r)).trans ?_
    refine (Algebra.TensorProduct.algebraMap_apply _).trans ?_
    refine Eq.trans ?_ (Algebra.TensorProduct.algebraMap_apply _).symm
    exact congrArg (· ⊗ₜ[B] (1 : C)) (IsScalarTower.algebraMap_apply R B B' r).symm
  · rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    simp [φ']

end SectionConjecture.PointHilbert
