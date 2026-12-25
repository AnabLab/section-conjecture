import SectionConjecture.Standard.GaloisDescentHom
import OAI.LinearAlgebra.Descent.Rational

/-!
# Separation by field automorphisms

The descent in §4 (splitlocal.tex, l.72–74) uses an algebraically closed overfield that
may contain transcendental elements. We compute the common fixed field by extending
automorphisms from the relative algebraic closure and translating a transcendence
basis. Descent of coefficient-stable subspaces then proves injectivity of the Galois
tensor map.
-/

namespace SectionConjecture.Standard

open scoped TensorProduct
open Module OAI.ArthurLinearDescent

section FixedField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

private theorem exists_equiv_send_transcendental {z : L} (hz : Transcendental K z) :
    ∃ σ : L ≃ₐ[K] L, σ z = z + 1 := by
  classical
  have hsingle : AlgebraicIndepOn K id ({z} : Set L) :=
    (algebraicIndependent_singleton_iff (R := K) (x := fun i : ({z} : Set L) ↦ (i : L))
      ⟨z, rfl⟩).mpr hz
  obtain ⟨B, hB, hbas⟩ := exists_isTranscendenceBasis_superset hsingle
  let j : B := ⟨z, hB (Set.mem_singleton z)⟩
  let v : B → L := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let e : MvPolynomial B K ≃ₐ[K] A := hbas.1.aevalEquiv
  let a := translateVariables B K
  let r := e.symm.toRingEquiv.trans (a.toRingEquiv.trans e.toRingEquiv)
  let : IsAlgClosure A L := IsAlgClosed.isAlgClosure_of_transcendence_basis v hbas
  let s := IsAlgClosure.equivOfEquiv L L r
  have hr (P : MvPolynomial B K) : r (e P) = e (a P) := by simp [r]
  have hs (P : MvPolynomial B K) : s (MvPolynomial.aeval v P) =
      MvPolynomial.aeval v (a P) := by
    have he (Q : MvPolynomial B K) : algebraMap A L (e Q) = MvPolynomial.aeval v Q :=
      hbas.1.algebraMap_aevalEquiv Q
    rw [← he P, IsAlgClosure.equivOfEquiv_algebraMap L L r, hr, he]
  have hcomm (c : K) : s (algebraMap K L c) = algebraMap K L c := by
    have hC : a (MvPolynomial.C c) = MvPolynomial.C c := a.commutes c
    simpa only [hC, MvPolynomial.aeval_C] using hs (MvPolynomial.C c)
  let σ : L ≃ₐ[K] L := { s with commutes' := hcomm }
  refine ⟨σ, ?_⟩
  change s z = z + 1
  simpa only [translateVariables_X, a, MvPolynomial.aeval_X, map_add, map_one, v, j] using
    hs (MvPolynomial.X j)

private theorem exists_extension_algEquiv {A : Type} [Field A] [Algebra K A]
    [Algebra A L] [IsScalarTower K A L] (τ : A ≃ₐ[K] A) :
    ∃ σ : L ≃ₐ[K] L, ∀ a : A, σ (algebraMap A L a) = algebraMap A L (τ a) := by
  obtain ⟨s, hs⟩ := exists_extension_ringAut A L τ.toRingEquiv
  have hcomm (c : K) : s (algebraMap K L c) = algebraMap K L c := by
    calc
      s (algebraMap K L c) = s (algebraMap A L (algebraMap K A c)) :=
        congrArg s (IsScalarTower.algebraMap_apply K A L c)
      _ = algebraMap A L (τ (algebraMap K A c)) := hs _
      _ = algebraMap K L c := by rw [τ.commutes, ← IsScalarTower.algebraMap_apply]
  exact ⟨{ s with commutes' := hcomm }, hs⟩

/-- In an algebraically closed extension of a characteristic-zero field, an element fixed by
all automorphisms over the base belongs to the base field. -/
theorem mem_base_of_fixed_algEquiv [CharZero K] (z : L)
    (hz : ∀ σ : L ≃ₐ[K] L, σ z = z) : ∃ c : K, algebraMap K L c = z := by
  by_cases ha : IsAlgebraic K z
  · let A := algebraicClosure K L
    let x : A := ⟨z, mem_algebraicClosure_iff.mpr ha⟩
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsGalois K A := { to_isSeparable := inferInstance, to_normal := inferInstance }
    have hfixed (τ : A ≃ₐ[K] A) : τ x = x := by
      obtain ⟨σ, hσ⟩ := exists_extension_algEquiv (L := L) τ
      exact Subtype.ext ((hσ x).symm.trans (hz σ))
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfixed
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨σ, hσ⟩ := exists_equiv_send_transcendental ha
    rw [hz σ] at hσ
    exact (one_ne_zero (add_right_injective z (hσ.symm.trans (add_zero z).symm))).elim

/-- Any two embeddings of an algebraic extension of `K` into an algebraically closed
extension of `K` are conjugate over `K`. -/
theorem exists_algEquiv_comp_eq_of_isAlgebraic
    {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] (f g : E →ₐ[K] L) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : E, σ (f x) = g x := by
  let A := algebraicClosure K L
  let f' : E →ₐ[K] A := f.codRestrict A.toSubalgebra (fun x ↦
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff f f.injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)))
  let g' : E →ₐ[K] A := g.codRestrict A.toSubalgebra (fun x ↦
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff g g.injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)))
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let : IsTorsionFree f'.fieldRange A := DivisionSemiring.to_moduleIsTorsionFree
  let : IsTorsionFree g'.fieldRange A := DivisionSemiring.to_moduleIsTorsionFree
  let : IsAlgClosure f'.fieldRange A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  let : IsAlgClosure g'.fieldRange A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  obtain ⟨q, hq⟩ : ∃ q : A ≃+* A, ∀ x : E, q (f' x) = g' x := by
    let e := f'.equivFieldRange.symm.trans g'.equivFieldRange
    let q := IsAlgClosure.equivOfEquiv A A e.toRingEquiv
    refine ⟨q, fun x ↦ ?_⟩
    have he : e (f'.equivFieldRange x) = g'.equivFieldRange x :=
      congrArg g'.equivFieldRange (f'.equivFieldRange.symm_apply_apply x)
    have h := IsAlgClosure.equivOfEquiv_algebraMap A A e.toRingEquiv (f'.equivFieldRange x)
    change q (algebraMap f'.fieldRange A (f'.equivFieldRange x)) =
      algebraMap g'.fieldRange A (e (f'.equivFieldRange x)) at h
    rw [he] at h
    exact h
  have hqC (c : K) : q (algebraMap K A c) = algebraMap K A c := by
    calc
      q (algebraMap K A c) = q (f' (algebraMap K E c)) := congrArg q (f'.commutes c).symm
      _ = g' (algebraMap K E c) := hq _
      _ = algebraMap K A c := g'.commutes c
  let τ : A ≃ₐ[K] A := { q with commutes' := hqC }
  obtain ⟨σ, hσ⟩ := exists_extension_algEquiv (L := L) τ
  exact ⟨σ, fun x ↦ (hσ (f' x)).trans (congrArg (algebraMap A L) (hq x))⟩

end FixedField

private theorem galoisTensorHom_injective_of_fixed (K L : Type) [Field K] [Field L] [Algebra K L]
    (hfix : ∀ a : L, (∀ σ : L ≃ₐ[K] L, σ a = a) → ∃ b : K, algebraMap K L b = a) :
    Function.Injective (galoisTensorHom K L) := by
  classical
  let b := Basis.ofVectorSpace K L
  let φ := (galoisTensorHom K L).toLinearMap ∘ₗ (b.baseChange L).repr.symm.toLinearMap
  have hφ (c) (σ : L ≃ₐ[K] L) : φ c σ = c.sum fun i a ↦ a * σ (b i) := by
    change galoisTensorHom K L ((b.baseChange L).repr.symm c) σ = _
    rw [Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Pi.smul_apply, Basis.baseChange_apply, galoisTensorHom_tmul, one_mul,
        smul_eq_mul]
  have hstab : CoefficientStable (k := K) (LinearMap.ker φ) := by
    intro τ c hc
    rw [LinearMap.mem_ker] at hc ⊢
    funext σ
    have h := congrArg τ ((hφ c (σ.trans τ.symm)).symm.trans (congrFun hc _))
    rw [hφ]
    change (Finsupp.mapRange τ (map_zero τ) c).sum _ = 0
    rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_mul _)]
    simpa [Finsupp.sum, map_sum, map_mul] using h
  have hker : LinearMap.ker φ = ⊥ := by
    rw [← span_fixedVectors (LinearMap.ker φ) hstab]
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro c ⟨hc, hcfix⟩
    obtain ⟨q, rfl⟩ := exists_preimage_coefficientInclusion (k := K) (fun i ↦
      hfix (c i) fun τ ↦ congrArg (fun z ↦ z i) (hcfix τ))
    have h := (hφ _ AlgEquiv.refl).symm.trans (congrFun (LinearMap.mem_ker.mp hc) AlgEquiv.refl)
    change (Finsupp.mapRange (algebraMap K L) (map_zero _) q).sum _ = 0 at h
    rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_mul _)] at h
    have hq : q = 0 := linearIndependent_iff.mp b.linearIndependent q
      (by simpa [Finsupp.linearCombination_apply, Algebra.smul_def] using h)
    simp [hq, coefficientInclusion]
  intro x y hxy
  apply (b.baseChange L).repr.injective
  apply LinearMap.ker_eq_bot.mp hker
  simpa [φ] using hxy

/-- For an algebraically closed extension of a characteristic-zero field, the maps
`x ⊗ y ↦ x σ(y)` jointly detect all tensors. -/
theorem galoisTensorHom_injective (K L : Type) [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed L] : Function.Injective (galoisTensorHom K L) :=
  galoisTensorHom_injective_of_fixed K L mem_base_of_fixed_algEquiv

end SectionConjecture.Standard
