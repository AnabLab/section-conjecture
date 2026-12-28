import SectionConjecture.Phase2.MinimalProducts.Equations

/-!
# Descent of a cut by the product of its conjugates

A violated cut exclusion in §5 of *The Abelian Zilber–Pink Conjecture* gives a form
over a finite extension. Multiplying all of its conjugates gives a form over the
definition field without losing nonvanishing on the irreducible factor.
-/

namespace SectionConjecture.Phase2.MinimalProducts

open MvPolynomial

variable {k σ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- The product of the coefficient conjugates is a cut over the definition field.
It retains the original hypersurface and stays outside the stable prime ideal
(§5, `prop:minimal-products` (1), and §8, lines 30–42 of *The Abelian Zilber–Pink
Conjecture*). -/
theorem exists_norm_cut {K : IntermediateField ℚ k} {p : Ideal (MvPolynomial σ k)}
    (hp : p.IsPrime) (hst : IsStable K p) {L : IntermediateField K k} [FiniteDimensional K L]
    {e : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous e)
    (hdef : ∃ F : MvPolynomial σ L, MvPolynomial.map L.val.toRingHom F = P) (hne : P ∉ p) :
    ∃ T : MvPolynomial σ K,
      (MvPolynomial.map K.val.toRingHom T).IsHomogeneous (Module.finrank K L * e) ∧
      (P ∣ MvPolynomial.map K.val.toRingHom T) ∧ MvPolynomial.map K.val.toRingHom T ∉ p := by
  classical
  let := hp
  let : CharZero K := (algebraMap K k).charZero
  let : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  let : IsGalois K k := {}
  obtain ⟨F, rfl⟩ := hdef
  let g (ι : L →ₐ[K] k) : MvPolynomial σ k := map ι.toRingHom F
  let N := ∏ ι, g ι
  have hFactors (ι : L →ₐ[K] k) : (g ι).IsHomogeneous e ∧ g ι ∉ p := by
    let τ : k ≃ₐ[K] k := AlgEquiv.ofBijective (ι.liftNormal k) (AlgHom.normal_bijective K k k _)
    have he : ι.toRingHom = (τ : k →+* k).comp L.val.toRingHom := by
      ext x
      change ι x = ι.liftNormal k (algebraMap L k x)
      simpa using (ι.liftNormal_commutes k x).symm
    change (map ι.toRingHom F).IsHomogeneous e ∧ map ι.toRingHom F ∉ p
    rw [he, ← map_map]
    refine ⟨hP.map _, fun h => hne ?_⟩
    have hinv := hst τ.symm _ h
    convert hinv using 1
    ext m
    simp only [coeff_map]
    exact (τ.symm_apply_apply _).symm
  have hInvariant (τ : k ≃ₐ[K] k) : map (τ : k →+* k) N = N := by
    let perm : (L →ₐ[K] k) ≃ (L →ₐ[K] k) :=
      { toFun := fun ι => τ.toAlgHom.comp ι
        invFun := fun ι => τ.symm.toAlgHom.comp ι
        left_inv := fun ι => AlgHom.ext fun x => τ.symm_apply_apply (ι x)
        right_inv := fun ι => AlgHom.ext fun x => τ.apply_symm_apply (ι x) }
    change map (τ : k →+* k) (∏ ι, g ι) = ∏ ι, g ι
    rw [map_prod]
    exact Fintype.prod_equiv perm _ _ fun ι => by rw [map_map]; rfl
  have hmem : N ∈ Set.range (map K.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨a, _, rfl⟩ := mem_coeffs_iff.mp hc
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    change (τ : k →+* k) (N.coeff a) = N.coeff a
    simpa only [coeff_map] using congrArg (coeff a) (hInvariant τ)
  obtain ⟨T, hT⟩ := hmem
  refine ⟨T, ?_⟩
  rw [hT]
  refine ⟨?_, ?_, ?_⟩
  · have he : (∑ _ : L →ₐ[K] k, e) = Module.finrank K L * e := by simp
    rw [← he]
    exact IsHomogeneous.prod Finset.univ g (fun _ => e) (fun ι _ => (hFactors ι).1)
  · exact Finset.dvd_prod_of_mem g (Finset.mem_univ L.val)
  · intro hn
    obtain ⟨ι, _, hι⟩ := Ideal.IsPrime.prod_mem_iff.mp hn
    exact (hFactors ι).2 hι

end SectionConjecture.Phase2.MinimalProducts
