import SectionConjecture.Standard.HasseNormFunctionField.LocalOrder
import SectionConjecture.Standard.ValuationConjugate

/-!
# Local splittings over an algebraic closure

The decomposition group of a valuation subring `w` of an algebraic closure `Λ` of `K` maps onto
the decomposition group of the place below `w` in every finite Galois subextension. A cochain
which only depends on a finite quotient and has separable values is defined over a finite Galois
subextension. So the bound for the order of a scalar whose factor set splits at a place can be
applied to splittings on the decomposition groups of the valuation subrings of `Λ`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti ValuationSubring

open scoped Pointwise

section Valuation

/-- Every valuation subring extends to a larger field. -/
theorem exists_comap_eq {F Λ : Type} [Field F] [Field Λ] [Algebra F Λ] (A : ValuationSubring F) :
    ∃ w : ValuationSubring Λ, w.comap (algebraMap F Λ) = A := by
  obtain ⟨w, hw, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap F Λ).comp A.subtype)
  refine ⟨w, le_antisymm (fun x hx => ?_) fun x hx => hw ⟨x, hx⟩⟩
  by_contra hxA
  have hx' := (A.mem_or_inv_mem x).resolve_left hxA
  have hx0 : x ≠ 0 := fun h => hxA (h ▸ A.zero_mem)
  have hu : IsUnit (⟨x⁻¹, hx'⟩ : A) := by
    refine isUnit_of_map_unit (((algebraMap F Λ).comp A.subtype).codRestrict w.toSubring hw) _ ?_
    refine IsUnit.of_mul_eq_one ⟨algebraMap F Λ x, hx⟩ (Subtype.ext ?_)
    change algebraMap F Λ x⁻¹ * algebraMap F Λ x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hy' : x⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
  exact hxA ((inv_mul_eq_one₀ hx0).mp hy' ▸ y.2)

/-- In a purely inseparable extension a valuation subring is determined by its restriction. -/
theorem eq_of_comap_eq_of_isPurelyInseparable {F Λ : Type} [Field F] [Field Λ] [Algebra F Λ]
    [IsPurelyInseparable F Λ] {w w' : ValuationSubring Λ}
    (h : w.comap (algebraMap F Λ) = w'.comap (algebraMap F Λ)) : w = w' := by
  obtain ⟨q, hq⟩ := ExpChar.exists F
  have key : ∀ (v : ValuationSubring Λ) (x : Λ) (n : ℕ) (y : F),
      algebraMap F Λ y = x ^ q ^ n → (x ∈ v ↔ y ∈ v.comap (algebraMap F Λ)) := by
    intro v x n y hy
    rw [mem_comap, hy, ← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_pow]
    exact (pow_le_one_iff (pow_ne_zero n (expChar_pos F q).ne')).symm
  ext x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem F q x
  rw [key w x n y hy, key w' x n y hy, h]

/-- The Galois group of an algebraic closure acts transitively on the valuation subrings over a
given one. -/
theorem exists_smul_eq_of_comap_eq_of_isAlgClosure {N Λ : Type} [Field N] [Field Λ] [Algebra N Λ]
    [IsAlgClosure N Λ] {w w' : ValuationSubring Λ}
    (h : w.comap (algebraMap N Λ) = w'.comap (algebraMap N Λ)) :
    ∃ σ : Gal(Λ/N), σ • w = w' := by
  have : IsAlgClosed Λ := IsAlgClosure.isAlgClosed N
  have : Algebra.IsAlgebraic N Λ := IsAlgClosure.isAlgebraic
  have : Normal N Λ := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let E := separableClosure N Λ
  have hE : ∀ v : ValuationSubring Λ, (v.comap (algebraMap E Λ)).comap (algebraMap N E) =
      v.comap (algebraMap N Λ) := fun v => rfl
  obtain ⟨σ₀, hσ₀⟩ := Standard.exists_smul_eq_of_comap_eq (K := N) (L := E)
    (W₁ := w.comap (algebraMap E Λ)) (W₂ := w'.comap (algebraMap E Λ)) (by rw [hE, hE, h])
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := N) (K₁ := E) Λ σ₀
  refine ⟨σ, eq_of_comap_eq_of_isPurelyInseparable (F := E) ?_⟩
  rw [← hσ₀]
  ext x
  rw [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem,
    mem_comap, ← map_inv]
  exact iff_of_eq (congrArg (· ∈ w) (AlgEquiv.restrictNormal_commutes σ⁻¹ E x).symm)

/-- An automorphism of a normal subextension that fixes the valuation subring below `w` lifts to
an automorphism fixing `w`. -/
theorem exists_mem_decompositionSubgroup {K N Λ : Type} [Field K] [Field N] [Field Λ]
    [Algebra K N] [Algebra K Λ] [Algebra N Λ] [IsScalarTower K N Λ] [Normal K N]
    [IsAlgClosure K Λ] (w : ValuationSubring Λ) (g : Gal(N/K))
    (hg : ∀ x : N, algebraMap N Λ (g x) ∈ w ↔ algebraMap N Λ x ∈ w) :
    ∃ G ∈ w.decompositionSubgroup K, G.restrictNormal N = g := by
  have : IsAlgClosed Λ := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Λ := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic N Λ := Algebra.IsAlgebraic.tower_top (K := K) N
  have : IsAlgClosure N Λ := ⟨inferInstance, inferInstance⟩
  have : Normal K Λ := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  obtain ⟨G₀, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := N) Λ g
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_comap_eq_of_isAlgClosure (N := N) (w := G₀ • w) (w' := w) (by
    ext x
    rw [mem_comap, mem_comap, mem_pointwise_smul_iff_inv_smul_mem]
    have h1 := hg (AlgEquiv.restrictNormalHom N G₀⁻¹ x)
    have h2 : algebraMap N Λ (AlgEquiv.restrictNormalHom N G₀⁻¹ x) = G₀⁻¹ (algebraMap N Λ x) :=
      AlgEquiv.restrictNormal_commutes G₀⁻¹ N x
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply, h2] at h1
    exact h1.symm)
  refine ⟨τ.restrictScalars K * G₀, (mul_smul _ _ _).trans hτ, ?_⟩
  ext x
  apply (algebraMap N Λ).injective
  refine (AlgEquiv.restrictNormal_commutes _ N x).trans ?_
  change τ (G₀ (algebraMap N Λ x)) = algebraMap N Λ (G₀.restrictNormal N x)
  rw [← AlgEquiv.restrictNormal_commutes G₀ N x, AlgEquiv.commutes]

end Valuation

section Local

variable {k K Λ k' : Type} [Field k] [Field K] [Field Λ] [Field k'] [Algebra k K] [Algebra k Λ]
  [Algebra K Λ] [IsScalarTower k K Λ] [IsAlgClosure K Λ] [Algebra k k'] [FiniteDimensional k k']
  [Algebra.IsSeparable k k']

/-- Let `F/K` be a cyclic constant extension inside `Λ` and `β` a cochain of `Gal(Λ/K)` with
separable values that only depends on the restriction to a finite Galois subextension `M`. If the
factor set of `a` for `F/K` is the coboundary of `β` on the decomposition group of a valuation
subring `w` over the place `P` of `F`, then the residue degree of `P` over `K` divides the order
of `a`. -/
theorem relativeDegree_dvd_ord_of_decompositionSubgroup (hK : IsFunctionField k K)
    (F M : IntermediateField K Λ) [FiniteDimensional K F] [IsGalois K F] [FiniteDimensional K M]
    [IsGalois K M] [Algebra k' F] [IsScalarTower k k' F] (hcomp : constantCompositum K k' F = ⊤)
    (u : Numbering Gal(F/K)) (a : Kˣ) (P : TauCeti.Place k F) (w : ValuationSubring Λ)
    (hw : w.comap (algebraMap F Λ) = P.integers) (β : Gal(Λ/K) → Λ) (hβ : ∀ G, β G ≠ 0)
    (hβs : ∀ G, IsSeparable K (β G))
    (hβM : ∀ G H : Gal(Λ/K), G.restrictNormal M = H.restrictNormal M → β G = β H)
    (h : ∀ G ∈ w.decompositionSubgroup K, ∀ H ∈ w.decompositionSubgroup K, β G * G (β H) =
      algebraMap K Λ a ^ u.carry (G.restrictNormal F) (H.restrictNormal F) * β (G * H)) :
    (P.relativeDegree k K : ℤ) ∣ (P.restrict k K).ord (a : K) := by
  classical
  have : IsAlgClosed Λ := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Λ := IsAlgClosure.isAlgebraic
  have : Normal K Λ := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  -- a finite Galois subextension that contains everything
  have hfin : (Set.range β).Finite := by
    choose l hl using AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) Λ
    refine (Set.finite_range fun g : Gal(M/K) => β (l g)).subset ?_
    rintro _ ⟨G, rfl⟩
    exact ⟨G.restrictNormal M, hβM _ _ (hl _)⟩
  let A := IntermediateField.adjoin K (Set.range β)
  have := hfin.to_subtype
  have : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have : Algebra.IsSeparable K A := by
    refine (IntermediateField.isSeparable_adjoin_iff_isSeparable K Λ).mpr ?_
    rintro _ ⟨G, rfl⟩
    exact hβs G
  let N₀ := F ⊔ M ⊔ A
  let N := IntermediateField.normalClosure K N₀ Λ
  have hN₀ : N₀ ≤ N := IntermediateField.le_normalClosure N₀
  have hFN : F ≤ N := (le_sup_left.trans le_sup_left).trans hN₀
  have hMN : M ≤ N := (le_sup_right.trans le_sup_left).trans hN₀
  have hAN : A ≤ N := le_sup_right.trans hN₀
  have : Algebra.IsSeparable K N := by
    rw [← le_separableClosure_iff]
    refine IntermediateField.normalClosure_le_iff_of_normal.mpr ?_
    exact sup_le (sup_le (le_separableClosure K Λ F) (le_separableClosure K Λ M))
      (le_separableClosure K Λ A)
  have : IsGalois K N := ⟨⟩
  have : FiniteDimensional K N := inferInstance
  let : Algebra F N := (IntermediateField.inclusion hFN).toRingHom.toAlgebra
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower F N Λ := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower k F N := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional F N := FiniteDimensional.right K F N
  have hrF : ∀ G : Gal(Λ/K), (G.restrictNormal N).restrictNormal F = G.restrictNormal F := by
    intro G
    ext x
    have h1 := congrArg (algebraMap N Λ) (AlgEquiv.restrictNormal_commutes (G.restrictNormal N) F x)
    exact h1.trans ((AlgEquiv.restrictNormal_commutes G N _).trans
      (AlgEquiv.restrictNormal_commutes G F x).symm)
  -- the place below `w`
  have hNf : IsFunctionField k N := hK.finite_extension
  have hc : ∀ c : k, algebraMap k N c ∈ w.comap (algebraMap N Λ) := fun c => by
    have h1 := P.algebraMap_mem_integers c
    rw [← hw] at h1
    exact h1
  have htop : w.comap (algebraMap N Λ) ≠ ⊤ := fun ht => P.integers_ne_top (by
    rw [← hw]
    ext x
    refine iff_of_true ?_ trivial
    have h1 : algebraMap F N x ∈ w.comap (algebraMap N Λ) := ht ▸ trivial
    exact h1)
  let Q : TauCeti.Place k N := TauCeti.Place.ofValuationSubring hNf hc htop
  have hQ : Q.integers = w.comap (algebraMap N Λ) :=
    TauCeti.Place.integers_ofValuationSubring hNf hc htop
  have hQP : Q.restrict k F = P := by
    refine (TauCeti.Place.restrict_eq_iff_integers_le k F Q P).mpr fun x hx => ?_
    rw [hQ]
    rw [← hw] at hx
    exact hx
  -- lift automorphisms fixing `Q` to the decomposition group of `w`
  have hlift : ∀ g : Gal(N/K), ∃ G : Gal(Λ/K), G.restrictNormal N = g ∧
      (g • Q = Q → G ∈ w.decompositionSubgroup K) := fun g => by
    by_cases hg : g • Q = Q
    · obtain ⟨G, hG, hGg⟩ := exists_mem_decompositionSubgroup (N := N) w g fun x => by
        have h1 := TauCeti.Place.mem_integers_smul_iff g Q (x := g x)
        rw [hg, AlgEquiv.symm_apply_apply, hQ] at h1
        exact h1
      exact ⟨G, hGg, fun _ => hG⟩
    · obtain ⟨G, hG⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := N) Λ g
      exact ⟨G, hG, fun h => absurd h hg⟩
  choose l hl hlD using hlift
  have hβN : ∀ G H : Gal(Λ/K), G.restrictNormal N = H.restrictNormal N → β G = β H := by
    intro G H hGH
    refine hβM G H ?_
    ext x
    have h1 := congrArg (fun g : Gal(N/K) => algebraMap N Λ (g ⟨x, hMN x.2⟩)) hGH
    simp only [AlgEquiv.restrictNormal_commutes] at h1
    exact (AlgEquiv.restrictNormal_commutes G M x).trans
      (h1.trans (AlgEquiv.restrictNormal_commutes H M x).symm)
  have hmem : ∀ G, β G ∈ N := fun G =>
    hAN (IntermediateField.subset_adjoin K _ ⟨G, rfl⟩)
  subst hQP
  refine relativeDegree_dvd_ord hcomp u a Q (fun g => ⟨β (l g), hmem _⟩)
    (fun g h0 => hβ (l g) (congrArg Subtype.val h0)) fun g hg g' hg' => ?_
  apply (algebraMap N Λ).injective
  have h1 := h (l g) (hlD g hg) (l g') (hlD g' hg')
  rw [← hrF, ← hrF, hl, hl] at h1
  have h2 : algebraMap N Λ (g ⟨β (l g'), hmem _⟩) = l g (β (l g')) := by
    conv_lhs => rw [← hl g]
    exact AlgEquiv.restrictNormal_commutes (l g) N _
  have h3 : β (l g * l g') = β (l (g * g')) := hβN _ _ (by
    rw [hl]
    exact (map_mul (AlgEquiv.restrictNormalHom N) _ _).trans (congrArg₂ (· * ·) (hl g) (hl g')))
  rw [map_mul, map_mul, map_pow, h2, ← IsScalarTower.algebraMap_apply]
  exact h1.trans (congrArg _ h3)

end Local

end SectionConjecture.Standard.HasseNorm
