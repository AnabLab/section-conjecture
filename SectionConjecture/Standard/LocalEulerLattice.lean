import SectionConjecture.Standard.LatticeLevelCohomology
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.PartI.LocalCycloH2

/-!
# Tate's local Euler characteristic formula for `ℚ_p`-representations

Let `L` be a finite extension of `ℚ_p` and `W` a finite dimensional continuous
`ℚ_p`-representation of `G_L`. Then
`dim H¹(L, W) = dim H⁰(L, W) + dim H²(L, W) + [L : ℚ_p] dim W`
(`finrank_continuousCohomology_one_eq_absolute`).

Choose a `G_L`-stable lattice `T ≅ ℤ_p^d` in `W` (`LatticeLevels.exists_basis_norm_mat_le_one`).
For its levels `T_n = (ℤ/p^n)^d`, the finite formula gives
`#H¹(T_n) = #H⁰(T_n) · #H²(T_n) · p^{n d [L : ℚ_p]}` (`card_continuousCohomology_one_padic`),
and `#Hⁱ(T_n)` is `p^{n dim Hⁱ(L, W)}` up to a factor bounded independently of `n`
(`LatticeLevels.exists_card_continuousCohomology_levelRep_le`,
`LatticeLevels.finrank_continuousCohomology_eq_finrank_intRep`). Letting `n → ∞` gives the formula
(J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2).

An open subgroup `H` of `G_k` is `G_L` for the finite extension `L` of `k` it fixes, with
`[L : k] = [G_k : H]` (`exists_galoisEquiv_of_isOpen_finrank`).
-/

namespace SectionConjecture.Standard

open Module

/-- **An open subgroup of `G_k` is the absolute Galois group of an extension of degree its
index**: for `H` open in `G_k`, there are a finite extension `L` of `k` with `[L : k] = [G_k : H]`
and an isomorphism `G_L ≅ H` of topological groups. `L` is the fixed field of `H`, as in
`exists_galoisEquiv_of_isOpen`, and its degree is the index of its fixing subgroup
(`IntermediateField.finrank_eq_fixingSubgroup_index`). -/
theorem exists_galoisEquiv_of_isOpen_finrank (k : Type) [Field k] [CharZero k]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (_ : Field.absoluteGaloisGroup L ≃ₜ* H), finrank k L = H.index := by
  let ek := TauCeti.absoluteGaloisGroupRestrictEquiv k
  let V : Subgroup (TauCeti.AbsoluteGaloisGroup k) := H.map ek.toMulEquiv.toMonoidHom
  have hVo : IsOpen (V : Set (TauCeti.AbsoluteGaloisGroup k)) := by
    rw [Subgroup.coe_map]
    exact ek.isOpenMap _ hH
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField k (SeparableClosure k),
      L = IntermediateField.fixedField V := ⟨_, rfl⟩
  have hLV : L.fixingSubgroup = V :=
    hL ▸ InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen hVo⟩
  have : FiniteDimensional k L := (InfiniteGalois.isOpen_iff_finite L).1 (by
    change IsOpen (L.fixingSubgroup : Set (TauCeti.AbsoluteGaloisGroup k))
    rw [hLV]
    exact hVo)
  have hS : (TauCeti.galoisSubgroup k L L.val).toSubgroup = V := by
    rw [TauCeti.galoisSubgroup_toSubgroup, IntermediateField.fieldRange_val, hLV]
  let ψ₁ : (TauCeti.galoisSubgroup k L L.val).toSubgroup ≃ₜ* V :=
    { MulEquiv.subgroupCongr hS with
      continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
      continuous_invFun := continuous_induced_rng.2 continuous_subtype_val }
  let ψ₂ : H ≃ₜ* V :=
    { ek.toMulEquiv.subgroupMap H with
      continuous_toFun := continuous_induced_rng.2 (ek.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.2 (ek.symm.continuous.comp continuous_subtype_val) }
  let e : Field.absoluteGaloisGroup L ≃ₜ* H :=
    ((TauCeti.absoluteGaloisGroupRestrictEquiv L).trans
      (TauCeti.galoisSubgroupEquiv k L L.val)).trans (ψ₁.trans ψ₂.symm)
  refine ⟨L, inferInstance, inferInstance, inferInstance, e, ?_⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hLV]
  exact Subgroup.index_map_equiv H ek.toMulEquiv

/-- **Tate's local Euler characteristic formula** for a finite dimensional continuous
`ℚ_p`-representation `W` of `G_L`, `L` a finite extension of `ℚ_p`:
`dim H¹(L, W) = dim H⁰(L, W) + dim H²(L, W) + [L : ℚ_p] dim W`. For a stable lattice `T` with
levels `T_n`, `#H¹(T_n) = #H⁰(T_n) · #H²(T_n) · p^{n d [L : ℚ_p]}`, and `#Hⁱ(T_n)` is
`p^{n dim Hⁱ(L, W)}` up to bounded factors (J. Tate, *Relations between `K₂` and Galois
cohomology*, Invent. Math. 36 (1976), 257–274, §2). -/
theorem finrank_continuousCohomology_one_eq_absolute (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (W : TopRep.{0} ℚ_[p] (Field.absoluteGaloisGroup L)) [FiniteDimensional ℚ_[p] W.V]
    [T2Space W.V] (hWc : Continuous fun x : Field.absoluteGaloisGroup L × W.V ↦ W.ρ x.1 x.2) :
    finrank ℚ_[p] (continuousCohomology 1 W) =
      finrank ℚ_[p] (continuousCohomology 0 W) + finrank ℚ_[p] (continuousCohomology 2 W) +
        finrank ℚ_[p] L * finrank ℚ_[p] W.V := by
  obtain ⟨b, hb⟩ := LatticeLevels.exists_basis_norm_mat_le_one W hWc
  let A := LatticeLevels.intMat b hb hWc
  have hM (n : ℕ) : IsFiniteDiscrete L (LatticeLevels.levelRep A n) :=
    let h := LatticeLevels.isFiniteDiscreteRep_levelRep A n
    ⟨h.finite, h.discrete, h.continuous_action⟩
  have hfin (j n : ℕ) : Finite (continuousCohomology j (LatticeLevels.levelRep A n)) :=
    finite_continuousCohomology_padic p L _ (hM n) j
  obtain ⟨C₀, h₀⟩ := LatticeLevels.exists_card_continuousCohomology_levelRep_le A hfin 0
  obtain ⟨C₁, h₁⟩ := LatticeLevels.exists_card_continuousCohomology_levelRep_le A hfin 1
  obtain ⟨C₂, h₂⟩ := LatticeLevels.exists_card_continuousCohomology_levelRep_le A hfin 2
  rw [LatticeLevels.finrank_continuousCohomology_eq_finrank_intRep b hb hWc 0,
    LatticeLevels.finrank_continuousCohomology_eq_finrank_intRep b hb hWc 1,
    LatticeLevels.finrank_continuousCohomology_eq_finrank_intRep b hb hWc 2]
  set r₀ := finrank ℤ_[p] (continuousCohomology 0 (LatticeLevels.intRep A))
  set r₁ := finrank ℤ_[p] (continuousCohomology 1 (LatticeLevels.intRep A))
  set r₂ := finrank ℤ_[p] (continuousCohomology 2 (LatticeLevels.intRep A))
  set e := finrank ℚ_[p] L * finrank ℚ_[p] W.V
  have heuler (n : ℕ) : Nat.card (continuousCohomology 1 (LatticeLevels.levelRep A n)) =
      Nat.card (continuousCohomology 0 (LatticeLevels.levelRep A n)) *
        Nat.card (continuousCohomology 2 (LatticeLevels.levelRep A n)) * p ^ (n * e) := by
    have hcard : Nat.card (LatticeLevels.levelRep A n) = p ^ (n * finrank ℚ_[p] W.V) := by
      change Nat.card (Fin (finrank ℚ_[p] W.V) → ZMod (p ^ n)) = _
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    rw [card_continuousCohomology_one_padic p L _ (hM n), hcard, padicValNat.prime_pow,
      show finrank ℚ_[p] L * (n * finrank ℚ_[p] W.V) = n * e by ring]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply le_antisymm
  · refine le_of_forall_pow_mul_le hp (K := C₀ * C₂) fun n ↦ ?_
    calc p ^ (n * r₁) ≤ Nat.card (continuousCohomology 1 (LatticeLevels.levelRep A n)) :=
          (h₁ n).1
      _ = _ := heuler n
      _ ≤ C₀ * p ^ (n * r₀) * (C₂ * p ^ (n * r₂)) * p ^ (n * e) :=
        Nat.mul_le_mul (Nat.mul_le_mul (h₀ n).2 (h₂ n).2) le_rfl
      _ = C₀ * C₂ * p ^ (n * (r₀ + r₂ + e)) := by ring
  · refine le_of_forall_pow_mul_le hp (K := C₁) fun n ↦ ?_
    calc p ^ (n * (r₀ + r₂ + e)) = p ^ (n * r₀) * p ^ (n * r₂) * p ^ (n * e) := by ring
      _ ≤ Nat.card (continuousCohomology 0 (LatticeLevels.levelRep A n)) *
            Nat.card (continuousCohomology 2 (LatticeLevels.levelRep A n)) * p ^ (n * e) :=
        Nat.mul_le_mul (Nat.mul_le_mul (h₀ n).1 (h₂ n).1) le_rfl
      _ = _ := (heuler n).symm
      _ ≤ C₁ * p ^ (n * r₁) := (h₁ n).2

end SectionConjecture.Standard
