import SectionConjecture.Standard.PadicGaloisValueGroup

/-!
# Finitely many `p`-th power classes from the Galois group of a `p`-adic field

If the absolute Galois group of `E` is isomorphic to that of a finite extension `k` of `ℚ_p`, then
`Eˣ / Eˣᵖ` is finite (`finiteIndex_range_pow_of_galois_equiv'`). For a finite extension `E₁` of
`E` that contains the `p`-th roots of unity, `E₁ˣ / p` is the group of continuous characters of
`G_{E₁}` with values in `μ_p` (Kummer theory, `natCard_openCharacters`), and `G_{E₁}` is isomorphic
to `G_{k₁}` for a finite extension `k₁` of `k`. The characters of `G_{k₁}` are finite in number,
since their restrictions to the open subgroup `G_{k₁(μ_p)}` are, and a character is determined by
its restriction and its values on coset representatives (`finite_openCharacters_of_finiteIndex`).
Finally `Eˣ / p` embeds into `E(ζ_p)ˣ / p` since `[E(ζ_p) : E]` is prime to `p` (norm argument,
`finiteIndex_range_pow_of_adjoin`). Compare L. Gitin, J. Koenigsmann and B. Stock,
arXiv:2602.08095v2, Lem. 3.19, p. 43.
-/

open Module IntermediateField

namespace SectionConjecture.Standard

instance {G T : Type*} [Group G] [TopologicalSpace G] [Group T] :
    Nonempty (OpenCharacters G T) :=
  ⟨⟨1, by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ⟩⟩

/-- If an open subgroup `H` of finite index has finitely many characters with values in a finite
group `A`, then so has `G`: a character is determined by its restriction to `H` and its values on
representatives of `G / H`. -/
theorem finite_openCharacters_of_finiteIndex {G A : Type*} [Group G] [TopologicalSpace G]
    [Group A] [Finite A] (H : Subgroup G) [H.FiniteIndex] [Finite (OpenCharacters H A)] :
    Finite (OpenCharacters G A) := by
  let r : OpenCharacters G A → OpenCharacters H A := fun χ ↦ ⟨χ.1.comp H.subtype, by
    have : ((χ.1.comp H.subtype).ker : Set H) = Subtype.val ⁻¹' (χ.1.ker : Set G) := by
      ext
      simp [MonoidHom.mem_ker]
    rw [this]
    exact χ.2.preimage continuous_subtype_val⟩
  refine Finite.of_injective (fun χ ↦ (r χ, fun q : G ⧸ H ↦ χ.1 q.out)) fun χ χ' h ↦ ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Subtype.ext (MonoidHom.ext fun g ↦ ?_)
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul H g
  have hg : g = (QuotientGroup.mk g : G ⧸ H).out * (t : G)⁻¹ := by rw [ht]; group
  have h3 := congrFun h2 (QuotientGroup.mk g)
  have h4 : χ.1 (t : G)⁻¹ = χ'.1 (t : G)⁻¹ := by
    have := DFunLike.congr_fun (congrArg Subtype.val h1) t⁻¹
    simpa [r] using this
  rw [hg, map_mul, map_mul, h3, h4]

section Equiv

variable {k Ω E M : Type*} [Field k] [Field Ω] [Algebra k Ω] [Field E] [Field M] [Algebra E M]

/-- Corresponding fields have equally many characters with values in the roots of unity. -/
theorem natCard_openCharacters_eq_of_galois_equiv [IsAlgClosed M] [IsAlgClosed Ω]
    (e : Gal(M/E) ≃* Gal(Ω/k)) (he : Continuous e) (he' : Continuous e.symm)
    {k' : IntermediateField k Ω} {E' : IntermediateField E M}
    (h : E'.fixingSubgroup = k'.fixingSubgroup.comap e.toMonoidHom) (m : ℕ) [NeZero (m : M)]
    [NeZero (m : Ω)] :
    Nat.card (OpenCharacters E'.fixingSubgroup (rootsOfUnity m M)) =
      Nat.card (OpenCharacters k'.fixingSubgroup (rootsOfUnity m Ω)) := by
  obtain ⟨ε⟩ := nonempty_rootsOfUnity_mulEquiv M Ω m
  have h1 (x : Gal(M/E)) : x ∈ E'.fixingSubgroup ↔ e x ∈ k'.fixingSubgroup := by
    rw [h]
    rfl
  let e' : E'.fixingSubgroup ≃* k'.fixingSubgroup :=
    { toFun := fun x ↦ ⟨e x, (h1 _).1 x.2⟩
      invFun := fun y ↦ ⟨e.symm y, (h1 _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e _ _) }
  exact natCard_openCharacters_congr e'
    (Continuous.subtype_mk (he.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (he'.comp continuous_subtype_val) _) ε

end Equiv

variable {p : ℕ} [Fact p.Prime]

/-- A finite extension `k₁` of a finite extension `k` of `ℚ_p` has finitely many continuous
characters with values in `μ_p`. -/
theorem finite_openCharacters_of_padic {k N : Type*} [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (k₁ : IntermediateField k N) [FiniteDimensional k k₁] :
    Finite (OpenCharacters k₁.fixingSubgroup (rootsOfUnity p N)) := by
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  have : IsAlgClosure k N := ⟨inferInstance, inferInstance⟩
  have : Normal k N := IsAlgClosure.normal k N
  have : IsGalois k N := ⟨⟩
  obtain ⟨k₀, _, hk₀⟩ := exists_finite_forall_pow_eq_one_mem (k := k) (N := N) hp.ne_zero
  let k₂ := k₁ ⊔ k₀
  have hle : k₁ ≤ k₂ := le_sup_left
  have hμ : ∀ ζ : N, ζ ^ p = 1 → ζ ∈ k₂ := fun ζ hζ ↦ (le_sup_right : k₀ ≤ k₂) (hk₀ ζ hζ)
  let : Algebra ℚ_[p] k₂ := ((algebraMap k k₂).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k k₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] k₂ := .trans ℚ_[p] k k₂
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_forall_mem hp.ne_zero hμ
  have h2 : Nat.card (OpenCharacters k₂.fixingSubgroup (rootsOfUnity p N)) ≠ 0 := by
    rw [← natCard_openCharacters hp.ne_zero hμ, index_range_pow_of_padic (p := p) hp hζ]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by split_ifs <;> simp [hp.ne_zero])
  have hHle : k₂.fixingSubgroup ≤ k₁.fixingSubgroup := fixingSubgroup_antitone hle
  let H := k₂.fixingSubgroup.subgroupOf k₁.fixingSubgroup
  have : H.FiniteIndex := ⟨by
    have h := Subgroup.relIndex_dvd_index_of_le hHle
    have hi : k₂.fixingSubgroup.index ≠ 0 := by
      rw [← finrank_eq_fixingSubgroup_index]
      exact finrank_pos.ne'
    exact fun h0 ↦ hi (Nat.eq_zero_of_zero_dvd (h0 ▸ h))⟩
  let e : H ≃* k₂.fixingSubgroup := Subgroup.subgroupOfEquivOfLe hHle
  have hc : Continuous e :=
    continuous_induced_rng.2 (by
      exact (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun x : H ↦ ((x : k₁.fixingSubgroup) : Gal(N/k))))
  have hc' : Continuous e.symm :=
    continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  have : Finite (OpenCharacters H (rootsOfUnity p N)) := by
    apply Nat.finite_of_card_ne_zero
    rwa [natCard_openCharacters_congr e hc hc' (MulEquiv.refl _)]
  exact finite_openCharacters_of_finiteIndex H

variable {k N E M : Type*} [Field k] [Field N] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N] [Field E] [CharZero E] [Field M]
  [Algebra E M] [IsAlgClosed M] [Algebra.IsAlgebraic E M]

/-- If `G_E ≅ G_k`, a finite extension `E₁` of `E` that contains the `p`-th roots of unity has
finitely many `p`-th power classes. -/
theorem finiteIndex_range_pow_of_galois_equiv (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e)
    (he' : Continuous e.symm) (E₁ : IntermediateField E M) [FiniteDimensional E E₁]
    (hμ : ∀ ζ : M, ζ ^ p = 1 → ζ ∈ E₁) : (powMonoidHom (α := E₁ˣ) p).range.FiniteIndex := by
  have hp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  have : NeZero (p : M) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : NeZero (p : N) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  have : IsAlgClosure k N := ⟨inferInstance, inferInstance⟩
  have : Normal k N := IsAlgClosure.normal k N
  have : IsGalois k N := ⟨⟩
  have : IsAlgClosure E M := ⟨inferInstance, inferInstance⟩
  have : Normal E M := IsAlgClosure.normal E M
  have : IsGalois E M := ⟨⟩
  obtain ⟨k₁, _, -, hk₁⟩ := exists_corresponding_field e.symm he' E₁
  have h : E₁.fixingSubgroup = k₁.fixingSubgroup.comap e.toMonoidHom := by
    rw [hk₁]
    ext x
    simp
  have := finite_openCharacters_of_padic (p := p) k₁
  constructor
  rw [natCard_openCharacters hp.ne_zero hμ, natCard_openCharacters_eq_of_galois_equiv e he he' h]
  exact Nat.card_pos.ne'

omit [Fact p.Prime] [CharZero E] in
/-- If `ζ` is a primitive `p`-th root of unity and `E(ζ)ˣ / p` is finite, then so is `Eˣ / p`:
`[E(ζ) : E] < p`, so an element of `E` that is a `p`-th power in `E(ζ)` is one in `E`, by taking
norms. -/
theorem finiteIndex_range_pow_of_adjoin (hp : p.Prime) {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    [(powMonoidHom (α := (E⟮ζ⟯)ˣ) p).range.FiniteIndex] :
    (powMonoidHom (α := Eˣ) p).range.FiniteIndex := by
  set L := E⟮ζ⟯
  have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic p E) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic hp.pos)
  have hint : IsIntegral E ζ := ⟨_, Polynomial.cyclotomic.monic p E, hroot⟩
  have : FiniteDimensional E L := adjoin.finiteDimensional hint
  set r := finrank E L with hrdef
  have hr : r < p := by
    rw [hrdef, adjoin.finrank hint]
    refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd E ζ hroot)
      (Polynomial.cyclotomic_ne_zero p E)).trans_lt ?_
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    exact Nat.sub_lt hp.pos one_pos
  have hcop : Nat.Coprime r p := (Nat.coprime_of_lt_prime finrank_pos.ne' hr hp).symm
  have h1 : (1 : ℤ) = r * Nat.gcdA r p + p * Nat.gcdB r p := by
    have := Nat.gcd_eq_gcd_ab r p
    rwa [hcop.gcd_eq_one, Nat.cast_one] at this
  let N : Lˣ →* Eˣ := Units.map (Algebra.norm E : L →* E)
  let f : Eˣ →* Lˣ := Units.map (algebraMap E L : E →* L)
  have hN (x : Eˣ) : N (f x) = x ^ r := Units.ext (by
    simp [N, f, Algebra.norm_algebraMap, r])
  refine Subgroup.finiteIndex_of_le (H := (powMonoidHom (α := Lˣ) p).range.comap f) ?_
  rintro x ⟨b, hb⟩
  have hb' : b ^ p = f x := hb
  have hx : x ^ r = N b ^ p := by rw [← hN, ← hb', map_pow]
  set a := Nat.gcdA r p
  set c := Nat.gcdB r p
  refine ⟨N b ^ a * x ^ c, ?_⟩
  change (N b ^ a * x ^ c) ^ p = x
  calc (N b ^ a * x ^ c) ^ p = ((x ^ r) ^ a) * (x ^ c) ^ (p : ℤ) := by
        rw [hx, mul_pow, ← zpow_natCast, ← zpow_natCast (x ^ c), ← zpow_natCast (N b) p,
          ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm (p : ℤ) a]
    _ = x ^ ((r : ℤ) * a + (p : ℤ) * c) := by
        rw [zpow_add, ← zpow_natCast x r, ← zpow_mul, ← zpow_mul, mul_comm (p : ℤ) c]
    _ = x := by rw [← h1, zpow_one]

/-- **Finitely many `p`-th power classes.** If the absolute Galois group of `E` is isomorphic to
that of a finite extension of `ℚ_p`, then `Eˣ / Eˣᵖ` is finite. -/
theorem finiteIndex_range_pow_of_galois_equiv' (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e)
    (he' : Continuous e.symm) : (powMonoidHom (α := Eˣ) p).range.FiniteIndex := by
  have hp : p.Prime := Fact.out
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap E M).injective
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot M p
  have hint : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
  have : FiniteDimensional E E⟮ζ⟯ := adjoin.finiteDimensional hint
  have hμ : ∀ ξ : M, ξ ^ p = 1 → ξ ∈ E⟮ζ⟯ := fun ξ hξ ↦ by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    exact pow_mem (mem_adjoin_simple_self E ζ) i
  have := finiteIndex_range_pow_of_galois_equiv e he he' E⟮ζ⟯ hμ
  exact finiteIndex_range_pow_of_adjoin hp hζ

end SectionConjecture.Standard
