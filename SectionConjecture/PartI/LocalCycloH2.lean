import SectionConjecture.Standard.RationalCohomology
import SectionConjecture.Standard.TateDuality
import SectionConjecture.PartI.MetroClasses

/-!
# `H²(G_L, ℚ_p(1))` is a line

Let `k` be a finite extension of `ℚ_ℓ` and `H` an open subgroup of `G_k`, so that `H = G_L` for
the finite extension `L` of `k` fixed by `H`. Then `H²(H, ℚ_p(1))`, the continuous cohomology of
`ℚ_p` (with its `p`-adic topology) twisted by the cyclotomic character, is one dimensional
(`finrank_H2_twist_of_isOpen`; the local invariant, draft §5, splitglobal.tex l.333–334).

* `cyclotomicCharacter_eq_of_comm`: the cyclotomic character is compatible with field
  embeddings intertwining two automorphisms.
* `nonempty_linearEquiv_continuousCohomology_res`: continuous cohomology is invariant under an
  isomorphism of topological groups.
* `exists_galoisEquiv_of_isOpen`: an open subgroup `H` of `G_k` is `G_L` for a finite extension
  `L` of `k`, compatibly with the cyclotomic characters. `L` is the fixed field of `H` in the
  separable closure, and the isomorphism is TauCeti's `galoisSubgroupEquiv`.
* `finrank_H2_twist_of_isOpen`: `H²(G_L, ℤ_p(1)) ≅ ℤ_p` through the local invariant
  (`Standard.nonempty_linearEquiv_cycloRep_H2`), and `H²(G_L, ℚ_p(1)) = H²(G_L, ℤ_p(1)) ⊗ ℚ_p`
  (`Standard.finrank_continuousCohomology_eq_one_of_linearEquiv`).

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI Topology

section Cyclotomic

variable {p : ℕ} [Fact p.Prime]

/-- **The cyclotomic character is compatible with embeddings**: if `j : Ω → Ω'` intertwines
`σ` and `σ'`, and both fields have all `p`-power roots of unity, then `σ` and `σ'` have the same
cyclotomic character. -/
theorem cyclotomicCharacter_eq_of_comm {Ω Ω' : Type*} [Field Ω] [Field Ω'] (j : Ω →+* Ω')
    (σ : Ω ≃+* Ω) (σ' : Ω' ≃+* Ω') (h : ∀ x, σ' (j x) = j (σ x))
    [∀ n, HasEnoughRootsOfUnity Ω (p ^ n)] [∀ n, HasEnoughRootsOfUnity Ω' (p ^ n)] :
    cyclotomicCharacter Ω p σ = cyclotomicCharacter Ω' p σ' := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_)
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have hζ' : IsPrimitiveRoot (j ζ) (p ^ n) := hζ.map_of_injective j.injective
  have h1 := cyclotomicCharacter.spec p σ ζ hζ.pow_eq_one
  have h2 := cyclotomicCharacter.spec p σ' (j ζ) hζ'.pow_eq_one
  rw [h, h1, map_pow] at h2
  exact ZMod.val_injective _ (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2)

end Cyclotomic

section Transport

variable {R : Type} [CommRing R] [TopologicalSpace R] {G H : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem map_eq_id_of_eq_id {X : TopRep R H} (θ : H →ₜ* H) (hθ : θ = ContinuousMonoidHom.id H)
    (f : TopRep.res (θ : H →* H) X ⟶ X) (hf : ∀ x, f.hom x = x) (n : ℕ) :
    ContinuousCohomology.map θ f n = 𝟙 _ := by
  subst hθ
  have : f = 𝟙 X := TopRep.hom_ext (DFunLike.ext _ _ hf)
  rw [this]
  exact ContinuousCohomology.map_id X n

/-- **Continuous cohomology is invariant under an isomorphism of topological groups**
`e : G ≃ H`: `Hⁿ(H, Y) ≅ Hⁿ(G, Y)`, with `G` acting through `e`. -/
theorem nonempty_linearEquiv_continuousCohomology_res (e : G ≃ₜ* H) (Y : TopRep R H) (n : ℕ) :
    Nonempty (continuousCohomology n Y ≃ₗ[R] continuousCohomology n
      (TopRep.res ((ContinuousMonoidHom.toContinuousMonoidHom e : G →ₜ* H) : G →* H) Y)) := by
  let φ : G →ₜ* H := ContinuousMonoidHom.toContinuousMonoidHom e
  let ψ : H →ₜ* G := ContinuousMonoidHom.toContinuousMonoidHom e.symm
  let c : TopRep.res (ψ : H →* G) (TopRep.res (φ : G →* H) Y) ⟶ Y := TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id R Y
      isIntertwining' := fun h ↦ by
        ext y
        change Y.ρ (e (e.symm h)) y = Y.ρ h y
        rw [e.apply_symm_apply] }
  have h1 : φ.comp ψ = ContinuousMonoidHom.id H := by
    ext x
    exact e.apply_symm_apply x
  have h2 : ψ.comp φ = ContinuousMonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  let A := ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : G →* H) Y)) n
  let B := ContinuousCohomology.map ψ c n
  have hAB : A ≫ B = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp]
    exact map_eq_id_of_eq_id _ h1 _ (fun _ ↦ rfl) n
  have hBA : B ≫ A = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp]
    exact map_eq_id_of_eq_id _ h2 _ (fun _ ↦ rfl) n
  exact ⟨({ hom := A, inv := B, hom_inv_id := hAB, inv_hom_id := hBA } :
    continuousCohomology n Y ≅ _).toContinuousLinearEquiv.toLinearEquiv⟩

end Transport

section Galois

variable (p : ℕ) [Fact p.Prime]

/-- Restricting `g : G_L` to the separable closure keeps its cyclotomic character. -/
theorem cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv (L : Type) [Field L] [CharZero L]
    (g : Field.absoluteGaloisGroup L) :
    cyclotomicCharacter (SeparableClosure L) p
        (AlgEquiv.toRingEquiv (absoluteGaloisGroupRestrictEquiv L g)) =
      cyclotomicCharacter (AlgebraicClosure L) p (AlgEquiv.toRingEquiv g) := by
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  exact cyclotomicCharacter_eq_of_comm (algebraMap (SeparableClosure L) (AlgebraicClosure L)) _ _
    (fun x ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply L g x).symm)

/-- `galoisSubgroupEquiv K L σ : G_L ≅ galoisSubgroup K L σ` keeps cyclotomic characters. -/
theorem cyclotomicCharacter_galoisSubgroupEquiv (K L : Type) [Field K] [CharZero K] [Field L]
    [Algebra K L] (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]
    (g : AbsoluteGaloisGroup L) :
    cyclotomicCharacter (SeparableClosure K) p
        (AlgEquiv.toRingEquiv (galoisSubgroupEquiv K L σ g : AbsoluteGaloisGroup K)) =
      cyclotomicCharacter (SeparableClosure L) p (AlgEquiv.toRingEquiv g) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  exact (cyclotomicCharacter_eq_of_comm (separableClosureRingEquiv K L σ).toRingHom _ _
    (fun x ↦ galoisSubgroupEquiv_apply_separableClosureRingEquiv K L σ g x)).symm

/-- **An open subgroup of `G_k` is the absolute Galois group of a finite extension**: for `H` open
in `G_k`, there are a finite extension `L` of `k` and an isomorphism `G_L ≅ H` of topological
groups compatible with the cyclotomic characters. `L` is the fixed field of `H` in `kˢ`, finite
over `k` since `H` is open (`InfiniteGalois.isOpen_iff_finite`), and `G_L ≅ H` is TauCeti's
`galoisSubgroupEquiv`. -/
theorem exists_galoisEquiv_of_isOpen (k : Type) [Field k] [CharZero k]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (e : Field.absoluteGaloisGroup L ≃ₜ* H),
      ∀ g : Field.absoluteGaloisGroup L,
        cyclotomicCharacter (AlgebraicClosure L) p (AlgEquiv.toRingEquiv g) =
          cyclotomicCharacter (AlgebraicClosure k) p
            (AlgEquiv.toRingEquiv (e g : Field.absoluteGaloisGroup k)) := by
  let ek := absoluteGaloisGroupRestrictEquiv k
  let V : Subgroup (AbsoluteGaloisGroup k) := H.map ek.toMulEquiv.toMonoidHom
  have hVo : IsOpen (V : Set (AbsoluteGaloisGroup k)) := by
    rw [Subgroup.coe_map]
    exact ek.isOpenMap _ hH
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField k (SeparableClosure k),
      L = IntermediateField.fixedField V := ⟨_, rfl⟩
  have hLV : L.fixingSubgroup = V :=
    hL ▸ InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen hVo⟩
  have : FiniteDimensional k L := (InfiniteGalois.isOpen_iff_finite L).1 (by
    change IsOpen (L.fixingSubgroup : Set (AbsoluteGaloisGroup k))
    rw [hLV]
    exact hVo)
  have hS : (galoisSubgroup k L L.val).toSubgroup = V := by
    rw [galoisSubgroup_toSubgroup, IntermediateField.fieldRange_val, hLV]
  let ψ₁ : (galoisSubgroup k L L.val).toSubgroup ≃ₜ* V :=
    { MulEquiv.subgroupCongr hS with
      continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
      continuous_invFun := continuous_induced_rng.2 continuous_subtype_val }
  let ψ₂ : H ≃ₜ* V :=
    { ek.toMulEquiv.subgroupMap H with
      continuous_toFun := continuous_induced_rng.2 (ek.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.2 (ek.symm.continuous.comp continuous_subtype_val) }
  let e : Field.absoluteGaloisGroup L ≃ₜ* H :=
    ((absoluteGaloisGroupRestrictEquiv L).trans (galoisSubgroupEquiv k L L.val)).trans
      (ψ₁.trans ψ₂.symm)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  refine ⟨L, inferInstance, inferInstance, inferInstance, e, fun g ↦ ?_⟩
  have he : ek (e g : Field.absoluteGaloisGroup k) =
      (galoisSubgroupEquiv k L L.val (absoluteGaloisGroupRestrictEquiv L g) :
        AbsoluteGaloisGroup k) :=
    ek.apply_symm_apply _
  rw [← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv p L g,
    ← cyclotomicCharacter_galoisSubgroupEquiv p k L L.val, ← he,
    cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv p k]

end Galois

section Local

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Algebra ℚ_[ℓ] k]
  [FiniteDimensional ℚ_[ℓ] k]

include ℓ in
/-- **`H²(G_L, ℚ_p(1))` is a line** (the local invariant; draft §5, splitglobal.tex l.333–334).
Let `k` be a finite extension of `ℚ_ℓ`, `H` an open subgroup of `G_k` and `ψ` the cyclotomic
character of `H` with values in `ℚ_p`. Then `H²(H, ℚ_p(ψ))` is one dimensional.

`H = G_L` for a finite extension `L` (`exists_galoisEquiv_of_isOpen`), and
`H²(G_L, ℤ_p(1)) ≅ ℤ_p` through the local invariant (`Standard.nonempty_linearEquiv_cycloRep_H2`;
J.-P. Serre, *Local Fields*, XIII §3). The inclusion `ℤ_p(1) ⊆ ℚ_p(1)` is an open embedding
spanning `ℚ_p(1)` up to powers of `p`, so `H²(G_L, ℚ_p(1)) = H²(G_L, ℤ_p(1)) ⊗ ℚ_p`
(`Standard.finrank_continuousCohomology_eq_one_of_linearEquiv`). -/
theorem finrank_H2_twist_of_isOpen (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k))) (ψ : H →* ℚ_[p]ˣ)
    (hψ : ∀ σ : H, (ψ σ : ℚ_[p]) = ((cyclotomicCharacter (AlgebraicClosure k) p
      (AlgEquiv.toRingEquiv (σ : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p])) :
    Module.finrank ℚ_[p] (continuousCohomology 2 (twistRep ψ (trivialRep ℚ_[p] ℚ_[p] H))) = 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  obtain ⟨L, _, _, _, e, he⟩ := exists_galoisEquiv_of_isOpen p k H hH
  let : Algebra ℚ_[ℓ] L := ((algebraMap k L).comp (algebraMap ℚ_[ℓ] k)).toAlgebra
  have : IsScalarTower ℚ_[ℓ] k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[ℓ] L := Module.Finite.trans k L
  let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] L
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] L
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  have : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  set Y := twistRep ψ (trivialRep ℚ_[p] ℚ_[p] H)
  obtain ⟨E⟩ := nonempty_linearEquiv_continuousCohomology_res e Y 2
  rw [E.finrank_eq]
  obtain ⟨c⟩ := PadicTateTwist.nonempty_linearEquiv p (AlgebraicClosure L)
  obtain ⟨E₂⟩ := nonempty_linearEquiv_cycloRep_H2 L p
  -- `c : ℤ_p(1) ≅ ℤ_p` is continuous: it maps the open kernel of `ℤ_p(1) → μ_{p^n}`, which is
  -- `p^n ℤ_p(1)`, into `p^n ℤ_p`.
  have hc : Continuous c := by
    refine continuous_of_continuousAt_zero c ?_
    rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    have hopen : IsOpen {x : PadicTateTwist p (AlgebraicClosure L) | TateModule.proj n x = 0} :=
      (TateModule.isLocallyConstant_proj n).isOpen_fiber 0
    filter_upwards [hopen.mem_nhds (map_zero (TateModule.proj n))] with x hx
    obtain ⟨y, rfl⟩ := (TateModule.proj_eq_zero_iff n x).1 hx
    rw [map_smul, smul_eq_mul, Metric.mem_ball, dist_zero_right, norm_mul, PadicInt.norm_p_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)) hn
  let c' := hc.homeoOfEquivCompactToT2 (f := c.toEquiv)
  let f : cycloRep L p →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res ((ContinuousMonoidHom.toContinuousMonoidHom e :
        Field.absoluteGaloisGroup L →ₜ* H) : Field.absoluteGaloisGroup L →* H) Y :=
    { toFun x := ((c x : ℤ_[p]) : ℚ_[p])
      map_add' x y :=
        (congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (c.map_add x y)).trans (PadicInt.coe_add _ _)
      map_smul' a x :=
        (congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (c.map_smul a x)).trans (PadicInt.coe_mul _ _)
      cont := PadicInt.isOpenEmbedding_coe.continuous.comp hc }
  have hfe : IsOpenEmbedding f :=
    PadicInt.isOpenEmbedding_coe.comp c'.isOpenEmbedding
  refine Standard.finrank_continuousCohomology_eq_one_of_linearEquiv f (fun g x ↦ ?_) hfe
    (fun y ↦ ?_) 2 E₂
  · let g' : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := g
    let x' : PadicTateTwist p (AlgebraicClosure L) := x
    have h1 : c (PadicTateTwist.galoisRepresentation (p := p) (F := L) g' x') =
        ((cyclotomicCharacter (AlgebraicClosure L) p (AlgEquiv.toRingEquiv g) : ℤ_[p]ˣ) :
          ℤ_[p]) * c x' := by
      rw [PadicTateTwist.galoisRepresentation_apply_eq_smul, map_smul, smul_eq_mul]
    change ((c (PadicTateTwist.galoisRepresentation (p := p) (F := L) g' x') : ℤ_[p]) : ℚ_[p]) =
      ((ψ (e g) : ℚ_[p]ˣ) : ℚ_[p]) * ((c x' : ℤ_[p]) : ℚ_[p])
    rw [h1, PadicInt.coe_mul, hψ, he]
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖y‖
      (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
    have hz : ‖(p : ℚ_[p]) ^ m * y‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow]
      have hp : (0 : ℝ) < (p : ℝ) ^ m :=
        pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ hp, mul_one]
      exact hm.le
    refine ⟨m, c.symm (⟨(p : ℚ_[p]) ^ m * y, hz⟩ : ℤ_[p]), ?_⟩
    change ((c (c.symm (⟨(p : ℚ_[p]) ^ m * y, hz⟩ : ℤ_[p])) : ℤ_[p]) : ℚ_[p]) = _
    erw [LinearEquiv.apply_symm_apply]
    rfl

end Local

end SectionConjecture
