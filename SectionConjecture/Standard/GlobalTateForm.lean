import SectionConjecture.Standard.TatePolarization
import SectionConjecture.Standard.PoitouTate

/-!
# A Tate form for every abelian variety in characteristic zero

For an abelian variety `A` over a field `K` of characteristic zero and an algebraically closed
field `Ω ⊇ K`, the Tate module `T_pA(Ω)` carries a nondegenerate `ℤ_p`-bilinear form that
transforms under `Aut(Ω/K)` by the cyclotomic character (`HasTateForm`,
`hasTateForm_of_isAlgClosed`). Over `K̄` it gives a nondegenerate Galois-equivariant pairing
`T_pA × T_pA → ℤ_p(1)` (`exists_topPairing_of_hasTateForm`), which proves
`Standard.exists_topPairing_globalTateRep`.

The form comes from a polarization of the complex points: openai/math's Weil-compatible Riemann
form (`AGp.exists_weil`) gives a nondegenerate form on `T_pA(ℂ)` with the cyclotomic
transformation law (`exists_complexTatePairing_of_weil`, `Standard/ComplexTateForm.lean`). To
reach an arbitrary `K`:
* `A` descends to a countable subfield `k ⊆ K` (`exists_countable_descent`), and `k` embeds in
  `ℂ`;
* `T_pA` does not change under extensions of algebraically closed fields
  (`bijective_mapLinearMap`);
* automorphisms of `k̄` extend to `ℂ` (openai/math's `extend_pair`, as `k̄` is countable), and
  automorphisms of `Ω` restrict to `k̄` (`AlgEquiv.restrictNormal`), with the same cyclotomic
  character (`Arith.Local.cyclotomicCharacter_eq`).
-/

open TauCeti SAV AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open SectionConjecture.LogBound.Vertical (base base_map model model_abVar points points_map
  points_symm)

namespace SectionConjecture.Standard

noncomputable section

section Transport

variable {p : ℕ} [Fact p.Prime]

/-- A Tate form moves along an isomorphism of Tate modules that matches every automorphism of
`Ω` with an automorphism of `Ω'` with the same cyclotomic character. -/
theorem HasTateForm.of_linearEquiv {k k' Ω Ω' : Type} [Field k] [Field k'] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k' Ω'] {A : AbVar k} {A' : AbVar k'}
    (Φ : TateModule p (A.Point Ω) ≃ₗ[ℤ_[p]] TateModule p (A'.Point Ω'))
    (hΦ : ∀ σ : Ω ≃ₐ[k] Ω, ∃ τ : Ω' ≃ₐ[k'] Ω',
      cyclotomicCharacter Ω p σ.toRingEquiv = cyclotomicCharacter Ω' p τ.toRingEquiv ∧
        ∀ x, Φ (TateModule.mapLinearMap (A.map σ.toAlgHom) x) =
          TateModule.mapLinearMap (A'.map τ.toAlgHom) (Φ x))
    (h : HasTateForm A' Ω' p) : HasTateForm A Ω p := by
  obtain ⟨e, he, hnd⟩ := h
  refine ⟨e.compl₁₂ Φ.toLinearMap Φ.toLinearMap, fun σ x y ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨τ, hχ, hτ⟩ := hΦ σ
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hτ, he, hχ]
  · apply Φ.injective
    rw [map_zero]
    refine hnd _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact hy x

/-- The isomorphism of Tate modules induced by an isomorphism of groups. -/
def tateLinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] (E : M ≃+ N) :
    TateModule p M ≃ₗ[ℤ_[p]] TateModule p N where
  toLinearMap := TateModule.mapLinearMap E.toAddMonoidHom
  invFun := TateModule.mapLinearMap E.symm.toAddMonoidHom
  left_inv _ := TateModule.ext fun _ ↦ Subtype.ext (E.symm_apply_apply _)
  right_inv _ := TateModule.ext fun _ ↦ Subtype.ext (E.apply_symm_apply _)

end Transport

section Comparison

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (p : ℕ) [Fact p.Prime]

omit [CharZero k] in
/-- The maps of Tate modules induced by `k`-algebra maps compose. -/
theorem mapLinearMap_map_comp {R S T : Type} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (g : S →ₐ[k] T) (f : R →ₐ[k] S)
    (x : TateModule p (A.Point R)) :
    TateModule.mapLinearMap (A.map g) (TateModule.mapLinearMap (A.map f) x) =
      TateModule.mapLinearMap (A.map (g.comp f)) x :=
  TateModule.ext fun _ ↦ Subtype.ext (A.map_comp g f _).symm

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

/-- `T_pA(Ω) → T_pA(Ω')` along `j : Ω → Ω'` is bijective when `Ω` is algebraically closed:
`A(Ω) → A(Ω')` is injective, and torsion points over `Ω'` descend to `Ω` (`SAV.PowAPI.desc`). -/
theorem bijective_mapLinearMap [IsAlgClosed Ω] (j : Ω →ₐ[k] Ω') :
    Function.Bijective (TateModule.mapLinearMap (p := p) (A.map j)) := by
  refine ⟨fun x y he ↦ TateModule.ext fun n ↦ Subtype.ext (A.map_injective j ?_), fun x ↦ ?_⟩
  · exact congrArg (fun z ↦ (TateModule.proj n z : A.Point Ω')) he
  · have hex (n : ℕ) : ∃ y : TateModuleLevel p (A.Point Ω) n,
        A.map j y.val = (TateModule.proj n x).val := by
      obtain ⟨y, hy, hy'⟩ := PowAPI.desc A (pow_pos (Fact.out : p.Prime).pos n) j
        (TateModule.proj n x).val
        (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).property)
      exact ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩, hy'⟩
    choose y hy using hex
    have hyc (n : ℕ) : tateModuleTransition p (A.Point Ω) n (y (n + 1)) = y n := by
      apply Subtype.ext
      apply A.map_injective j
      change A.map j (p • (y (n + 1)).val) = A.map j (y n).val
      rw [map_nsmul, hy (n + 1), hy n]
      exact congrArg Subtype.val (TateModule.proj_succ x n)
    exact ⟨TateModule.mk y hyc, TateModule.ext fun n ↦ Subtype.ext (hy n)⟩

/-- The isomorphism `T_pA(Ω) ≅ T_pA(Ω')` along `j : Ω → Ω'`, for `Ω` algebraically closed. -/
def tateMapEquiv [IsAlgClosed Ω] (j : Ω →ₐ[k] Ω') :
    TateModule p (A.Point Ω) ≃ₗ[ℤ_[p]] TateModule p (A.Point Ω') :=
  LinearEquiv.ofBijective _ (bijective_mapLinearMap A p j)

theorem tateMapEquiv_apply [IsAlgClosed Ω] (j : Ω →ₐ[k] Ω') (x : TateModule p (A.Point Ω)) :
    tateMapEquiv A p j x = TateModule.mapLinearMap (A.map j) x :=
  rfl

variable {A p} [∀ i, HasEnoughRootsOfUnity Ω (p ^ i)] [∀ i, HasEnoughRootsOfUnity Ω' (p ^ i)]

/-- A Tate form over `Ω'` restricts to `Ω ⊆ Ω'` if every automorphism of `Ω` extends to `Ω'`. -/
theorem HasTateForm.of_extend [IsAlgClosed Ω] (j : Ω →ₐ[k] Ω')
    (hext : ∀ σ : Ω ≃ₐ[k] Ω, ∃ τ : Ω' ≃ₐ[k] Ω', ∀ x, j (σ x) = τ (j x))
    (h : HasTateForm A Ω' p) : HasTateForm A Ω p :=
  HasTateForm.of_linearEquiv (tateMapEquiv A p j) (fun σ ↦ by
    obtain ⟨τ, hτ⟩ := hext σ
    refine ⟨τ, Arith.Local.cyclotomicCharacter_eq p j.toRingHom σ.toRingEquiv τ.toRingEquiv hτ,
      fun x ↦ ?_⟩
    rw [tateMapEquiv_apply, tateMapEquiv_apply, mapLinearMap_map_comp, mapLinearMap_map_comp]
    congr 3
    exact AlgHom.ext hτ) h

/-- A Tate form over a normal algebraically closed `Ω` extends to `Ω' ⊇ Ω`: automorphisms of
`Ω'` restrict to `Ω`. -/
theorem HasTateForm.of_normal [IsAlgClosed Ω] [Normal k Ω] (j : Ω →ₐ[k] Ω')
    (h : HasTateForm A Ω p) : HasTateForm A Ω' p :=
  HasTateForm.of_linearEquiv (tateMapEquiv A p j).symm (fun τ ↦ by
    let : Algebra Ω Ω' := j.toRingHom.toAlgebra
    have : IsScalarTower k Ω Ω' := IsScalarTower.of_algebraMap_eq fun c ↦ (j.commutes c).symm
    have hσ (x : Ω) : j (τ.restrictNormal Ω x) = τ (j x) := τ.restrictNormal_commutes Ω x
    refine ⟨τ.restrictNormal Ω, (Arith.Local.cyclotomicCharacter_eq p j.toRingHom _
      τ.toRingEquiv hσ).symm, fun x ↦ ?_⟩
    apply (tateMapEquiv A p j).injective
    rw [LinearEquiv.apply_symm_apply, tateMapEquiv_apply, mapLinearMap_map_comp,
      show j.comp (τ.restrictNormal Ω).toAlgHom = τ.toAlgHom.comp j from AlgHom.ext hσ,
      ← mapLinearMap_map_comp, ← tateMapEquiv_apply A p j, LinearEquiv.apply_symm_apply]) h

end Comparison

section Countable

variable {k : Type} [Field k] [CharZero k] (B : AbVar k) (p : ℕ) [Fact p.Prime]

/-- **An abelian variety over a countable field of characteristic zero has a Tate form** over
every algebraically closed extension. -/
theorem hasTateForm_of_countable [Countable k] (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] : HasTateForm B Ω p := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨ι⟩ := CountableComplexEmbedding.countable_field_has_complex_embedding k
  let : Algebra k ℂ := ι.toAlgebra
  have hC : HasTateForm B ℂ p := by
    let := AGp.ExpTheory.assembled
    let := AGp.WeilTheory.assembled
    obtain ⟨m, hm⟩ := (model_abVar B).exists_mark_dim (base k ℂ)
    obtain ⟨P, hP⟩ := AGp.exists_weil (model_abVar B) (base k ℂ)
    exact exists_complexTatePairing_of_weil B m hm p P hP
  have : Countable (AlgebraicClosure k) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Algebra.IsAlgebraic.cardinalMk_le_max k (AlgebraicClosure k)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  let j₁ : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
  refine HasTateForm.of_normal (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Ω)
    (HasTateForm.of_extend j₁ (fun σ ↦ ?_) hC)
  obtain ⟨g, hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair j₁.toRingHom
    (j₁.comp σ.toAlgHom).toRingHom
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun c ↦ ?_, fun x ↦ (hg x).symm⟩
  have h := hg (algebraMap k _ c)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h
  exact h

/-- **An abelian variety over a field of characteristic zero has a Tate form** over every
algebraically closed extension: it descends to a countable subfield (`exists_countable_descent`),
and the Tate modules over `Ω` agree. -/
theorem hasTateForm_of_isAlgClosed {K : Type} [Field K] [CharZero K] (A : AbVar K) (Ω : Type)
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] : HasTateForm A Ω p := by
  obtain ⟨k, _, B, ⟨a⟩⟩ := exists_countable_descent A
  let j : k →+* K := k.subtype
  have : CharZero k := j.charZero
  let : Algebra k Ω := ((algebraMap K Ω).comp j).toAlgebra
  have e : (Sp.map j).pt (base K Ω) = base k Ω := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  let E : A.Point Ω ≃+ B.Point Ω := (points A Ω).trans ((a.pt e).trans (points B Ω).symm)
  refine HasTateForm.of_linearEquiv (tateLinearEquiv E) (fun σ ↦ ?_)
    (hasTateForm_of_countable B p Ω)
  let τ : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun c ↦ σ.commutes (j c)
  refine ⟨τ, rfl, fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_⟩
  change (points B Ω).symm (a.pt e (points A Ω (A.map σ.toAlgHom _))) =
    B.map τ.toAlgHom ((points B Ω).symm (a.pt e (points A Ω _)))
  rw [points_map, ← points_symm]
  exact congrArg (points B Ω).symm (a.pt_map e e _ _ _ _)

end Countable

/-! ### The pairing -/

section Pairing

variable {p : ℕ} [Fact p.Prime]

/-- **A `ℤ_p`-bilinear map of Tate modules is jointly continuous**: modulo `p^n` it depends only on
the arguments modulo `p^n`, because the kernel of `T_pM → M[p^n]` is `p^n T_pM`
(`TateModule.proj_eq_zero_iff`). -/
theorem TateModule.continuous_bilinear {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : TateModule p M →ₗ[ℤ_[p]] TateModule p N →ₗ[ℤ_[p]] TateModule p P) :
    Continuous fun q : TateModule p M × TateModule p N ↦ f q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ ↦ ?_
  have h₁ := (continuous_fst.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := M) n) q₀.1)
  have h₂ := (continuous_snd.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := N) n) q₀.2)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  obtain ⟨u, hu⟩ := (TateModule.proj_eq_zero_iff n (q.1 - q₀.1)).1 (by rw [map_sub, hq₁, sub_self])
  obtain ⟨v, hv⟩ := (TateModule.proj_eq_zero_iff n (q.2 - q₀.2)).1 (by rw [map_sub, hq₂, sub_self])
  set c := (p : ℤ_[p]) ^ n
  have hf : f q.1 q.2 = f q₀.1 q₀.2 + c • (f q₀.1 v + f u q.2) := by
    rw [show q.1 = q₀.1 + c • u by rw [hu]; abel, show q.2 = q₀.2 + c • v by rw [hv]; abel]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    abel
  rw [hf, map_add, (TateModule.proj_eq_zero_iff n _).2 ⟨_, rfl⟩, add_zero]

variable {K : Type} [Field K] [CharZero K] {A : AbVar K} {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb]

/-- **A Tate form gives a nondegenerate pairing `T_pA × T_pA → ℤ_p(1)`.** Identify `ℤ_p(1)` with
`ℤ_p` (`PadicTateTwist.nonempty_linearEquiv`): `Gal(K̄/K)` acts on it by the cyclotomic character
(`PadicTateTwist.galoisRepresentation_apply_eq_smul`), as on the values of the form. -/
theorem exists_topPairing_of_hasTateForm (h : HasTateForm A Kb p) :
    ∃ e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p),
      ∀ x, (∀ y, e.bil x y = 0) → x = 0 := by
  obtain ⟨e, he, hnd⟩ := h
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  obtain ⟨ψ⟩ := PadicTateTwist.nonempty_linearEquiv p Kb
  let bil : TateModule p (A.Point Kb) →ₗ[ℤ_[p]] TateModule p (A.Point Kb) →ₗ[ℤ_[p]]
      PadicTateTwist p Kb := (LinearMap.flip e).compr₂ ψ.symm.toLinearMap
  have hbil (σ : Gal(Kb/K)) (x y : TateModule p (A.Point Kb)) :
      bil (TateModule.mapLinearMap (A.map σ.toAlgHom) x)
        (TateModule.mapLinearMap (A.map σ.toAlgHom) y) =
        PadicTateTwist.galoisRepresentation σ (bil x y) := by
    simp only [bil, LinearMap.compr₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, he,
      PadicTateTwist.galoisRepresentation_apply_eq_smul, ← map_smul, smul_eq_mul]
  refine ⟨⟨bil, TateModule.continuous_bilinear bil, fun σ x y ↦ hbil σ x y⟩,
    fun x hx ↦ hnd x fun y ↦ ψ.symm.injective ((hx y).trans (map_zero _).symm)⟩

end Pairing

end

end SectionConjecture.Standard
