import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.KummerIsotropyResidueP
import SectionConjecture.Standard.TateUnramified
import SectionConjecture.Standard.LocalTateH1Finite
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Poitou–Tate duality for `V_pA` in its self-annihilator form (statements)

The second part of item LD of the plan on #557 (#706), in the form posted on #706. The bound
`eq:pt` of the draft (`splitglobal.tex` l.358–376, #708) uses that the image of the global
cohomology `H¹(G_{L,S}, V_pA)` in `⊕_{w ∈ S} H¹(L_w, V_pA)` is its own annihilator, by
Poitou–Tate duality and rational Weil self-duality.

**Only the places over `p` matter, and no `G_{L,S}` is needed.** At a place `w ∤ p`,
`H¹(L_w, V_pA) = 0` by the local Euler characteristic, since `H⁰ = H² = 0` there. So every class of
`H¹(Gal(L̄/L), V_pA)` is rationally trivial at each `w ∤ p`, in particular unramified outside `p`
and the places of bad reduction, and `H¹(G_L, V_pA) = H¹(G_{L,S}, V_pA)`. The statements below are
over `Gal(L̄/L)`, and the sums run over the places over `p`.

**The places over `p`.** For a number field `L`, a finite family of nonarchimedean local fields
`L_i`, each an `L`-algebra and a `ℚ_p`-algebra, is the family of completions of `L` at the places
over `p`, each once, exactly when the canonical map `ℚ_p ⊗_ℚ L → ∏ᵢ L_i` is bijective
(`completionsMap`). The structure of nonarchimedean local field on each `L_i` is unique
(F. K. Schmidt), so nothing below depends on it. `ι i : L̄ → L̄_i` is any extension of `L → L_i`;
the localization of a class does not depend on its choice.

**The pairing** is a parameter, as in `Standard/TateDuality.lean`: a Galois-equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)` over `L`, nondegenerate for the second statement, and local pairings
`eL i` over the `L_i` that agree with `e` along the comparison maps.

## Statements

* `finsum_cycloInv_locCyclo_cup`: **isotropy.** For global classes `c, c'`, the local invariants of
  `c ∪ c'` at the places over `p` sum to zero, at every level `p^k`. This is reciprocity
  (Albert–Brauer–Hasse–Noether, NSW (8.1.17)) for the levels of the global class `c ∪ c'`, in the
  form `finsum_cycloInv_locCyclo_eq_zero` for classes that vanish at the finite places prime to `p`.
  They do (`locCyclo_cup_eq_zero_of_natCast_ne_zero`): there `c ∪ c'` is the local cup product of
  the localizations, `H¹(L_w, T_pA)` is finite (`finite_tateRep_H1_of_natCast_ne_zero`) and
  `H²(L_w, ℤ_p(1))` is torsion free (`eq_zero_of_nsmul_eq_zero_cycloRep`).
* `exists_locTate_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero`: **maximality, up to torsion.**
  A family of local classes orthogonal to all global classes has a nonzero multiple that is the
  localization of a global class.
* `cup_kummer_kummer`: **local isotropy of the Kummer image**, from its rational form
  `exists_nsmul_cup_kummer_kummer_eq_zero` and the torsion-freeness of `H²(G_L, ℤ_p(1))`.

When `p` splits completely in `K`, the completions over `p` are `ℚ_p` along the embeddings
`σ : K →+* ℚ_p` (`bijective_completionsMap_embQp`, proved), and isotropy against Kummer classes
of global points is `finsum_cycloInv_locCyclo_cup_globalKummer` (fact 2 of the comment on #650),
proved from `finsum_cycloInv_locCyclo_cup`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4 (Poitou–Tate) and I.6.15
  (orthogonality of Kummer images, for `finsum_cycloInv_locCyclo_cup_globalKummer`).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17) (the
  sum formula `0 → Br(k) → ⊕_v Br(k_v) → ℚ/ℤ → 0`) and Chapter VIII, §6 (the Poitou–Tate
  sequence).
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2 (continuous
  cohomology of `T_pA` as a limit).
-/

open TauCeti SAV CategoryTheory TensorProduct

namespace SectionConjecture.Standard

noncomputable section

/-! ### Local terms away from `p` -/

section Cyclotomic

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime]

/-- The levels of `ℤ_p(1)` in `(Lˢ)ˣ` are compatible: `ζ_{p^k} = ζ_{p^{k+a}}^{p^a}`. -/
theorem cycloToMu_comp_muToUnits (k a : ℕ) [NeZero ((p ^ k : ℕ) : L)]
    [NeZero ((p ^ (k + a) : ℕ) : L)] :
    cycloToMu L p k ≫ muToUnits L (p ^ k) =
      ((p ^ a : ℕ) : ℤ) • (cycloToMu L p (k + a) ≫ muToUnits L (p ^ (k + a))) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  have h := congrArg (fun z : Additive (AlgebraicClosure L)ˣ ↦ ((z.toMul : _) : AlgebraicClosure L))
    (TateModule.coe_proj_eq_pow_nsmul x k a)
  simp only [toMul_nsmul, Units.val_pow_eq_pow_val] at h
  change (((TateModule.proj k x : Additive (AlgebraicClosure L)ˣ).toMul : (AlgebraicClosure L)ˣ) :
    AlgebraicClosure L) = ((((Additive.toMul (α := (SeparableClosure L)ˣ)
      (((p ^ a : ℕ) : ℤ) • (muToUnits L (p ^ (k + a))).hom ((cycloToMu L p (k + a)).hom x))) :
        SeparableClosure L)) : AlgebraicClosure L)
  have hz (n : ℤ) (u : (TauCeti.ClassFieldTheory.unitsRep L).V) :
      ((Additive.toMul (α := (SeparableClosure L)ˣ) (n • u) : SeparableClosure L)) =
        (Additive.toMul (α := (SeparableClosure L)ˣ) u : SeparableClosure L) ^ n :=
    (congrArg Units.val (toMul_zsmul (α := (SeparableClosure L)ˣ) n u)).trans
      (Units.val_zpow_eq_zpow_val _ n)
  rw [hz, zpow_natCast, SubmonoidClass.coe_pow]
  exact h

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

/-- The invariants of a `ℤ_p(1)`-class at the levels `p^k` and `p^{k+a}` are related by
multiplication by `p^a`. -/
theorem cycloInv_eq_pow_nsmul (x : continuousCohomology 2 (cycloRep L p)) (k a : ℕ) :
    cycloInv L p k x = p ^ a • cycloInv L p (k + a) x := by
  have (j : ℕ) : NeZero ((p ^ j : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero j (Fact.out : p.Prime).ne_zero)⟩
  set x' := (ContCohomology.restrictScalarsIntEquiv (cycloRep L p) 2).symm x
  have key (j : ℕ) : cycloInv L p j x =
      brInv L (ContinuousCohomology.coeffMap (cycloToMu L p j ≫ muToUnits L (p ^ j)) 2 x') := by
    rw [ContinuousCohomology.coeffMap_comp]
    rfl
  have hs : ContinuousCohomology.coeffMap (((p ^ a : ℕ) : ℤ) •
      (cycloToMu L p (k + a) ≫ muToUnits L (p ^ (k + a)))) 2 = ((p ^ a : ℕ) : ℤ) •
        ContinuousCohomology.coeffMap (cycloToMu L p (k + a) ≫ muToUnits L (p ^ (k + a))) 2 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ _ 2).map_smul _ _
  rw [key, key, cycloToMu_comp_muToUnits L p k a, hs]
  change brInv L (((p ^ a : ℕ) : ℤ) • _) = _
  rw [natCast_zsmul]
  exact map_nsmul (AddMonoidHom.mk' (brInv L) (brInv_add L)) _ _

/-- **`H²(G_L, ℤ_p(1))` is torsion free**, for a nonarchimedean local field `L` of characteristic
zero: the invariants detect classes (`eq_zero_of_forall_cycloInv_eq_zero`), and the invariant at
level `p^k` of a class killed by `m` is `p^m` times the invariant at level `p^{k+m}`, which is
killed by `m` and by `p^{k+m}`, hence by `p^m`. -/
theorem eq_zero_of_nsmul_eq_zero_cycloRep (x : continuousCohomology 2 (cycloRep L p)) {m : ℕ}
    (hm : m ≠ 0) (hx : m • x = 0) : x = 0 := by
  refine eq_zero_of_forall_cycloInv_eq_zero x fun k ↦ ?_
  have hp := (Fact.out : p.Prime)
  set t := cycloInv L p (k + m) x
  have hmt : m • t = 0 := by rw [← map_nsmul, hx, map_zero]
  have hpt : p ^ (k + m) • t = 0 := by
    have : NeZero ((p ^ (k + m) : ℕ) : L) :=
      ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)⟩
    exact nsmul_inv _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hpt)
  have hjm : j ≤ m := by
    by_contra h
    have h1 : p ^ m ∣ m := (pow_dvd_pow p (not_le.1 h).le).trans
      (hj ▸ addOrderOf_dvd_of_nsmul_eq_zero hmt)
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1).not_gt (Nat.lt_pow_self hp.one_lt)
  rw [cycloInv_eq_pow_nsmul L p x k m]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hj ▸ pow_dvd_pow p hjm)

end Cyclotomic

section Comparison

variable {K : Type} [Field K] [CharZero K] {A : AbVar K} {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra K F]

omit [CharZero K] [IsAlgClosure K Kb] [Fact p.Prime] in
/-- The comparison `T_pA(K̄) → T_pA(F̄)` is levelwise injective, since `A(K̄) → A(F̄)` is. -/
theorem injective_levelMap_tateComparison (ι : Kb →ₐ[K] AlgebraicClosure F) (n : ℕ) :
    Function.Injective (TateModule.levelMap (p := p) (A.map ι) n) :=
  fun _ _ h ↦ Subtype.ext (A.map_injective ι (congrArg Subtype.val h))

/-- **`T_pA` does not change from `K̄` to `F̄`**: the comparison `T_pA(K̄) → T_pA(F̄)` is bijective,
because torsion points of `A` over `F̄` descend to the algebraically closed field `K̄`
(`SAV.PowAPI.desc`). -/
theorem bijective_tateComparison (ι : Kb →ₐ[K] AlgebraicClosure F) :
    Function.Bijective (tateComparison (A := A) (p := p) ι).hom := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  refine ⟨fun x y he ↦ TateModule.ext fun n ↦ injective_levelMap_tateComparison ι n ?_, fun x ↦ ?_⟩
  · exact Subtype.ext (congrArg (fun z : tateRep A F p ↦
      ((TateModule.proj n (z : TateModule p (A.Point (AlgebraicClosure F))) :
        A.Point (AlgebraicClosure F)))) he)
  · have hex (n : ℕ) : ∃ y : TateModuleLevel p (A.Point Kb) n,
        A.map ι y.val =
          (TateModule.proj n (x : TateModule p (A.Point (AlgebraicClosure F)))).val := by
      obtain ⟨y, hy, hy'⟩ := PowAPI.desc A (pow_pos (Fact.out : p.Prime).pos n) ι
        (TateModule.proj n (x : TateModule p (A.Point (AlgebraicClosure F)))).val
        (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n _).property)
      exact ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩, hy'⟩
    choose y hy using hex
    have hyc (n : ℕ) : tateModuleTransition p (A.Point Kb) n (y (n + 1)) = y n := by
      apply Subtype.ext
      apply A.map_injective ι
      change A.map ι (p • (y (n + 1)).val) = A.map ι (y n).val
      rw [map_nsmul, hy (n + 1), hy n]
      exact congrArg Subtype.val (TateModule.proj_succ _ n)
    exact ⟨TateModule.mk y hyc, TateModule.ext fun n ↦ Subtype.ext (hy n)⟩

/-- **An equivariant pairing over `K` extends along `ι : K̄ → F̄`**: there is a pairing
`T_pA(F̄) × T_pA(F̄) → ℤ_p(1)` over `F` that agrees with `e` along the comparison maps. It is `e`
transported along the bijection `T_pA(K̄) → T_pA(F̄)` (`bijective_tateComparison`). -/
theorem exists_topPairing_comparison (ι : Kb →ₐ[K] AlgebraicClosure F)
    (e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p)) :
    ∃ eF : TopPairing (tateRep A F p) (tateRep A F p) (cycloRep F p),
      ∀ x y, eF.bil ((tateComparison ι).hom x) ((tateComparison ι).hom y) =
        (cycloComparison ι).hom (e.bil x y) := by
  set T := tateComparison (A := A) (p := p) ι
  set C := cycloComparison (K := K) (Kb := Kb) (p := p) ι
  let E : (globalTateRep A Kb p).V ≃ₗ[ℤ_[p]] (tateRep A F p).V :=
    LinearEquiv.ofBijective (T.hom : (globalTateRep A Kb p).V →ₗ[ℤ_[p]] (tateRep A F p).V)
      (bijective_tateComparison ι)
  have hE (x : (globalTateRep A Kb p).V) : E.symm (T.hom x) = x := E.symm_apply_apply x
  have hE' (u : (tateRep A F p).V) : T.hom (E.symm u) = u := E.apply_symm_apply u
  have hcont : Continuous E.symm := by
    refine TateModule.continuous_iff.2 fun n ↦ ?_
    refine IsLocallyConstant.desc _ (TateModule.levelMap (A.map ι) n) ?_
      (injective_levelMap_tateComparison ι n)
    have h (u : (tateRep A F p).V) : TateModule.levelMap (p := p) (A.map ι) n
        (TateModule.proj n (E.symm u)) = TateModule.proj n u :=
      Subtype.ext (congrArg (fun z : tateRep A F p ↦
        ((TateModule.proj n (z : TateModule p (A.Point (AlgebraicClosure F))) :
          A.Point (AlgebraicClosure F)))) (hE' u))
    simp only [Function.comp_def, h]
    exact TateModule.isLocallyConstant_proj n
  have hρ (σ : Field.absoluteGaloisGroup F) (u : (tateRep A F p).V) :
      E.symm ((tateRep A F p).ρ σ u) = (globalTateRep A Kb p).ρ (decompHom ι σ) (E.symm u) := by
    conv_lhs => rw [← hE' u]
    rw [← ContIntertwiningMap.isIntertwining T.hom σ (E.symm u)]
    exact hE _
  refine ⟨{ bil := (e.bil.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap).compr₂
              (C.hom : (globalCycloRep K Kb p).V →ₗ[ℤ_[p]] (cycloRep F p).V)
            cont := (map_continuous C.hom).comp (e.cont.comp
              ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)))
            equivariant := fun σ u v ↦ ?_ }, fun x y ↦ ?_⟩
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hρ]
    rw [e.equivariant]
    exact ContIntertwiningMap.isIntertwining C.hom σ _
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hE]
    rfl

end Comparison

section Local

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (F : Type) [Field F] [Algebra k F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  (p : ℕ) [Fact p.Prime]

open scoped ValuativeRel in
/-- **Standard result.** For an abelian variety `A` over `k` and a nonarchimedean local field
`F ⊇ k` of characteristic zero whose residue characteristic is not `p`, `H¹(G_F, T_pA)` is
finite. By local Tate duality and Tate's local Euler characteristic formula for modules of order
prime to the residue characteristic, `#H¹(G_F, A[p^n]) = #A(F)[p^n] · #A^∨(F)[p^n]` (Milne,
*Arithmetic Duality Theorems*, 2nd ed., I.2.3 and I.2.8; Serre, *Galois Cohomology*, II.5.7,
Theorem 5), which is bounded in `n` because `A(F)` and `A^∨(F)` have finite `p`-power torsion
(A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of Math. 62 (1955)). Since the
`H⁰(G_F, A[p^n])` are finite, `H¹(G_F, T_pA) = lim H¹(G_F, A[p^n])` (J. Tate, *Relations between
K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2, Proposition 2.2), a limit of groups of
bounded order. No Lean proof: Mathlib, TauCeti and openai/math have no local Tate duality and no
local cohomology of abelian varieties; `finite_tateRep_H1` (`Standard/TateDuality.lean`) is only
finite generation. -/
theorem finite_tateRep_H1_of_natCast_ne_zero (hp : ((p : ℕ) : 𝓀[F]) ≠ 0) :
    Finite (continuousCohomology 1 (tateRep A F p)) := by
  obtain ⟨B, hB⟩ := TateLevels.exists_card_H1_le A F p hp
  exact TateLevels.finite_tateRep_H1_of_forall_card_le A F p
    (fun n ↦ TateLevels.finite_H1 A F p n) B hB

end Local

/-! ### Isotropy of the Kummer image -/

section KummerIsotropy

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  {p : ℕ} [Fact p.Prime]

/-- **Standard result.** The Kummer image is isotropic up to torsion: for every equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, the cup product of two local Kummer classes is torsion in
`H²(G_L, ℤ_p(1))`. If the residue characteristic `ℓ` of `L` is not `p`, the Kummer classes are
already torsion: `A(L)` is a finite group times `ℤ_ℓ^{g [L : ℚ_ℓ]}` (A. Mattuck, Ann. of Math. 62
(1955)), and `H¹(G_L, T_pA)` is finitely generated over `ℤ_p`. If `ℓ = p`, write `V = T_pA ⊗ ℚ_p`;
then `H²(G_L, ℤ_p(1)) ⊗ ℚ_p = H²(G_L, ℚ_p(1))` (J. Tate, *Relations between K₂ and Galois
cohomology*, Invent. Math. 36 (1976), §2). The Kummer image spans `H¹_f(G_L, V)` (S. Bloch and
K. Kato, *L-functions and Tamagawa numbers of motives*, Example 3.11). The pairing `e` is a
`G_L`-map `V → V^*(1)`, which carries `H¹_f(V)` into `H¹_f(V^*(1))` since `H¹_f` is functorial,
and the cup product `H¹_f(V) × H¹_f(V^*(1)) → H²(G_L, ℚ_p(1))` vanishes (Bloch–Kato, Proposition
3.8). Searched Mathlib, TauCeti and openai/math (`H¹_f`, Bloch–Kato, `PadicTateTwist`): none has
`H¹_f`, local Tate duality or the local cohomology of abelian varieties.

Proof: from `finite_tateRep_H1_of_natCast_ne_zero` and
`exists_nsmul_cup_kummer_kummer_eq_zero_of_natCast_eq_zero`. -/
theorem exists_nsmul_cup_kummer_kummer_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p)) (P Q : A.Point L) :
    ∃ m : ℕ, m ≠ 0 ∧ m • e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  open scoped ValuativeRel in
  by_cases hp : ((p : ℕ) : 𝓀[L]) = 0
  · exact exists_nsmul_cup_kummer_kummer_eq_zero_of_natCast_eq_zero hp e P Q
  -- residue characteristic prime to `p`: `H¹(G_L, T_pA)` is finite, so `κ(P)` is torsion
  have := finite_tateRep_H1_of_natCast_ne_zero A L p hp
  refine ⟨addOrderOf (kummer A L p P), (isOfFinAddOrder_of_finite _).addOrderOf_pos.ne', ?_⟩
  rw [← LinearMap.smul_apply, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero,
    LinearMap.zero_apply]

/-- **Standard result.** The Kummer image is isotropic: the cup product of two local Kummer classes
vanishes, for every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`. Rationally, the Kummer image is
`H¹_f` (Bloch–Kato, Example 3.11), `e` maps `H¹_f(V)` into `H¹_f(V^*(1))`, and these are orthogonal
(Bloch–Kato, Proposition 3.8): `exists_nsmul_cup_kummer_kummer_eq_zero`. And `H²(G_L, ℤ_p(1))` is
torsion free (`eq_zero_of_nsmul_eq_zero_cycloRep`). -/
theorem cup_kummer_kummer (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_cup_kummer_kummer_eq_zero e P Q
  exact eq_zero_of_nsmul_eq_zero_cycloRep L p _ hm h

end KummerIsotropy

section Vanishing

variable {K : Type} [Field K] [CharZero K] {A : AbVar K} {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra K F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

open scoped ValuativeRel in
/-- **At a place prime to `p`, the cup product of two global classes vanishes.** For a
nonarchimedean local field `F` over `K` of characteristic zero and residue characteristic `≠ p`,
`ι : K̄ → F̄` over `K`, an equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over `K` and
`c, c' ∈ H¹(Gal(K̄/K), T_pA)`, the localization of `c ∪ c'` is zero: it is the local cup product
of the localizations (`TopPairing.cup_map`, for the extended pairing
`exists_topPairing_comparison`), `H¹(G_F, T_pA)` is finite
(`finite_tateRep_H1_of_natCast_ne_zero`), and `H²(G_F, ℤ_p(1))` is torsion free
(`eq_zero_of_nsmul_eq_zero_cycloRep`). -/
theorem locCyclo_cup_eq_zero_of_natCast_ne_zero (hp : ((p : ℕ) : 𝓀[F]) ≠ 0)
    (ι : Kb →ₐ[K] AlgebraicClosure F)
    (e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p))
    (c c' : continuousCohomology 1 (globalTateRep A Kb p)) :
    locCyclo ι 2 (e.cup 1 1 c c') = 0 := by
  obtain ⟨eF, heF⟩ := exists_topPairing_comparison ι e
  have hcup : locCyclo ι 2 (e.cup 1 1 c c') =
      eF.cup 1 1 (locTate ι 1 c) (locTate ι 1 c') :=
    e.cup_map eF (decompHom ι) (tateComparison ι) (tateComparison ι) (cycloComparison ι)
      (fun x y ↦ (heF x y).symm) 1 1 c c'
  have := finite_tateRep_H1_of_natCast_ne_zero A F p hp
  have hfin := isOfFinAddOrder_of_finite (locTate ι 1 c)
  refine eq_zero_of_nsmul_eq_zero_cycloRep F p _ hfin.addOrderOf_pos.ne' ?_
  rw [hcup, ← LinearMap.smul_apply, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero,
    LinearMap.zero_apply]

end Vanishing

section General

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] {I : Type} (Lw : I → Type)
  [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)] [∀ i, Algebra L (Lw i)]
  [∀ i, Algebra ℚ_[p] (Lw i)] [CharZero L]

/-- The canonical map `ℚ_p ⊗_ℚ L → ∏ᵢ L_i`. It is bijective exactly when the `L_i` are the
completions of `L` at the places over `p`, each once. -/
def completionsMap : ℚ_[p] ⊗[ℚ] L →ₐ[ℚ] (∀ i, Lw i) :=
  AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw i)).toRatAlgHom
    (algebraMap L (Lw i)).toRatAlgHom

variable {p L Lw} [NumberField L] [Finite I] [∀ i, ValuativeRel (Lw i)]
  [∀ i, TopologicalSpace (Lw i)] [∀ i, IsNonarchimedeanLocalField (Lw i)]
  (A : AbVar L) {Lb : Type} [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

open scoped ValuativeRel in
/-- **Standard result.** Reciprocity for `ℤ_p(1)`-classes that vanish away from `p`. Let the `L_i`
be the completions of `L` at the places over `p` (`completionsMap` bijective), and `ι i : L̄ → L̄_i`
extend `L → L_i`. If a class `y ∈ H²(Gal(L̄/L), ℤ_p(1))` localizes to zero in every
nonarchimedean local field `F` over `L` of characteristic zero and residue characteristic `≠ p`,
along every `L̄ → F̄` over `L`, then the invariants of its localizations at the places over `p` sum
to zero, at every level `p^k`.

This is the sum formula of Albert–Brauer–Hasse–Noether for the image `y_k` of `y` in
`H²(Gal(L̄/L), μ_{p^k}) = Br(L)[p^k]`: by the exact sequence `0 → Br(L) → ⊕_v Br(L_v) → ℚ/ℤ → 0`
(Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17)), the local invariants
of `y_k` at all places `v` of `L` sum to zero. The completions at the finite places `w ∤ p` are
among the `F`, so `inv_w(y_k) = 0` there. At a real place `y_k` comes from
`H²(Gal(ℂ/ℝ), ℤ_p(1)) = ℤ_p(1)^{c = 1} / (1 + c) = 0`, as complex conjugation acts on `ℤ_p(1)` by
`-1`, and `Br(ℂ) = 0`. What remains is the sum over the places over `p`. No Lean proof: Mathlib,
TauCeti and openai/math have no Brauer group of a number field and no reciprocity sum, and the
`ClassFieldTheory` dependency states global class field theory through Artin maps only. -/
theorem finsum_cycloInv_locCyclo_eq_zero (hL : Function.Bijective (completionsMap p L Lw))
    (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i)) (y : continuousCohomology 2 (globalCycloRep L Lb p))
    (hy : ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F], ((p : ℕ) : 𝓀[F]) ≠ 0 →
        ∀ ι' : Lb →ₐ[L] AlgebraicClosure F, locCyclo ι' 2 y = 0) (k : ℕ) :
    ∑ᶠ i, cycloInv (Lw i) p k (locCyclo (ι i) 2 y) = 0 := by
  sorry

/-- **Standard result.** Isotropy of the global image (reciprocity). Let the `L_i` be the
completions of `L` at the places over `p` (`completionsMap` bijective), and `ι i : L̄ → L̄_i` extend
`L → L_i`. For every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` over `L` and all
`c, c' ∈ H¹(Gal(L̄/L), T_pA)`, the local invariants of `c ∪ c'` at the places over `p` sum to zero,
at every level `p^k`.

This is the sum formula of Albert–Brauer–Hasse–Noether for the levels of the global class
`c ∪ c' ∈ H²(Gal(L̄/L), ℤ_p(1))`: the exact sequence `0 → Br(L) → ⊕_w Br(L_w) → ℚ/ℤ → 0`
(Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, (8.1.17)). At a finite place
`w ∤ p`, `H¹(L_w, T_pA)` is finite and `H²(L_w, ℤ_p(1)) ≅ ℤ_p` is torsion free, and at the infinite
places `H²(L_w, ℤ_p(1)) = 0`, so the other places contribute nothing. No Lean proof: Mathlib,
TauCeti and openai/math have no Brauer reciprocity sum and no Poitou–Tate duality. -/
theorem finsum_cycloInv_locCyclo_cup (hL : Function.Bijective (completionsMap p L Lw))
    (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i))
    (e : TopPairing (globalTateRep A Lb p) (globalTateRep A Lb p) (globalCycloRep L Lb p))
    (c c' : continuousCohomology 1 (globalTateRep A Lb p)) (k : ℕ) :
    ∑ᶠ i, cycloInv (Lw i) p k (locCyclo (ι i) 2 (e.cup 1 1 c c')) = 0 :=
  finsum_cycloInv_locCyclo_eq_zero hL ι _
    (fun _ _ _ _ _ _ _ hp ι' ↦ locCyclo_cup_eq_zero_of_natCast_ne_zero hp ι' e c c') k

/-- **Standard result.** Poitou–Tate duality for `p`-adic representations, at the places over `p`
and up to torsion. Let `T` and `T'` be finite free `ℤ_p`-modules with their `p`-adic topology and
continuous actions of `Gal(L̄/L)` unramified outside a finite set `S` of rational primes, and
`b : T × T' → ℤ_p(1)` an equivariant pairing that is perfect after `⊗ ℚ_p` (nondegenerate on the
left, with `rank T = rank T'`). Let the `L_i` be the completions of `L` at the places over `p`
(`completionsMap` bijective), `ι i : L̄ → L̄_i` extend `L → L_i`, the `T_i`, `T'_i` be `T` and `T'`
as representations of `G_{L_i}` (through comparison isomorphisms `φ i`, `φ' i` along the
decomposition map of `ι i`), and `bL i` the local pairings that agree with `b`. If a family `x` of
local classes in `H¹(G_{L_i}, T_i)` is orthogonal, at every level `p^k`, to the localizations of
all global classes of `T'`, then a nonzero multiple of `x` is the localization of a global class.

This is exactness of the Poitou–Tate sequence
`H¹(G_{L,S'}, V) → ⊕_{w ∈ S'} H¹(L_w, V) → H¹(G_{L,S'}, V^*(1))^*` at the middle term, for
`V = T ⊗ ℚ_p` and `S' = S ∪ {p}`, applied to `x` extended by zero to the places of `S'` not over
`p`. For finite modules it is Tate's nine-term sequence (J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., I.4.10(b); Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed.,
VIII §6). For `T` it follows by passing to the limit over `T/p^n`, which is exact on these compact
groups, and then tensoring with `ℚ_p`: `H¹(G_{L,S'}, T)` and `H²(G_{L,S'}, T')` are finitely
generated over `ℤ_p` (J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36
(1976), §2), so the Pontryagin dual of `H¹(G_{L,S'}, T' ⊗ ℚ_p/ℤ_p)`, tensored with `ℚ_p`, is the
linear dual of `H¹(G_{L,S'}, V')` (compare `splitglobal.tex` l.362–371). Since `b` identifies
`V'` with `V^*(1)`, orthogonality to the global classes of `T'` is orthogonality to the image of
`H¹(G_{L,S'}, V^*(1))`. Inflation from `G_{L,S'}` to `Gal(L̄/L)` changes neither hypothesis nor
conclusion. No Lean proof: Mathlib, TauCeti and openai/math have no Poitou–Tate duality. -/
theorem exists_loc_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero (S : Finset ℕ)
    (hL : Function.Bijective (completionsMap p L Lw)) (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i))
    (T T' : TopRep.{0} ℤ_[p] Gal(Lb/L)) [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    [CompactSpace T] [T2Space T] [Module.Free ℤ_[p] T'] [Module.Finite ℤ_[p] T']
    [CompactSpace T'] [T2Space T']
    (hT : ∀ σ ∈ PartI.ramKernel L Lb (S : Set ℕ), ∀ t, T.ρ σ t = t)
    (hT' : ∀ σ ∈ PartI.ramKernel L Lb (S : Set ℕ), ∀ t, T'.ρ σ t = t)
    (b : TopPairing T T' (globalCycloRep L Lb p)) (hb : ∀ x, (∀ y, b.bil x y = 0) → x = 0)
    (hrank : Module.finrank ℤ_[p] T = Module.finrank ℤ_[p] T')
    (Ti Ti' : ∀ i, TopRep.{0} ℤ_[p] (Field.absoluteGaloisGroup (Lw i)))
    [∀ i, T2Space (Ti i)] [∀ i, T2Space (Ti' i)]
    (φ : ∀ i, TopRep.res (decompHom (ι i) : Field.absoluteGaloisGroup (Lw i) →* Gal(Lb/L)) T ⟶
      Ti i)
    (φ' : ∀ i, TopRep.res (decompHom (ι i) : Field.absoluteGaloisGroup (Lw i) →* Gal(Lb/L)) T' ⟶
      Ti' i)
    (hφ : ∀ i, Function.Bijective (φ i).hom) (hφ' : ∀ i, Function.Bijective (φ' i).hom)
    (bL : ∀ i, TopPairing (Ti i) (Ti' i) (cycloRep (Lw i) p))
    (hbL : ∀ i x y, (bL i).bil ((φ i).hom x) ((φ' i).hom y) =
      (cycloComparison (ι i)).hom (b.bil x y))
    (x : ∀ i, continuousCohomology 1 (Ti i))
    (hx : ∀ (c : continuousCohomology 1 T') (k : ℕ), ∑ᶠ i, cycloInv (Lw i) p k
      ((bL i).cup 1 1 (x i) (ContinuousCohomology.map (decompHom (ι i)) (φ' i) 1 c)) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ c : continuousCohomology 1 T,
      ∀ i, ContinuousCohomology.map (decompHom (ι i)) (φ i) 1 c = m • x i := by
  sorry

/-- **Standard result.** The global image is its own annihilator, up to torsion (Poitou–Tate duality
with rational Weil self-duality; `splitglobal.tex` l.358–361). Let the `L_i` be the completions of
`L` at the places over `p` (`completionsMap` bijective), `ι i : L̄ → L̄_i` extend `L → L_i`, `e` a
nondegenerate equivariant pairing `T_pA × T_pA → ℤ_p(1)` over `L`, and `eL i` local pairings that
agree with `e` along the comparison maps. If a family `x` of local classes in `H¹(G_{L_i}, T_pA)` is
orthogonal to the localizations of all global classes, then a nonzero multiple of `x` is the
localization of a global class.

Rationally: by Poitou–Tate, the image of `H¹(G_{L,S}, V)` in `⊕_{w ∈ S} H¹(L_w, V)` is the exact
annihilator of the image of `H¹(G_{L,S}, V^*(1))` (Milne, *Arithmetic Duality Theorems*, I.4.10;
Neukirch–Schmidt–Wingberg, VIII §6), and `e` identifies `V` with `V^*(1)`. The places `w ∤ p`
drop out because `H¹(L_w, V) = 0`, and `H¹(G_{L,S}, V) = H¹(G_L, V)`. No Lean proof: Mathlib,
TauCeti and openai/math have no Poitou–Tate duality. -/
theorem exists_locTate_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero
    (hL : Function.Bijective (completionsMap p L Lw)) (ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (Lw i))
    (e : TopPairing (globalTateRep A Lb p) (globalTateRep A Lb p) (globalCycloRep L Lb p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0)
    (eL : ∀ i, TopPairing (tateRep A (Lw i) p) (tateRep A (Lw i) p) (cycloRep (Lw i) p))
    (heL : ∀ i x y, (eL i).bil ((tateComparison (ι i)).hom x) ((tateComparison (ι i)).hom y) =
      (cycloComparison (ι i)).hom (e.bil x y))
    (x : ∀ i, continuousCohomology 1 (tateRep A (Lw i) p))
    (hx : ∀ (c : continuousCohomology 1 (globalTateRep A Lb p)) (k : ℕ),
      ∑ᶠ i, cycloInv (Lw i) p k ((eL i).cup 1 1 (x i) (locTate (ι i) 1 c)) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ c : continuousCohomology 1 (globalTateRep A Lb p),
      ∀ i, locTate (ι i) 1 c = m • x i := by
  have : IsAlgClosed Lb := IsAlgClosure.isAlgClosed L
  obtain ⟨S, hS⟩ := exists_finset_ramKernel_acts_trivially_globalTateRep A Lb p
  obtain ⟨r, hr⟩ := AV.tate_card A Lb p
  have : ∀ n, Finite (TateModuleLevel p (A.Point Lb) n) := fun n ↦
    Nat.finite_of_card_ne_zero (by
      rw [hr n]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have : Module.Free ℤ_[p] (globalTateRep A Lb p) := TateModule.free_of_natCard hr
  have : Module.Finite ℤ_[p] (globalTateRep A Lb p) := TateModule.finite_of_natCard hr
  have : CompactSpace (globalTateRep A Lb p) :=
    inferInstanceAs (CompactSpace (TateModule p (A.Point Lb)))
  have : T2Space (globalTateRep A Lb p) := inferInstanceAs (T2Space (TateModule p (A.Point Lb)))
  have : ∀ i, T2Space (tateRep A (Lw i) p) := fun i ↦
    inferInstanceAs (T2Space (TateModule p (A.Point (AlgebraicClosure (Lw i)))))
  exact exists_loc_eq_nsmul_of_forall_finsum_cycloInv_cup_eq_zero S hL ι _ _ hS hS e he rfl
    (fun i ↦ tateRep A (Lw i) p) (fun i ↦ tateRep A (Lw i) p) (fun i ↦ tateComparison (ι i))
    (fun i ↦ tateComparison (ι i)) (fun i ↦ bijective_tateComparison (ι i))
    (fun i ↦ bijective_tateComparison (ι i)) eL heL x hx

end General

/-! ### The case where `p` splits completely -/

section Split

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

instance (σ : K →+* ℚ_[p]) : Algebra ℚ_[p] (EmbQp p σ) := inferInstanceAs (Algebra ℚ_[p] ℚ_[p])

variable (p) in
/-- **When `p` splits completely in `K`, the completions over `p` are the `ℚ_p` along the
embeddings `σ : K →+* ℚ_p`**: the canonical map `ℚ_p ⊗_ℚ K → ∏_σ ℚ_p` is bijective. It is
`ℚ_p`-linear and onto by Dedekind's independence of the characters `σ`, and both sides have
dimension `[K : ℚ]` over `ℚ_p`. -/
theorem bijective_completionsMap_embQp (hsplit : Nat.card (K →+* ℚ_[p]) = Module.finrank ℚ K) :
    Function.Bijective (completionsMap p K (EmbQp p : (K →+* ℚ_[p]) → Type)) := by
  classical
  let g : ℚ_[p] ⊗[ℚ] K →ₗ[ℚ_[p]] ((K →+* ℚ_[p]) → ℚ_[p]) :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℚ_[p] ((K →+* ℚ_[p]) → ℚ_[p]))
      (AlgHom.pi fun σ : K →+* ℚ_[p] ↦ σ.toRatAlgHom)).toLinearMap
  have hg (z : ℚ_[p] ⊗[ℚ] K) : g z = completionsMap p K (EmbQp p) z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]; rfl
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro φ hφ
    -- the values of `φ` on the standard basis are the coefficients of a vanishing combination of
    -- the characters `σ`
    have hgx (x : K) : g ((1 : ℚ_[p]) ⊗ₜ[ℚ] x) = fun σ ↦ σ x := by
      funext σ
      simp [g]
    have hc : ∀ x : K, ∑ σ : K →+* ℚ_[p], φ (Pi.single σ 1) * σ x = 0 := by
      intro x
      have h := LinearMap.congr_fun hφ ((1 : ℚ_[p]) ⊗ₜ[ℚ] x)
      rw [LinearMap.dualMap_apply, LinearMap.zero_apply, hgx,
        ← Finset.univ_sum_single (fun σ : K →+* ℚ_[p] ↦ σ x), map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show (Pi.single σ (σ x) : (K →+* ℚ_[p]) → ℚ_[p]) = σ x • Pi.single σ 1 from by
        ext τ
        by_cases h : τ = σ <;> simp [h], map_smul, smul_eq_mul, mul_comm]
    have hli := (linearIndependent_monoidHom K ℚ_[p]).comp
      (fun σ : K →+* ℚ_[p] ↦ (σ : K →* ℚ_[p])) fun σ τ h ↦ RingHom.ext fun x ↦
        DFunLike.congr_fun h x
    have h0 := Fintype.linearIndependent_iff.1 hli (fun σ ↦ φ (Pi.single σ 1))
      (funext fun x ↦ by simpa [Finset.sum_apply] using hc x)
    exact (Pi.basisFun ℚ_[p] (K →+* ℚ_[p])).ext fun σ ↦ by simpa using h0 σ
  have hdim : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℚ] K) =
      Module.finrank ℚ_[p] ((K →+* ℚ_[p]) → ℚ_[p]) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← hsplit,
      Nat.card_eq_fintype_card]
  have hbij : Function.Bijective g :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩
  exact (funext hg : ⇑g = _) ▸ hbij

variable (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] (p)

/-- **Reciprocity against Kummer classes of global points** (fact 2 of the comment on #650). Let
`p` split completely in `K`, so that the places over `p` are the embeddings `σ : K →+* ℚ_p`, with
completion `EmbQp p σ`, and let `ι σ : K̄ → ℚ̄_p` extend `σ`. For every equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, every `c ∈ H¹(Gal(K̄/K), T_pA)` and `Q ∈ A(K)`, the local invariants of
`c ∪ κ(Q)` at the places over `p` sum to zero, at every level `p^k`. This is the isotropy
`finsum_cycloInv_locCyclo_cup` for `c' = κ(Q)`, since the `EmbQp p σ` are the completions over `p`
(`bijective_completionsMap_embQp`); compare Milne, *Arithmetic Duality Theorems*, I.6.15. -/
theorem finsum_cycloInv_locCyclo_cup_globalKummer
    (hsplit : Nat.card (K →+* ℚ_[p]) = Module.finrank ℚ K)
    (e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p))
    (ι : ∀ σ : K →+* ℚ_[p], Kb →ₐ[K] AlgebraicClosure (EmbQp p σ))
    (c : continuousCohomology 1 (globalTateRep A Kb p)) (Q : A.Point K) (k : ℕ) :
    ∑ᶠ σ : K →+* ℚ_[p], cycloInv (EmbQp p σ) p k
      (locCyclo (ι σ) 2 (e.cup 1 1 c (globalKummer A Kb p Q))) = 0 :=
  finsum_cycloInv_locCyclo_cup A (bijective_completionsMap_embQp p hsplit) ι e c _ k

end Split

end

end SectionConjecture.Standard
