import SectionConjecture.Standard.ContinuousCohomologyLimit
import SectionConjecture.Standard.LocalInvariant
import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.FieldTheory.GaloisCohomology.Coefficients
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# The finite levels of `H²(G_L, ℤ_p(1))`

Let `L` be a nonarchimedean local field. The Kummer sequence `1 → μ_n → (Lˢ)ˣ → (Lˢ)ˣ → 1` and
Hilbert 90 identify `H²(G_L, μ_n)` with the `n`-torsion of the Brauer group, so the local invariant
`inv L n` is a bijection of `H²(G_L, μ_n)` onto the `n`-torsion of `ℚ/ℤ` (`inv_mu_injective`,
`exists_inv_mu_eq`). The argument is TauCeti's `h2KummerToUnits_range`, run over
`G_L = Field.absoluteGaloisGroup L` with the roots of unity of `AlgebraicClosure L` (`muRep`).

The `p`-th power maps `μ_{p^{m+1}} → μ_{p^m}` (`muTransition`) multiply the invariant by `p`
(`inv_coeffMap_muTransition`). For a representation `X` whose underlying space is `ℤ_p(1)`, with
`X → μ_{p^m}` the projections, every compatible family of invariants is attained by a class of
`H²(G_L, X)` (`exists_inv_coeffMap_eq`): this is the surjectivity of
`H²(G_L, ℤ_p(1)) → lim H²(G_L, μ_{p^m})` (`exists_map_eq_of_isInverseLimit`).

Finally `nonempty_linearEquiv_padicInt` is the algebra that turns such a family of invariants into
an isomorphism with `ℤ_p`: the compatible families in `ℚ/ℤ` form the Tate module of `ℚ/ℤ`, which
is free of rank one, and an additive bijection onto `ℤ_p` is `ℤ_p`-linear.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3 (`H²(G_L, μ_n) ≅ ℤ/n` by the invariant).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1).
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2.
-/

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology CategoryTheory

namespace SectionConjecture.Standard

noncomputable section

/-! ### Compatible families of invariants -/

section Algebra

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `p^n`-torsion of `ℚ/ℤ` has `p^n` elements. -/
theorem natCard_tateModuleLevel_addCircle (n : ℕ) :
    Nat.card (TateModuleLevel p (AddCircle (1 : ℚ)) n) = (p ^ n) ^ 1 := by
  have hn : 0 < p ^ n := pow_pos hp.out.pos n
  let T := AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((p ^ n : ℕ) : ℤ)
  have hset : (T : Set (AddCircle (1 : ℚ))) = {x | (p ^ n) • x = 0} := by
    ext x
    exact AddSubgroup.torsionBy.nsmul_iff
  have hfin : Finite T := by
    change Finite (T : Set (AddCircle (1 : ℚ)))
    rw [hset]
    exact (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype
  change Nat.card T = (p ^ n) ^ 1
  rw [pow_one]
  refine le_antisymm ?_ ?_
  · have h := AddCircle.card_torsion_le_of_isSMulRegular (1 : ℚ) (p ^ n) hn.ne'
      (IsSMulRegular.of_ne_zero (by exact_mod_cast hn.ne'))
    rw [← hset, Set.encard_le_coe_iff_finite_ncard_le] at h
    exact h.2
  · let a : AddCircle (1 : ℚ) := ((1 / (p ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ))
    have ha : addOrderOf a = p ^ n := AddCircle.addOrderOf_period_div hn
    have hle : AddSubgroup.zmultiples a ≤ T := by
      rw [AddSubgroup.zmultiples_le, AddSubgroup.torsionBy.nsmul_iff, ← ha]
      exact addOrderOf_nsmul_eq_zero a
    rw [← ha, ← Nat.card_zmultiples]
    exact AddSubgroup.card_le_of_le hle

/-- An element of `ℤ_p` divisible by every power of `p` is zero. -/
theorem eq_zero_of_forall_pow_dvd {y : ℤ_[p]} (h : ∀ k, (p : ℤ_[p]) ^ k ∣ y) : y = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact h k

/-- An additive map to `ℤ_p` from a `ℤ_p`-module is `ℤ_p`-linear: write `c = n + p^k d` with
`n ∈ ℕ`, so that the defect of linearity at `c` is divisible by `p^k` for every `k`. -/
theorem map_smul_of_addMonoidHom {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (f : M →+ ℤ_[p]) (c : ℤ_[p]) (x : M) : f (c • x) = c * f x := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_dvd fun k ↦ ?_
  set n := (PadicInt.toZModPow k c).val
  have hc : (p : ℤ_[p]) ^ k ∣ c - n := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨d, hd⟩ := hc
  rw [sub_eq_iff_eq_add] at hd
  refine ⟨f (d • x) - d * f x, ?_⟩
  rw [hd, add_smul, mul_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **A compatible family of invariants identifies a `ℤ_p`-module with `ℤ_p`.** Let `φ k` be
additive maps `M → ℚ/ℤ` with values killed by `p^k` and `φ k = p • φ (k + 1)`, which jointly detect
elements and attain every compatible family. Then `M ≅ ℤ_p`: the families form the Tate module of
`ℚ/ℤ`, free of rank one (TauCeti's `TateModule.nonempty_linearEquiv_of_natCard`), and an additive
bijection onto `ℤ_p` is `ℤ_p`-linear (`map_smul_of_addMonoidHom`). -/
theorem nonempty_linearEquiv_padicInt {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (φ : ℕ → M →+ AddCircle (1 : ℚ)) (htor : ∀ k x, p ^ k • φ k x = 0)
    (hs : ∀ k x, p • φ (k + 1) x = φ k x) (hinj : ∀ x, (∀ k, φ k x = 0) → x = 0)
    (hsurj : ∀ a : ℕ → AddCircle (1 : ℚ), (∀ k, p ^ k • a k = 0) →
      (∀ k, p • a (k + 1) = a k) → ∃ x, ∀ k, φ k x = a k) :
    Nonempty (M ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  let A := AddCircle (1 : ℚ)
  let lev (k : ℕ) : M →+ TateModuleLevel p A k :=
    { toFun x := ⟨φ k x, AddSubgroup.torsionBy.nsmul_iff.2 (htor k x)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ _ _) }
  let Φ₀ : M →+ TateModule p A := TateModule.lift lev fun k ↦ AddMonoidHom.ext fun x ↦
    Subtype.ext (by rw [AddMonoidHom.comp_apply, tateModuleTransition_apply]; exact hs k x)
  have hproj (k : ℕ) (x : M) : (TateModule.proj k (Φ₀ x) : A) = φ k x := rfl
  obtain ⟨e⟩ := TateModule.nonempty_linearEquiv_of_natCard (p := p) (A := A) (r := 1)
    natCard_tateModuleLevel_addCircle
  let g := e.trans (LinearEquiv.funUnique (Fin 1) ℤ_[p] ℤ_[p])
  let Φ : M →+ ℤ_[p] := g.toLinearMap.toAddMonoidHom.comp Φ₀
  have hΦ : Function.Bijective Φ := by
    refine g.bijective.comp ⟨fun x y hxy ↦ ?_, fun t ↦ ?_⟩
    · rw [← sub_eq_zero]
      refine hinj _ fun k ↦ ?_
      rw [map_sub, sub_eq_zero, ← hproj, ← hproj, hxy]
    · obtain ⟨x, hx⟩ := hsurj (fun k ↦ (TateModule.proj k t : A))
        (fun k ↦ by
          exact AddSubgroup.torsionBy.nsmul_iff.1 (TateModule.proj k t).property)
        (fun k ↦ by
          have h := congrArg Subtype.val (TateModule.proj_succ t k)
          rwa [tateModuleTransition_apply] at h)
      exact ⟨x, TateModule.ext fun k ↦ Subtype.ext ((hproj k x).trans (hx k))⟩
  exact ⟨LinearEquiv.ofBijective
    { toFun := Φ
      map_add' := map_add Φ
      map_smul' := map_smul_of_addMonoidHom Φ } hΦ⟩

end Algebra

/-! ### The Kummer sequence over `G_L` -/

section Kummer

attribute [local instance] TopRep.distribMulAction

variable (L : Type) [Field L] (n : ℕ)

instance : DiscreteTopology (muRep L n).V :=
  inferInstanceAs (DiscreteTopology (MuCoeff L n))

variable [NeZero (n : L)]

/-- The inclusion `μ_n ⊆ (Lˢ)ˣ` on elements. -/
theorem muToUnits_hom_apply (ζ : (muRep L n).V) :
    (muToUnits L n).hom ζ = (muToUnitsHom L n).toAdditive ζ :=
  rfl

/-- The inclusion `μ_n ⊆ (Lˢ)ˣ` is injective. -/
theorem muToUnits_injective : Function.Injective (muToUnits L n).hom := by
  intro a b h
  rw [muToUnits_hom_apply, muToUnits_hom_apply] at h
  have h' := congrArg (fun u : Additive (SeparableClosure L)ˣ ↦
    ((Additive.toMul u : (SeparableClosure L)ˣ) : SeparableClosure L).val) h
  exact Additive.toMul.injective (Subtype.ext (Units.ext h'))

/-- The inclusion `μ_n ⊆ (Lˢ)ˣ` is `G_L`-equivariant. -/
theorem muToUnits_smul (g : Field.absoluteGaloisGroup L) (ζ : (muRep L n).V) :
    (muToUnits L n).hom (g • ζ) = g • (muToUnits L n).hom ζ :=
  congr($((muToUnits L n).hom.isIntertwining' g) ζ)

/-- `G_L` acts continuously on `μ_n`, which embeds equivariantly in the discrete `(Lˢ)ˣ`. -/
instance : ContinuousSMul (Field.absoluteGaloisGroup L) (muRep L n).V :=
  ⟨continuous_of_injective_comp (muToUnits_injective L n) (by
    simp_rw [muToUnits_smul]
    exact continuous_fst.smul (continuous_of_discreteTopology.comp continuous_snd))⟩

/-- **The Kummer sequence** `1 → μ_n → (Lˢ)ˣ → (Lˢ)ˣ → 1` over `G_L`, with the roots of unity of
`AlgebraicClosure L`, for `n ≠ 0` in `L`. -/
def muKummer : DiscreteShortExact (Field.absoluteGaloisGroup L) (muRep L n).V (unitsRep L).V
    (unitsRep L).V where
  incl := (muToUnitsHom L n).toAdditive
  proj :=
    { toFun b := n • b
      map_zero' := smul_zero n
      map_add' a b := smul_add n a b }
  incl_equivariant := muToUnits_smul L n
  proj_equivariant g b := (map_nsmul ((unitsRep L).ρ g) n b).symm
  incl_injective := muToUnits_injective L n
  proj_surjective b := by
    obtain ⟨c, hc⟩ := unitsCoeffPow_surjective L n (NeZero.ne (n : L)).isUnit b
    exact ⟨c, (unitsCoeffPow_eq_nsmul L n c).symm.trans hc⟩
  exact := by
    intro b
    constructor
    · intro hb
      have hb' : unitsCoeffPow L n b = 0 := (unitsCoeffPow_eq_nsmul L n b).trans hb
      have h1 : (Additive.toMul b : (SeparableClosure L)ˣ) ^ n = 1 := congrArg Additive.toMul hb'
      let u : (AlgebraicClosure L)ˣ :=
        Units.map (algebraMap (SeparableClosure L) (AlgebraicClosure L) : _ →* _)
          (Additive.toMul b)
      have hu : u ∈ rootsOfUnity n (AlgebraicClosure L) := by
        rw [mem_rootsOfUnity, ← map_pow, h1, map_one]
      exact ⟨Additive.ofMul ⟨u, hu⟩, Additive.toMul.injective (Units.ext (Subtype.ext rfl))⟩
    · rintro ⟨ζ, rfl⟩
      refine (unitsCoeffPow_eq_nsmul L n _).symm.trans ?_
      let ξ : rootsOfUnity n (AlgebraicClosure L) := Additive.toMul (ζ : MuCoeff L n)
      have : ξ ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n _).mp ξ.2)
      change Additive.ofMul (muToUnitsHom L n ξ ^ n) = Additive.ofMul 1
      rw [← map_pow, this, map_one]

omit [NeZero (n : L)] in
/-- Hilbert 90 over `G_L`, transported from TauCeti's `Gal(Lˢ/L)`. -/
theorem subsingleton_H1_unitsRep : Subsingleton (H1 (Field.absoluteGaloisGroup L) (unitsRep L).V) :=
  (explicitMap1Equiv (AbsoluteGaloisGroup L) (UnitsCoeff L) (Field.absoluteGaloisGroup L)
      (unitsRep L).V (absoluteGaloisGroupRestrictEquiv L) (unitsCoeffEquivUnitsRep L)
      continuous_of_discreteTopology continuous_of_discreteTopology
      fun g x ↦ (unitsCoeffEquivUnitsRep_smul L g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).symm.injective.subsingleton

/-- The `n`-th power map acts on explicit `H²` as multiplication by `n`. -/
theorem explicitCoeff2_muKummer_proj (x : H2 (Field.absoluteGaloisGroup L) (unitsRep L).V) :
    explicitCoeff2 _ _ (muKummer L n).projDistribMulActionHom continuous_of_discreteTopology x =
      n • x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg _ (Subtype.ext (funext fun q => ?_))
    exact cocyclesMap2_apply _ _ _ _ _ _ _ _ c q.1 q.2

/-- The comparison with the explicit model carries the explicit inclusion `μ_n ⊆ (Lˢ)ˣ` to the
coefficient map of `muToUnits`. -/
theorem coeffMap_muToUnits_explicit (x : H2 (Field.absoluteGaloisGroup L) (muRep L n).V) :
    ContinuousCohomology.coeffMap (muToUnits L n) 2
        ((muRep L n).explicitH2AddEquivContinuousCohomologyOfDiscrete x) =
      (unitsRep L).explicitH2AddEquivContinuousCohomologyOfDiscrete
        (explicitCoeff2 _ _ (muKummer L n).inclDistribMulActionHom continuous_of_discreteTopology
          x) :=
  TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map (muRep L n) (unitsRep L)
    (ContinuousMonoidHom.id _) (muToUnits L n) (muToUnitsHom L n).toAdditive (fun _ ↦ rfl)
    (fun g ζ ↦ muToUnits_smul L n g ζ) x

/-- `H²(G_L, μ_n) → H²(G_L, (Lˢ)ˣ)` is injective, by Hilbert 90. -/
theorem coeffMap_muToUnits_injective :
    Function.Injective (ContinuousCohomology.coeffMap (muToUnits L n) 2) := by
  have := subsingleton_H1_unitsRep L
  have hinj : Function.Injective (explicitCoeff2 _ _ (muKummer L n).inclDistribMulActionHom
      continuous_of_discreteTopology) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    have hz' : z ∈ (muKummer L n).explicitDelta1.range := by
      rw [(muKummer L n).explicitLongExact_H2A]
      exact hz
    obtain ⟨w, rfl⟩ := hz'
    rw [Subsingleton.elim w 0, map_zero]
  intro y y' h
  obtain ⟨x, rfl⟩ := (muRep L n).explicitH2AddEquivContinuousCohomologyOfDiscrete.surjective y
  obtain ⟨x', rfl⟩ := (muRep L n).explicitH2AddEquivContinuousCohomologyOfDiscrete.surjective y'
  rw [coeffMap_muToUnits_explicit, coeffMap_muToUnits_explicit] at h
  rw [hinj ((unitsRep L).explicitH2AddEquivContinuousCohomologyOfDiscrete.injective h)]

/-- The image of `H²(G_L, μ_n)` in the Brauer group contains its `n`-torsion. -/
theorem exists_coeffMap_muToUnits_eq (b : Br L) (hb : n • b = 0) :
    ∃ y, ContinuousCohomology.coeffMap (muToUnits L n) 2 y = b := by
  obtain ⟨x, rfl⟩ := (unitsRep L).explicitH2AddEquivContinuousCohomologyOfDiscrete.surjective b
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at hb
  have hx : x ∈ (explicitCoeff2 _ _ (muKummer L n).projDistribMulActionHom
      continuous_of_discreteTopology).ker := by
    rw [AddMonoidHom.mem_ker, explicitCoeff2_muKummer_proj]
    exact hb
  rw [← (muKummer L n).explicitLongExact_H2B] at hx
  obtain ⟨z, rfl⟩ := hx
  exact ⟨_, coeffMap_muToUnits_explicit L n z⟩

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The local invariant is injective on `H²(G_L, μ_n)`. -/
theorem inv_mu_injective : Function.Injective (inv L n) :=
  (brInv_bijective L).injective.comp (coeffMap_muToUnits_injective L n)

/-- The local invariant maps `H²(G_L, μ_n)` onto the `n`-torsion of `ℚ/ℤ`. -/
theorem exists_inv_mu_eq (a : AddCircle (1 : ℚ)) (ha : n • a = 0) : ∃ y, inv L n y = a := by
  obtain ⟨b, rfl⟩ := (brInv_bijective L).surjective a
  let B := AddMonoidHom.mk' (brInv L) (brInv_add L)
  have hb : n • b = 0 := (brInv_bijective L).injective (by
    change B (n • b) = B 0
    rw [map_nsmul, map_zero]
    exact ha)
  obtain ⟨y, hy⟩ := exists_coeffMap_muToUnits_eq L n b hb
  exact ⟨y, by rw [inv, hy]⟩

end Kummer

/-! ### The tower `μ_{p^m}` and `ℤ_p(1)` -/

section Levels

attribute [local instance] TopRep.distribMulAction

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime]

/-- The `p`-th power map `μ_{p^{m+1}} → μ_{p^m}`. -/
def muPowHom (m : ℕ) :
    rootsOfUnity (p ^ (m + 1)) (AlgebraicClosure L) →* rootsOfUnity (p ^ m) (AlgebraicClosure L)
    where
  toFun ζ := ⟨(ζ : (AlgebraicClosure L)ˣ) ^ p, by
    rw [mem_rootsOfUnity, ← pow_mul, ← pow_succ']
    exact (mem_rootsOfUnity _ _).mp ζ.2⟩
  map_one' := Subtype.ext (one_pow p)
  map_mul' a b := Subtype.ext (mul_pow (a : (AlgebraicClosure L)ˣ) b p)

/-- **The transition map** `μ_{p^{m+1}} → μ_{p^m}`, `ζ ↦ ζ^p`, as a morphism of representations
of `G_L`. -/
def muTransition (m : ℕ) : muRep L (p ^ (m + 1)) ⟶ muRep L (p ^ m) :=
  TopRep.ofHom
    { toLinearMap := (muPowHom L p m).toAdditive.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' σ := by
        ext ζ
        let ξ : rootsOfUnity (p ^ (m + 1)) (AlgebraicClosure L) :=
          Additive.toMul (ζ : MuCoeff L (p ^ (m + 1)))
        change ((((Additive.toMul ((muRep L (p ^ (m + 1))).ρ σ ζ : MuCoeff L (p ^ (m + 1))) :
            rootsOfUnity (p ^ (m + 1)) (AlgebraicClosure L)) : (AlgebraicClosure L)ˣ) ^ p :
              (AlgebraicClosure L)ˣ) : AlgebraicClosure L) =
          (((Additive.toMul ((muRep L (p ^ m)).ρ σ (Additive.ofMul (muPowHom L p m ξ)) :
            MuCoeff L (p ^ m)) : rootsOfUnity (p ^ m) (AlgebraicClosure L)) :
              (AlgebraicClosure L)ˣ) : AlgebraicClosure L)
        rw [Units.val_pow_eq_pow_val]
        exact (congrArg (· ^ p) (muRep_ρ_apply σ ζ)).trans ((map_pow _ _ p).symm.trans
          ((congrArg _ (Units.val_pow_eq_pow_val _ p).symm).trans
            (muRep_ρ_apply σ (Additive.ofMul (muPowHom L p m ξ))).symm)) }

omit [Fact p.Prime] in
/-- The transition map is `ζ ↦ ζ^p` on elements. -/
theorem muTransition_hom_apply (m : ℕ) (ζ : (muRep L (p ^ (m + 1))).V) :
    (muTransition L p m).hom ζ = (muPowHom L p m).toAdditive ζ :=
  rfl

/-- `ζ ↦ ζ^p` maps `μ_{p^{m+1}}` onto `μ_{p^m}`, since `AlgebraicClosure L` is algebraically
closed. -/
theorem muTransition_surjective (m : ℕ) : Function.Surjective (muTransition L p m).hom := by
  intro ζ
  have hp := (Fact.out : p.Prime)
  let ξ : rootsOfUnity (p ^ m) (AlgebraicClosure L) := Additive.toMul (ζ : MuCoeff L (p ^ m))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((ξ : (AlgebraicClosure L)ˣ) :
    AlgebraicClosure L) hp.pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hy
    exact (ξ : (AlgebraicClosure L)ˣ).ne_zero hy.symm
  have hyp : Units.mk0 y hy0 ^ p = ξ :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hy])
  have hmem : Units.mk0 y hy0 ∈ rootsOfUnity (p ^ (m + 1)) (AlgebraicClosure L) := by
    rw [mem_rootsOfUnity, pow_succ', pow_mul, hyp]
    exact (mem_rootsOfUnity _ _).mp ξ.2
  exact ⟨Additive.ofMul ⟨_, hmem⟩, Additive.toMul.injective (Subtype.ext hyp)⟩

/-- `μ_n` is a finite discrete representation of `G_L`, for `n ≠ 0` in `L`. -/
theorem isFiniteDiscreteRep_muRep (n : ℕ) [NeZero (n : L)] : IsFiniteDiscreteRep (muRep L n) :=
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : L) (by rw [h, Nat.cast_zero])⟩
  ⟨inferInstanceAs (Finite (Additive (rootsOfUnity n (AlgebraicClosure L)))), inferInstance,
    (continuous_smul : Continuous fun x : Field.absoluteGaloisGroup L × (muRep L n).V ↦
      x.1 • x.2)⟩

variable [CharZero L]

/-- In characteristic zero, `p^m ≠ 0` in `L`. -/
theorem neZero_natCast_pow (m : ℕ) : NeZero ((p ^ m : ℕ) : L) :=
  ⟨Nat.cast_ne_zero.2 (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩

attribute [local instance] neZero_natCast_pow

/-- `ζ ↦ ζ^p` followed by `μ_{p^m} ⊆ (Lˢ)ˣ` is `p` times the inclusion of `μ_{p^{m+1}}`. -/
theorem muTransition_comp_muToUnits (m : ℕ) :
    muTransition L p m ≫ muToUnits L (p ^ m) = (p : ℤ) • muToUnits L (p ^ (m + 1)) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro ζ
  change (muToUnits L (p ^ m)).hom ((muTransition L p m).hom ζ) =
    (p : ℤ) • (muToUnits L (p ^ (m + 1))).hom ζ
  rw [natCast_zsmul, muToUnits_hom_apply, muToUnits_hom_apply, muTransition_hom_apply]
  change Additive.ofMul (muToUnitsHom L (p ^ m) (muPowHom L p m (Additive.toMul
    (ζ : MuCoeff L (p ^ (m + 1)))))) = Additive.ofMul (muToUnitsHom L (p ^ (m + 1))
      (Additive.toMul (ζ : MuCoeff L (p ^ (m + 1)))) ^ p)
  exact congrArg Additive.ofMul (Units.ext (Subtype.ext rfl))

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The transition map multiplies the invariant by `p`. -/
theorem inv_coeffMap_muTransition (m : ℕ) (y : continuousCohomology 2 (muRep L (p ^ (m + 1)))) :
    inv L (p ^ m) (ContinuousCohomology.coeffMap (muTransition L p m) 2 y) =
      p • inv L (p ^ (m + 1)) y := by
  have hs : ContinuousCohomology.coeffMap ((p : ℤ) • muToUnits L (p ^ (m + 1))) 2 =
      (p : ℤ) • ContinuousCohomology.coeffMap (muToUnits L (p ^ (m + 1))) 2 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ _ 2).map_smul _ _
  unfold inv
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp,
    muTransition_comp_muToUnits, hs]
  change brInv L ((p : ℤ) • _) = _
  rw [natCast_zsmul]
  exact map_nsmul (AddMonoidHom.mk' (brInv L) (brInv_add L)) _ _

variable {L p}
variable {X : TopRep ℤ (Field.absoluteGaloisGroup L)} {π : ∀ m, X ⟶ muRep L (p ^ m)}
  (e : X.V ≃ₜ PadicTateTwist p (AlgebraicClosure L))
  (he : ∀ m x, (π m).hom x = PadicTateTwist.proj m (e x))
include he

omit [Fact p.Prime] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] in
/-- Projections to the levels of `ℤ_p(1)` are compatible with the transition maps. -/
theorem comp_muTransition (m : ℕ) : π (m + 1) ≫ muTransition L p m = π m := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
  change (muTransition L p m).hom ((π (m + 1)).hom x) = (π m).hom x
  rw [he, he]
  apply Additive.toMul.injective
  refine Subtype.ext ?_
  change ((PadicTateTwist.proj (m + 1) (e x)).toMul : (AlgebraicClosure L)ˣ) ^ p =
    (PadicTateTwist.proj m (e x)).toMul
  rw [PadicTateTwist.coe_proj, PadicTateTwist.coe_proj,
    PadicTateTwist.coe_tateModuleProj_succ_pow]

/-- The invariants of a class at consecutive levels: `inv_{p^m} = p • inv_{p^{m+1}}`. -/
theorem inv_coeffMap_succ (z : continuousCohomology 2 X) (m : ℕ) :
    p • inv L (p ^ (m + 1)) (ContinuousCohomology.coeffMap (π (m + 1)) 2 z) =
      inv L (p ^ m) (ContinuousCohomology.coeffMap (π m) 2 z) := by
  rw [← comp_muTransition e he m, ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply,
    inv_coeffMap_muTransition]

/-- **Compatible invariants come from `H²(G_L, ℤ_p(1))`.** Let `X` be a representation of `G_L`
whose underlying space is `ℤ_p(1)`, with `π m : X → μ_{p^m}` the projections. Every family
`a m ∈ ℚ/ℤ` with `p^m • a m = 0` and `p • a (m + 1) = a m` is the family of invariants of a class
of `H²(G_L, X)`. Each `a m` is the invariant of a unique class of `H²(G_L, μ_{p^m})`
(`exists_inv_mu_eq`, `inv_mu_injective`); these are compatible, hence the images of a class
of `H²(G_L, X)` (`exists_map_eq_of_isInverseLimit`). -/
theorem exists_inv_coeffMap_eq (a : ℕ → AddCircle (1 : ℚ)) (ha : ∀ m, p ^ m • a m = 0)
    (hs : ∀ m, p • a (m + 1) = a m) :
    ∃ z : continuousCohomology 2 X,
      ∀ m, inv L (p ^ m) (ContinuousCohomology.coeffMap (π m) 2 z) = a m := by
  choose y hy using fun m ↦ exists_inv_mu_eq L (p ^ m) (a m) (ha m)
  have hyc (m : ℕ) : ContinuousCohomology.coeffMap (muTransition L p m) 2 (y (m + 1)) = y m :=
    inv_mu_injective L (p ^ m) (by rw [inv_coeffMap_muTransition, hy, hy, hs])
  -- `x ↦ (π m x)_m` is an embedding: so is `w ↦ (proj m w)_m` on `ℤ_p(1)`, after the level
  -- equivalences with the roots of unity.
  have hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x := by
    let (m : ℕ) : TopologicalSpace (TateModuleLevel p (Additive (AlgebraicClosure L)ˣ) m) := ⊥
    have (m : ℕ) : DiscreteTopology (TateModuleLevel p (Additive (AlgebraicClosure L)ˣ) m) :=
      ⟨rfl⟩
    let F : PadicTateTwist p (AlgebraicClosure L) → ∀ m, (muRep L (p ^ m)).V :=
      fun w m ↦ PadicTateTwist.proj m w
    have hF : Topology.IsEmbedding F := by
      refine ⟨Topology.IsInducing.of_comp
        (g := fun y m ↦ (PadicTateTwist.levelAddEquivRootsOfUnity m).symm (y m))
        (continuous_pi fun m ↦ ((TateModule.isLocallyConstant_proj m).comp
          (PadicTateTwist.levelAddEquivRootsOfUnity m)).continuous)
        (continuous_pi fun m ↦ continuous_of_discreteTopology.comp (continuous_apply m)) ⟨rfl⟩,
        fun w w' h ↦ PadicTateTwist.ext fun m ↦ congrFun h m⟩
    have h : (fun (x : X) (m : ℕ) ↦ (π m).hom x) = F ∘ e :=
      funext fun x ↦ funext fun m ↦ he m x
    rw [h]
    exact hF.comp e.isEmbedding
  have hXs (y : ∀ m, (muRep L (p ^ m)).V)
      (hy : ∀ m, (muTransition L p m).hom (y (m + 1)) = y m) :
      ∃ x : X, ∀ m, (π m).hom x = y m := by
    refine ⟨e.symm (TateModule.mk (fun m ↦ (PadicTateTwist.levelAddEquivRootsOfUnity m).symm
      (y m)) fun m ↦ Subtype.ext ?_), fun m ↦ ?_⟩
    · rw [tateModuleTransition_apply]
      apply Additive.toMul.injective
      have h := congrArg (fun ζ : (muRep L (p ^ m)).V ↦
        ((Additive.toMul (ζ : MuCoeff L (p ^ m)) : rootsOfUnity _ _) :
          (AlgebraicClosure L)ˣ)) (hy m)
      exact (toMul_nsmul _ _).trans h
    · rw [he, Homeomorph.apply_symm_apply]
      rfl
  obtain ⟨z, hz⟩ := exists_map_eq_of_isInverseLimit X (fun m ↦ muRep L (p ^ m))
    (fun m ↦ isFiniteDiscreteRep_muRep L (p ^ m)) π (muTransition L p)
    (muTransition_surjective L p) (comp_muTransition e he) hX hXs 2 y hyc
  exact ⟨z, fun m ↦ (congrArg (inv L (p ^ m)) (hz m)).trans (hy m)⟩

end Levels

end

end SectionConjecture.Standard
