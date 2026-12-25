import SectionConjecture.PartI.LocalComparison
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.Standard.DecompositionResidue

/-!
# A place carries only one mark

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.130–133), with the local injectivity of l.45–48
("The full local Kummer map is injective over a local field"); draft §8 (`sec:joint`), where the
marks are the points of the local sections.

A *marked valuation* is a valuation subring `W` of `Ω_F` with a residue map `r : W → ℚ̄_p` whose
graph on the geometric function field `K̄ · F` is a marked residue graph (`markedResidueGraphs`),
with maximal domain: every element of nonzero residue is a unit of `W`. The main result,
`exists_conj_of_markedValuation`, says that the decomposition elements of `W` acting on `r`
through `Gal(ℚ̄_p/ℚ_p)` are, modulo the closure `Δ'` of the commutator subgroup of the geometric
fundamental group, the values of one geometric conjugate `a f a⁻¹` of `f`.

The proof has four steps.
* *Alignment* (`exists_galois_apply_eq_of_agree`). Two residue maps with maximal domain on the same
  valuation ring of `Ω_F`, agreeing on a subfield `C ⊇ F`, have the same image
  (`exists_apply_eq_of_agree`: the roots of an integral equation over `W ∩ C` lie in `W`). So they
  differ by an automorphism of the residue field over that of `W ∩ C`, which lifts to the
  decomposition group (`Standard.exists_galois_residue_eq`). Together with the conjugacy of
  prolongations (`exists_smul_eq_of_agree_on_subfield`), the marked valuation is the transport of
  the mark `Z` by some `h ∈ Gal(Ω_F/F)`, residue maps included.
* *Local Galois elements* (`exists_localGal_of_fixes`). An element of `Gal(ℚ̄_p/ℚ_p)` fixing the
  image of `K` under an integral comparison `β` fixes that of `K_w`, by continuity, and so comes
  from the local Galois group of `K_w`.
* *Inertia* (`coe_eq_one_of_forall_apply_eq`). A decomposition element acting trivially through a
  residue map acts trivially on the residue field. It is trivial if the valuation is trivial on
  `F`, and otherwise lies in the inertia group of a place over a place of `F/K`. Either way its
  class in `π₁` is trivial.
* *Assembly*. Conjugating by `h`, a decomposition element `σ` acting through `g` becomes a
  decomposition element of the mark acting through a local Galois element, which by
  `MarkedPlace.equivariant` agrees with a value of `f` up to inertia. So `[σ] = [h]⁻¹ f(res(hσh⁻¹))
  [h]`, which is `a f(res σ) a⁻¹` modulo `Δ'` for `a = [h]⁻¹ f(res h)`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

section Alignment

variable {F : Type} [Field F]

/-- A ring map with maximal domain on a valuation ring kills the maximal ideal. -/
theorem apply_eq_zero_of_mem_maximalIdeal {L : Type*} [Field L] {W : ValuationSubring L}
    {M : Type*} [Field M] {r : W →+* M} (hr : ∀ z : W, r z ≠ 0 → (z : L)⁻¹ ∈ W) {z : W}
    (hz : z ∈ maximalIdeal W) : r z = 0 := by
  by_contra h
  have hz0 : (z : L) ≠ 0 := fun h0 ↦ h (by rw [show z = 0 from Subtype.ext h0, map_zero])
  exact hz (IsUnit.of_mul_eq_one (⟨_, hr z h⟩ : W) (Subtype.ext (mul_inv_cancel₀ hz0)))

/-- A ring map with maximal domain on a valuation ring is a local homomorphism. -/
theorem isLocalHom_of_maximalDomain {L : Type*} [Field L] {W : ValuationSubring L}
    {M : Type*} [Field M] {r : W →+* M} (hr : ∀ z : W, r z ≠ 0 → (z : L)⁻¹ ∈ W) :
    IsLocalHom r := by
  refine ⟨fun z hz ↦ ?_⟩
  by_contra h
  exact hz.ne_zero (apply_eq_zero_of_mem_maximalIdeal hr h)

/-- **Residue maps agreeing on a subfield have the same image.** Let `C` be a subfield of `Ω_F`
containing `F`, and `r, r'` ring maps from a valuation ring `W` of `Ω_F` to a field, agreeing on
`W ∩ C`, where `r'` has maximal domain. Then every value of `r'` is a value of `r`. Indeed, modulo
the maximal ideal, an element of `W` is integral over `W ∩ C`; the roots of its integral equation
lie in `W`, and their images under `r` are all the roots of the image equation. (Used for the
alignment of residue maps in draft Lemma 8.2, `lem:graph`.) -/
theorem exists_apply_eq_of_agree [CharZero F] (C : Subfield (Ω F))
    (hC : (algebraMap F (Ω F)).fieldRange ≤ C) (W : ValuationSubring (Ω F)) {M : Type*} [Field M]
    (r r' : W →+* M) (hr' : ∀ z : W, r' z ≠ 0 → (z : Ω F)⁻¹ ∈ W)
    (hagree : ∀ x, x ∈ C → ∀ hxW : x ∈ W, r ⟨x, hxW⟩ = r' ⟨x, hxW⟩) (x : W) :
    ∃ y : W, r y = r' x := by
  classical
  let _ : Algebra F C := ((algebraMap F (Ω F)).codRestrict C fun x ↦ hC ⟨x, rfl⟩).toAlgebra
  have : IsScalarTower F C (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic C (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) C
  set V := W.comap (algebraMap C (Ω F))
  let _ : Algebra V (Ω F) := ((algebraMap C (Ω F)).comp V.subtype).toAlgebra
  have : IsScalarTower V C (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hw : W.comap (algebraMap C (Ω F)) = V := rfl
  obtain ⟨b, hb⟩ := FundamentalInequality.exists_residue_closureMap_eq hw (residue W x)
  set b' := FundamentalInequality.closureMap hw b
  have hxb : r' x = r' b' := by
    have h := apply_eq_zero_of_mem_maximalIdeal hr' (Ideal.Quotient.eq.mp hb)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  rw [hxb]
  obtain ⟨P, hPm, hPb⟩ := b.2
  let ι : V →+* W := (algebraMap V (Ω F)).codRestrict W.toSubring fun v ↦ v.2
  have hιW : W.subtype.comp ι = algebraMap V (Ω F) := rfl
  have hsplit : (P.map ι).Splits := by
    refine Polynomial.Splits.of_splits_map_of_injective (i := W.subtype) Subtype.val_injective
      ?_ ?_
    · rw [Polynomial.map_map, hιW]
      exact IsAlgClosed.splits _
    · intro a ha
      rw [Polynomial.map_map, hιW, Polynomial.mem_roots (hPm.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map] at ha
      exact ⟨⟨a, FundamentalInequality.mem_of_isIntegral hw ⟨P, hPm, ha⟩⟩, rfl⟩
  have hagreeV : r.comp ι = r'.comp ι := RingHom.ext fun v ↦ hagree _ v.1.2 _
  have hne : (P.map ι).map r ≠ 0 := ((hPm.map ι).map r).ne_zero
  have hb0 : (P.map ι).eval b' = 0 := by
    apply Subtype.val_injective
    change W.subtype _ = W.subtype 0
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.map_map, hιW,
      Polynomial.eval_map]
    exact hPb
  have hroot : r' b' ∈ ((P.map ι).map r).roots := by
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.map_map, hagreeV,
      ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom, hb0, map_zero]
  rw [hsplit.roots_map_of_ne_zero hne, Multiset.mem_map] at hroot
  obtain ⟨y, -, hy⟩ := hroot
  exact ⟨y, hy⟩

/-- **Alignment of residue maps** (N. Bourbaki, *Commutative Algebra*, Chapter V, §2, no. 2,
Theorem 2 and no. 3, Proposition 6, via `Standard.exists_galois_residue_eq`; used in draft
Lemma 8.2, `lem:graph`). Let `C` be a subfield of `Ω_F` containing `F`, and `r, r'` ring maps
with maximal domain from a valuation ring `W` of `Ω_F` to a field, agreeing on `W ∩ C`. Then some
`κ ∈ Gal(Ω_F/F)` fixing `C` stabilizes `W` and satisfies `r ∘ κ = r'` on `W`. -/
theorem exists_galois_apply_eq_of_agree [CharZero F] (C : Subfield (Ω F))
    (hC : (algebraMap F (Ω F)).fieldRange ≤ C) (W : ValuationSubring (Ω F)) {M : Type*} [Field M]
    (r r' : W →+* M) (hr : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W)
    (hr' : ∀ z : W, r' z ≠ 0 → (z : Ω F)⁻¹ ∈ W)
    (hagree : ∀ x, x ∈ C → ∀ hxW : x ∈ W, r ⟨x, hxW⟩ = r' ⟨x, hxW⟩) :
    ∃ κ : Gal(Ω F / F), (∀ x ∈ C, κ x = x) ∧ (∀ x, κ x ∈ W ↔ x ∈ W) ∧
      ∀ (z : Ω F) (hz : z ∈ W) (hz' : κ z ∈ W), r ⟨κ z, hz'⟩ = r' ⟨z, hz⟩ := by
  classical
  let _ : Algebra F C := ((algebraMap F (Ω F)).codRestrict C fun x ↦ hC ⟨x, rfl⟩).toAlgebra
  have : IsScalarTower F C (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  have : Algebra.IsAlgebraic C (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) C
  have : IsAlgClosure C (Ω F) := ⟨inferInstance, inferInstance⟩
  have : IsGalois C (Ω F) := {}
  have := isLocalHom_of_maximalDomain hr
  have := isLocalHom_of_maximalDomain hr'
  set rb := ResidueField.lift r
  set rb' := ResidueField.lift r'
  have hrb (z : W) : rb (residue W z) = r z := ResidueField.lift_residue_apply r z
  have hrb' (z : W) : rb' (residue W z) = r' z := ResidueField.lift_residue_apply r' z
  have hsub (t : ResidueField W) : rb' t ∈ rb.range := by
    obtain ⟨x, rfl⟩ := residue_surjective t
    obtain ⟨y, hy⟩ := exists_apply_eq_of_agree C hC W r r' hr' hagree x
    exact ⟨residue W y, by rw [hrb, hrb', hy]⟩
  have hsub' (t : ResidueField W) : rb t ∈ rb'.range := by
    obtain ⟨x, rfl⟩ := residue_surjective t
    obtain ⟨y, hy⟩ := exists_apply_eq_of_agree C hC W r' r hr
      (fun x hx hxW ↦ (hagree x hx hxW).symm) x
    exact ⟨residue W y, by rw [hrb, hrb', hy]⟩
  let e : ResidueField W ≃+* rb.range := RingEquiv.ofBijective rb.rangeRestrict
    ⟨fun a b h ↦ rb.injective (congrArg Subtype.val h), rb.rangeRestrict_surjective⟩
  let ψ : ResidueField W →+* ResidueField W :=
    (e.symm : rb.range →+* ResidueField W).comp (rb'.codRestrict rb.range hsub)
  have hψ (t : ResidueField W) : rb (ψ t) = rb' t :=
    congrArg Subtype.val (e.apply_symm_apply ⟨rb' t, hsub t⟩)
  have hψs : Function.Surjective ψ := fun s ↦ by
    obtain ⟨t, ht⟩ := hsub' s
    exact ⟨t, rb.injective (by rw [hψ, ht])⟩
  let φ : ResidueField W ≃+* ResidueField W := RingEquiv.ofBijective ψ ⟨ψ.injective, hψs⟩
  obtain ⟨ρ, hρW, hρ⟩ := Standard.exists_galois_residue_eq (F := C) W φ fun a ha ↦
    rb.injective (by
      change rb (ψ _) = _
      rw [hψ, hrb, hrb']
      exact (hagree _ a.2 ha).symm)
  refine ⟨ρ.restrictScalars F, fun x hx ↦ ρ.commutes ⟨x, hx⟩, hρW, fun z hz hz' ↦ ?_⟩
  have h := congrArg rb (hρ z hz hz')
  rw [hrb] at h
  change r ⟨ρ z, hz'⟩ = _
  rw [h]
  change rb (ψ _) = _
  rw [hψ, hrb']

end Alignment

section Local

variable {K : Type} [Field K] [NumberField K]

/-- **Local Galois elements from `Gal(ℚ̄_p/ℚ_p)`.** Let `β` be an integral comparison of the
algebraic closure of `K_w` with `ℚ̄_p`, and `g ∈ Gal(ℚ̄_p/ℚ_p)` fixing the image of `K`. Then `g`
fixes the image of `K_w`, by continuity and density, and so comes from the local Galois group:
`β ∘ g' = g ∘ β` for some `g' ∈ Gal(K̄_w/K_w)`. (Draft Lemma 8.2, `lem:graph`, where the
decomposition elements of a marked valuation act through the local Galois group.) -/
theorem exists_localGal_of_fixes {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 K)}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) (g : GQp p)
    (hg : ∀ a : K, g (β (algebraMap K _ a)) = β (algebraMap K _ a)) :
    ∃ g' : SAV.GK (SAV.Place.finite w).Completion, ∀ y, β (g' y) = g (β y) := by
  set Kw := (SAV.Place.finite w).Completion
  let βe : AlgebraicClosure Kw ≃+* Qpbar p :=
    RingEquiv.ofBijective β ⟨β.injective, surjective_of_isIntegralLocalEmbedding hβ⟩
  let j := β.comp (algebraMap Kw (AlgebraicClosure Kw))
  have hj : Continuous j := continuous_of_isIntegralLocalEmbedding hβ
  have hgc : Continuous g :=
    (AddMonoidHomClass.isometry_of_norm g (norm_gqp_apply g)).continuous
  have hfix : (g : Qpbar p → Qpbar p) ∘ j = j := by
    refine (SAV.Place.denseRange_completionMap (SAV.Place.finite w)).equalizer (hgc.comp hj) hj ?_
    funext a
    simp only [Function.comp_apply, j, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply]
    exact hg a
  let g₀ : AlgebraicClosure Kw ≃+* AlgebraicClosure Kw :=
    βe.trans (g.toRingEquiv.trans βe.symm)
  have hg₀ (y : AlgebraicClosure Kw) : β (g₀ y) = g (β y) := βe.apply_symm_apply _
  refine ⟨AlgEquiv.ofRingEquiv (f := g₀) fun a ↦ β.injective ?_, fun y ↦ hg₀ y⟩
  rw [hg₀]
  exact congrFun hfix a

end Local

section Inertia

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **A decomposition element acting trivially through a residue map has trivial class in
`π₁`.** Let `W` be a valuation ring of `Ω_F` containing `K`, with a ring map `r` to a field, and
`κ ∈ Gal(Ω_F/F)` stabilizing `W` with `r ∘ κ = r`. Then `κ` acts trivially on the residue field.
If `W` contains `F`, it is all of `Ω_F` and `κ = 1`; otherwise `κ` lies in the inertia group of a
place of `Ω_F` over a place of `F/K`. (Draft Lemma 8.2, `lem:graph`: the local section at a mark is
determined by its action on the residue field.) -/
theorem coe_eq_one_of_forall_apply_eq [CharZero K] (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) (hK : ∀ a : K, algebraMap K (Ω F) a ∈ W) {M : Type*} [Field M]
    (r : W →+* M) (κ : Gal(Ω F / F)) (hκ : ∀ x, κ x ∈ W ↔ x ∈ W)
    (hκr : ∀ (z : Ω F) (hz : z ∈ W), r ⟨κ z, (hκ z).mpr hz⟩ = r ⟨z, hz⟩) :
    (κ : Pi1 K F) = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [QuotientGroup.eq_one_iff]
  have hnu (z : Ω F) (hz : z ∈ W) : κ z - z ∈ W.nonunits := by
    change ((⟨κ z, (hκ z).mpr hz⟩ - ⟨z, hz⟩ : W) : Ω F) ∈ W.nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h := hu.map r
    rw [map_sub, hκr z hz, sub_self] at h
    exact not_isUnit_zero h
  by_cases htop : W.comap (algebraMap F (Ω F)) = ⊤
  · have hmem (x : F) : algebraMap F (Ω F) x ∈ W := by
      change x ∈ W.comap (algebraMap F (Ω F))
      rw [htop]
      trivial
    let i := (algebraMap F (Ω F)).codRestrict W.toSubring hmem
    have hall (x : Ω F) : x ∈ W :=
      LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
        (IsIntegral.map_of_comp_eq i (RingHom.id _) (RingHom.ext fun _ ↦ rfl)
          (Algebra.IsIntegral.isIntegral x))
    have h1 : κ = 1 := by
      ext z
      have h := hnu z (hall z)
      rw [ValuationSubring.mem_nonunits_iff_or] at h
      rcases h with h | h
      · exact sub_eq_zero.mp h
      · exact absurd (hall _) h
    rw [h1]
    exact one_mem _
  · let := hF.isFunctionField
    let P₀ : WeilCurves.FunctionField.Place K F :=
      ⟨W.comap (algebraMap F (Ω F)), htop, fun c ↦ by
        change algebraMap F (Ω F) (algebraMap K F c) ∈ W
        rw [← IsScalarTower.algebraMap_apply]
        exact hK c⟩
    have hP : LiesOver K F W (Place.ofWC P₀) := fun x ↦ P₀.mem_iff_ord_nonneg
    have hdec : κ ∈ ValuationSubring.decompositionSubgroup F W := by
      refine MulAction.mem_stabilizer_iff.mpr (SetLike.ext fun x ↦ ?_)
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hκ]
      change κ (κ⁻¹ x) ∈ W ↔ _
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
      ⟨W, Place.ofWC P₀, hP, ⟨κ, hdec⟩, ?_, rfl⟩)
    refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun t ↦ ?_)
    obtain ⟨⟨z, hz⟩, rfl⟩ := residue_surjective t
    change (⟨κ, hdec⟩ : ValuationSubring.decompositionSubgroup F W) • residue W ⟨z, hz⟩ =
      residue W ⟨z, hz⟩
    rw [← ResidueField.residue_smul]
    refine Ideal.Quotient.eq.mpr ?_
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact hnu z hz

end Inertia

section Assembly

variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Algebra K F] in
/-- An element of the decomposition group of `U` preserves membership in `U`. -/
theorem apply_mem_iff_of_mem_decomposition {σ : Gal(Ω F / F)} {U : ValuationSubring (Ω F)}
    (h : σ ∈ ValuationSubring.decompositionSubgroup F U) (x : Ω F) : σ x ∈ U ↔ x ∈ U := by
  have h1 := MulAction.mem_stabilizer_iff.mp h
  calc σ x ∈ U ↔ σ x ∈ σ • U := by rw [h1]
    _ ↔ x ∈ U := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

/-- **A marked valuation is a transported mark** (draft Lemma 8.2, `lem:graph`). Let the graph of
a residue map `r : W → ℚ̄_p` on `K̄ · F` be the twisted graph `twistedMarkedGraph Z g₀ β` of a mark
`Z`, where both `r` and `Z` have maximal domain. Then for some `h ∈ Gal(Ω_F/F)`, `W = h⁻¹ Z.W` and
`r = β ∘ Z.r ∘ h` on `W`. The valuation rings agree on `K̄ · F`, so they are conjugate over `K̄ · F`
(`exists_smul_eq_of_agree_on_subfield`); then the residue maps agree on `K̄ · F` and are aligned by
`exists_galois_apply_eq_of_agree`. -/
theorem exists_eq_twist_of_graph_eq [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (hZ : Z.HasMaximalDomain) (g₀ : Gal(Ω F / F))
    {p : ℕ} [Fact p.Prime] (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p) (hr : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W)
    (hG : {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} =
      twistedMarkedGraph Z g₀ β) :
    ∃ (h : Gal(Ω F / F)) (hW : ∀ y, h y ∈ Z.W ↔ y ∈ W),
      ∀ (y : Ω F) (hy : y ∈ W), β (Z.r ⟨h y, (hW y).mpr hy⟩) = r ⟨y, hy⟩ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set C := geomField K F
  have hC : (algebraMap F (Ω F)).fieldRange ≤ C := le_sup_right
  have hZr (a b : Ω F) (ha : a ∈ Z.W) (hb : b ∈ Z.W) (hab : a = b) :
      Z.r ⟨a, ha⟩ = Z.r ⟨b, hb⟩ := by
    subst hab
    rfl
  -- the graph identity on `K̄ · F`
  have hfwd (x : Ω F) (hx : x ∈ C) (hxW : x ∈ W) :
      ∃ hg : g₀ x ∈ Z.W, β (Z.r ⟨g₀ x, hg⟩) = r ⟨x, hxW⟩ := by
    have h : (x, r ⟨x, hxW⟩) ∈ twistedMarkedGraph Z g₀ β := hG ▸ ⟨hx, hxW, rfl⟩
    exact h.2
  have hbwd (x : Ω F) (hx : x ∈ C) (hg : g₀ x ∈ Z.W) : x ∈ W := by
    have h : (x, β (Z.r ⟨g₀ x, hg⟩)) ∈ twistedMarkedGraph Z g₀ β := ⟨hx, hg, rfl⟩
    rw [← hG] at h
    exact h.2.1
  -- the conjugate valuation ring `g₀⁻¹ Z.W` with its residue map
  set W₁ := Z.W.comap (g₀ : Ω F →+* Ω F)
  have hagree₁ (x : Ω F) (hx : x ∈ C) : x ∈ W ↔ x ∈ W₁ :=
    ⟨fun hxW ↦ (hfwd x hx hxW).1, hbwd x hx⟩
  obtain ⟨κ₀, hκ₀C, hκ₀⟩ := exists_smul_eq_of_agree_on_subfield C hC W W₁ hagree₁
  have hκ₀W (y : Ω F) : g₀ (κ₀ y) ∈ Z.W ↔ y ∈ W := by
    change κ₀ y ∈ W₁ ↔ _
    rw [← hκ₀, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  let r₀ : W →+* Qpbar p := β.comp ((Z.r : Z.W →+* _).comp
    (((g₀ * κ₀ : Gal(Ω F / F)) : Ω F →+* Ω F).restrict W Z.W fun y hy ↦ (hκ₀W y).mpr hy))
  have hr₀ (y : Ω F) (hy : y ∈ W) : r₀ ⟨y, hy⟩ = β (Z.r ⟨g₀ (κ₀ y), (hκ₀W y).mpr hy⟩) := rfl
  have hr₀max (z : W) (hz : r₀ z ≠ 0) : (z : Ω F)⁻¹ ∈ W := by
    obtain ⟨z, hzW⟩ := z
    rw [hr₀] at hz
    have h1 : Z.r ⟨g₀ (κ₀ z), (hκ₀W z).mpr hzW⟩ ≠ 0 := fun h0 ↦ hz (by rw [h0, map_zero])
    have h2 := hZ _ h1
    rw [← map_inv₀, ← map_inv₀] at h2
    exact (hκ₀W _).mp h2
  have hagree₀ (x : Ω F) (hx : x ∈ C) (hxW : x ∈ W) : r₀ ⟨x, hxW⟩ = r ⟨x, hxW⟩ := by
    obtain ⟨hg, hβ⟩ := hfwd x hx hxW
    rw [hr₀, ← hβ, hZr _ _ _ hg (by rw [hκ₀C x hx])]
  obtain ⟨κ₁, -, hκ₁W, hκ₁⟩ :=
    exists_galois_apply_eq_of_agree C hC W r₀ r hr₀max hr hagree₀
  refine ⟨g₀ * κ₀ * κ₁, fun y ↦ (hκ₀W (κ₁ y)).trans (hκ₁W y), fun y hy ↦ ?_⟩
  rw [← hκ₁ y hy ((hκ₁W y).mpr hy), hr₀]
  rfl

/-- **A place carries only one mark** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.130–133, with
the local injectivity of l.45–48; draft §8, `sec:joint`). Write `Δ'` for the closure of the
commutator subgroup of the geometric fundamental group. Let `W` be a valuation subring of `Ω_F`
with a residue map `r : W → ℚ̄_p` whose graph on `K̄ · F` is a marked residue graph, with maximal
domain. Then one geometric conjugate `a f a⁻¹` of `f` takes, modulo `Δ'`, the class of every
element of the decomposition group of `W` that acts on `r` through `Gal(ℚ̄_p/ℚ_p)`.

Proof. Write `W = h⁻¹ Z.W` and `r = β ∘ Z.r ∘ h` (`exists_eq_twist_of_graph_eq`), and put
`a = [h]⁻¹ f(res h)`. Let `σ` act on `r` through `g`. Then `σ'' = h σ h⁻¹` stabilizes `Z.W` and acts
on `β ∘ Z.r` through `g`. So `g` fixes the image of `K`, and `σ''` acts on `Z.r` through a local
Galois element `g'` (`exists_localGal_of_fixes`). By `MarkedPlace.equivariant`, some decomposition
element `τ` acts on `Z.r` through `g'` and has class `f(γ)`. Then `τ⁻¹ σ''` acts trivially through
`Z.r`, so its class in `π₁` is trivial (`coe_eq_one_of_forall_apply_eq`). Restricting to `K̄`
gives `γ = res σ''`, so `[σ''] = f(res σ'')`. Since `f` is a homomorphism modulo `Δ'`, `[σ]` is
`a f(res σ) a⁻¹` modulo `Δ'`. -/
theorem exists_conj_of_markedValuation [NumberField K] (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {p : ℕ} [Fact p.Prime] (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p)
    (hW : {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
      markedResidueGraphs φ f p) (hr : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) :
    ∃ a ∈ (pi1Res K F).ker, ∀ σ ∈ ValuationSubring.decompositionSubgroup F W,
      (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) →
      (σ : Pi1 K F) * (a * f (res K F σ) * a⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  obtain ⟨w, Z, g₀, β, hZ, hβ, hG⟩ := hW
  obtain ⟨h, hhW, hhr⟩ := exists_eq_twist_of_graph_eq Z hZ g₀ β W r hr hG
  set N := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' N
  have hqf (x y : GK K F) : q (f (x * y)) = q (f x) * q (f y) := by
    have h1 := (QuotientGroup.eq_one_iff _).mpr (hab x y)
    change q _ = 1 at h1
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at h1
    exact h1
  let fq : GK K F →* Pi1 K F ⧸ N := MonoidHom.mk' (fun x ↦ q (f x)) hqf
  have hZr (a b : Ω F) (ha : a ∈ Z.W) (hb : b ∈ Z.W) (hab : a = b) :
      Z.r ⟨a, ha⟩ = Z.r ⟨b, hb⟩ := by
    subst hab
    rfl
  refine ⟨(h : Pi1 K F)⁻¹ * f (res K F h), ?_, fun σ hσ ⟨g, hg⟩ ↦ ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hres]
    exact inv_mul_cancel (res K F h)
  have hσW := apply_mem_iff_of_mem_decomposition hσ
  set σ'' := h * σ * h⁻¹ with hσ''def
  have hh (y : Ω F) : h (h⁻¹ y) = y := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hσ''W (y : Ω F) : σ'' y ∈ Z.W ↔ y ∈ Z.W := by
    change h (σ (h⁻¹ y)) ∈ Z.W ↔ _
    rw [hhW, hσW, ← hhW, hh]
  -- `σ''` acts on `β ∘ Z.r` through `g`
  have hact (y : Ω F) (hy : y ∈ Z.W) :
      β (Z.r ⟨σ'' y, (hσ''W y).mpr hy⟩) = g (β (Z.r ⟨y, hy⟩)) := by
    have hu : h⁻¹ y ∈ W := (hhW _).mp (by rw [hh]; exact hy)
    have hσu : σ (h⁻¹ y) ∈ W := (hσW _).mpr hu
    rw [hZr (σ'' y) (h (σ (h⁻¹ y))) _ ((hhW _).mpr hσu) rfl, hhr _ hσu, hg _ hu hσu, ← hhr _ hu,
      hZr _ y _ hy (hh y)]
  -- so `g` fixes the image of `K`
  have hK (a : K) : algebraMap K (Ω F) a ∈ Z.W := by
    rw [IsScalarTower.algebraMap_apply K Z.W (Ω F)]
    exact (algebraMap K Z.W a).2
  have hfix (a : K) : g (β (algebraMap K _ a)) = β (algebraMap K _ a) := by
    have hσ''a : σ'' (algebraMap K (Ω F) a) = algebraMap K (Ω F) a := by
      rw [IsScalarTower.algebraMap_apply K F (Ω F), AlgEquiv.commutes]
    have hZa : Z.r ⟨algebraMap K (Ω F) a, hK a⟩ = algebraMap K _ a := by
      rw [← Z.r.commutes a]
      exact hZr _ _ _ _ (IsScalarTower.algebraMap_apply K Z.W (Ω F) a)
    have h1 := hact _ (hK a)
    rw [hZr _ _ _ (hK a) hσ''a, hZa] at h1
    exact h1.symm
  obtain ⟨g', hg'⟩ := exists_localGal_of_fixes hβ g hfix
  have hact' (y : Ω F) (hy : y ∈ Z.W) :
      Z.r ⟨σ'' y, (hσ''W y).mpr hy⟩ = g' (Z.r ⟨y, hy⟩) :=
    β.injective (by rw [hg', hact])
  obtain ⟨τ, hτf, hτr⟩ := Z.equivariant g'
  have hτW := apply_mem_iff_of_mem_decomposition (inv_mem τ.2)
  set κ := τ.val⁻¹ * σ'' with hκdef
  have hκW (y : Ω F) : κ y ∈ Z.W ↔ y ∈ Z.W := (hτW _).trans (hσ''W y)
  have hκr (y : Ω F) (hy : y ∈ Z.W) :
      Z.r.toRingHom ⟨κ y, (hκW y).mpr hy⟩ = Z.r.toRingHom ⟨y, hy⟩ := by
    refine g'.injective ?_
    have h1 := hτr ⟨κ y, (hκW y).mpr hy⟩
    have h2 : (τ • (⟨κ y, (hκW y).mpr hy⟩ : Z.W) : Z.W) = ⟨σ'' y, (hσ''W y).mpr hy⟩ := by
      refine Subtype.ext ?_
      change τ.val (τ.val⁻¹ (σ'' y)) = σ'' y
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [h2, hact'] at h1
    exact h1.symm
  have hκ1 : (κ : Pi1 K F) = 1 :=
    coe_eq_one_of_forall_apply_eq hF Z.W hK Z.r.toRingHom κ hκW hκr
  have hστ : (σ'' : Pi1 K F) = (τ.val : Pi1 K F) := by
    rw [hκdef, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at hκ1
    exact hκ1.symm
  have hσ''f : (σ'' : Pi1 K F) = f (res K F σ'') := by
    have h1 : res K F σ'' = φ.autCongr ((SAV.Place.finite w).lift K |>.res g') := by
      have h2 := congrArg (pi1Res K F) (hστ.trans hτf)
      rw [hres] at h2
      exact h2
    rw [hστ, hτf, h1]
  have hres'' : res K F σ'' = res K F h * res K F σ * (res K F h)⁻¹ := by
    rw [hσ''def, map_mul, map_mul, map_inv]
  have hqσ'' : q (σ'' : Pi1 K F) = q (h : Pi1 K F) * q (σ : Pi1 K F) * (q (h : Pi1 K F))⁻¹ := by
    rw [hσ''def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul,
      map_mul, map_inv]
  have hfq : q (f (res K F σ'')) =
      q (f (res K F h)) * q (f (res K F σ)) * (q (f (res K F h)))⁻¹ := by
    have h1 : fq (res K F σ'') = fq (res K F h) * fq (res K F σ) * (fq (res K F h))⁻¹ := by
      rw [hres'', map_mul, map_mul, map_inv]
    exact h1
  have E := hqσ''.symm.trans ((congrArg q hσ''f).trans hfq)
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change q _ = 1
  have hY : q (σ : Pi1 K F) = (q (h : Pi1 K F))⁻¹ *
      (q (f (res K F h)) * q (f (res K F σ)) * (q (f (res K F h)))⁻¹) * q (h : Pi1 K F) := by
    rw [← E]
    group
  simp only [map_mul, map_inv]
  rw [hY]
  group

end Assembly

end SectionConjecture.PartI
