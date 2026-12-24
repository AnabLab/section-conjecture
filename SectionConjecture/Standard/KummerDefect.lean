import SectionConjecture.Standard.TateLocalization
import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.Standard.KummerOrthogonality
import SectionConjecture.Standard.KummerLog
import ValuedFieldTheory.Valuation.Completion.AbsoluteValueExtensions
import ValuedFieldTheory.Valuation.Completion.TensorProductDecomposition

/-!
# The abstract core of Lemma 5.3

Work item B8 of the Theorem 5.1 list (#557, #590), draft §5, `lem:kcost` (`splitglobal.tex`
l.472–508). Let `A` be an abelian variety over a number field `K`, and `S` a finite set of
rational primes. The image of `H¹(G_{K,S}, V_pA)` in `⊕_{v ∣ p} H¹(K_v, V_pA) / κ_v(A(K_v) ⊗ ℚ_p)`
has dimension at most `δ_p(A/K)`.

The statement is integral, and ranks over `ℤ_p` give the rational dimensions:
* `unramifiedOutside A Kb p S`: the classes in `H¹(Gal(K̄/K), T_pA)` represented by a cocycle
  that vanishes on `ramKernel K Kb S`. These are the inflations of classes of `G_{K,S}`.
* `localField p σ`: the completion `K_v ⊆ ℂ_p` at the place of `σ : K → ℂ_p`, as in
  `PartI/Defect.lean`. Several `σ` lie over one place. They give isomorphic components, so the
  rank of the image does not change.
* `kummerCost`: the localizations at the `σ`, modulo the integral Kummer images
  `kummerImage A (localField p σ) p`.

## Reduction

`rank_kummerCost_le` follows from three statements:
* `rank_kummerCostAt_add_rank_globalKummerAt_le`: over one embedding per place, the image `W` and
  the span `G` of the Kummer classes of `A(K)` satisfy `rank W + rank G ≤ [K : ℚ] dim A`, by local
  duality and reciprocity;
* `exists_linearEquiv_locTate`: embeddings over one place give isomorphic components, so the
  bound holds over all embeddings (`rank_kummerCost_add_rank_globalKummerAt_le`);
* `kummer_torsion_iff_log`: the Kummer map and the logarithm have the same kernel up to torsion,
  so `rank G = dim ℒ_p(A/K)` (`rank_globalKummerAt_eq`).
-/

noncomputable section

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard

open PartI (ramKernel)

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime]

section

open Topology

private theorem denseRange_algebraMap_localField (ρ : K →+* ℂ_[p]) :
    DenseRange (algebraMap K (localField p ρ)) := by
  let S := ρ.fieldRange.topologicalClosure
  have hQ (q : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] q ∈ S := by
    refine (Padic.denseRange_ratCast p).induction_on q
      (ρ.fieldRange.isClosed_topologicalClosure.preimage (continuous_algebraMap ℚ_[p] ℂ_[p])) ?_
    intro r
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem S r
  let T : IntermediateField ℚ_[p] ℂ_[p] := { S with algebraMap_mem' := hQ }
  have hP : localField p ρ ≤ T := IntermediateField.adjoin_le_iff.mpr
    ρ.fieldRange.le_topologicalClosure
  intro x
  have hi : IsInducing ((↑) : localField p ρ → ℂ_[p]) := IsInducing.subtypeVal
  rw [hi.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact hP x.property

/-- Two embeddings that induce the same norm on the ground field have isomorphic local fields
over that field. -/
theorem exists_localField_algEquiv {ρ σ : K →+* ℂ_[p]} (h : ∀ x, ‖ρ x‖ = ‖σ x‖) :
    Nonempty (localField p ρ ≃ₐ[K] localField p σ) := by
  let P := localField p ρ
  let Q := localField p σ
  let i := algebraMap K P
  let : NormedField K := NormedField.induced K ℂ_[p] ρ ρ.injective
  have hi : Isometry i := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have hs : Isometry σ := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (h (x - y)).symm
  have hd : DenseRange i := denseRange_algebraMap_localField p ρ
  let f : P →+* ℂ_[p] :=
    IsDenseInducing.extendRingHom hi.isUniformInducing hd hs.uniformContinuous
  have hf (x : K) : f (i x) = σ x :=
    IsDenseInducing.extend_eq (hi.isUniformInducing.isDenseInducing hd) hs.continuous x
  have hcont : Continuous f :=
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hs.uniformContinuous).continuous
  have hQ (q : ℚ_[p]) : f (algebraMap ℚ_[p] P q) = algebraMap ℚ_[p] ℂ_[p] q := by
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_eq (hcont.comp (continuous_algebraMap ℚ_[p] P))
        (continuous_algebraMap ℚ_[p] ℂ_[p])) ?_
    intro r
    simp only [map_ratCast]
  let g : P →ₐ[ℚ_[p]] ℂ_[p] := ⟨f, hQ⟩
  have hrange : Q ≤ g.fieldRange := IntermediateField.adjoin_le_iff.mpr fun _ ⟨x, hx⟩ =>
    ⟨i x, (hf x).trans hx⟩
  have hP : P ≤ (Q.comap g).map P.val := IntermediateField.adjoin_le_iff.mpr fun _ ⟨x, hx⟩ =>
    ⟨i x, show f (i x) ∈ Q from hf x ▸ IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩, hx⟩
  have hmem (x : P) : f x ∈ Q := by
    obtain ⟨y, hy, heq⟩ := hP x.property
    rwa [P.val.injective heq] at hy
  let f' := f.codRestrict Q hmem
  have hsurj : Function.Surjective f' := by
    intro x
    obtain ⟨y, hy⟩ := hrange x.property
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective f' ⟨f'.injective, hsurj⟩)
    fun x => Subtype.ext (hf x)⟩

omit [Fact p.Prime] in
/-- An equivalence of extension fields over `K` extends to their algebraic closures over `K`. -/
theorem exists_algebraicClosure_algEquiv_extending {L M : Type} [Field L] [Field M]
    [Algebra K L] [Algebra K M] (e : L ≃ₐ[K] M) :
    ∃ E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure M, ∀ x : L,
      E (algebraMap L (AlgebraicClosure L) x) = algebraMap M (AlgebraicClosure M) (e x) := by
  let E := IsAlgClosure.equivOfEquiv (AlgebraicClosure L) (AlgebraicClosure M) e.toRingEquiv
  have hE (x : L) : E (algebraMap L (AlgebraicClosure L) x) =
      algebraMap M (AlgebraicClosure M) (e x) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  exact ⟨AlgEquiv.ofRingEquiv (f := E) fun x => by
    rw [IsScalarTower.algebraMap_apply K L, hE, e.commutes, ← IsScalarTower.algebraMap_apply K M],
    hE⟩

end

variable [CharZero K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]

/-- The classes in `H¹(Gal(K̄/K), T_pA)` unramified outside `S`: the span of the classes of
continuous cocycles vanishing on `ramKernel K Kb S`, that is, of the inflations of cocycles of
`G_{K,S}`. -/
def unramifiedOutside (S : Set ℕ) :
    Submodule ℤ_[p] (continuousCohomology 1 (globalTateRep A Kb p)) :=
  Submodule.span ℤ_[p] {c | ∃ z : contZ1 (globalTateRep A Kb p),
    cocycleClass (continuous_globalTateRep A Kb p) z = c ∧
      ∀ τ ∈ ramKernel K Kb S, (z : Gal(Kb/K) → globalTateRep A Kb p) τ = 0}

/-- The localizations at the places over `p`, modulo the integral Kummer images:
`c ↦ (loc_σ c mod κ_σ(A(K_σ)))_σ`, for chosen embeddings `ι σ : K̄ → \overline{K_σ}`. -/
def kummerCost (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ)) :
    continuousCohomology 1 (globalTateRep A Kb p) →ₗ[ℤ_[p]]
      ∀ σ : K →+* ℂ_[p], continuousCohomology 1 (tateRep A (localField p σ) p) ⧸
        kummerImage A (localField p σ) p :=
  LinearMap.pi fun σ ↦
    (kummerImage A (localField p σ) p).mkQ ∘ₗ
      (ConcreteCategory.hom (locTate (A := A) (p := p) (ι σ) 1)).toLinearMap

section Completions

open AbsoluteValue AlgebraicNumberTheory.Valuations
open scoped TensorProduct

omit [Fact p.Prime] in
/-- A dense isometric embedding into a complete field extends to an isometric isomorphism from
the completion. -/
private theorem exists_completion_ringHom_bijective {F L : Type} [Field F] [NormedField L]
    [CompleteSpace L] (v : AbsoluteValue F ℝ) (j : F →+* L) (hj : ∀ x, ‖j x‖ = v x)
    (hd : DenseRange j) :
    ∃ e : v.Completion →+* L, Function.Bijective e ∧ Isometry e ∧
      ∀ x, e (toCompletion v x) = j x := by
  let j' : WithAbs v →+* L := j.comp (WithAbs.equiv v).toRingHom
  have hj' : Isometry j' := AddMonoidHomClass.isometry_of_norm j' fun x ↦ hj _
  let e := UniformSpace.Completion.extensionHom j' hj'.continuous
  have he : Isometry e := hj'.completion_extension
  have hcoe (x : F) : e (toCompletion v x) = j x := by
    rw [toCompletion_apply, UniformSpace.Completion.extensionHom_coe]
    simp [j']
  refine ⟨e, ⟨he.injective, fun y ↦ ?_⟩, he, hcoe⟩
  have hc : IsClosed (Set.range e) := he.isUniformInducing.isComplete_range.isClosed
  have hsub : Set.range j ⊆ Set.range e := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hcoe x⟩
  exact closure_minimal hsub hc (hd y)

/-- The `p`-adic absolute value on `ℚ` is nontrivial. -/
private theorem padic_isNontrivial : (Rat.AbsoluteValue.padic p).IsNontrivial := by
  have hp := (Fact.out : p.Prime)
  refine ⟨p, by exact_mod_cast hp.ne_zero, ?_⟩
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
  push_cast
  exact inv_ne_one.2 (by exact_mod_cast hp.one_lt.ne')

omit [CharZero K] in
/-- The absolute value `x ↦ ‖σ x‖` on `K` induced by an embedding `σ : K → ℂ_p`. -/
def embAbs (σ : K →+* ℂ_[p]) : AbsoluteValue K ℝ :=
  (NormedField.toAbsoluteValue ℂ_[p]).comp σ.injective

/-- `x ↦ ‖σ x‖` extends the `p`-adic absolute value of `ℚ`. -/
private theorem embAbs_extends (σ : K →+* ℂ_[p]) :
    Extends (Rat.AbsoluteValue.padic p) (embAbs p σ) := by
  intro q
  change ‖σ (algebraMap ℚ K q)‖ = _
  rw [eq_ratCast, map_ratCast, ← map_ratCast (algebraMap ℚ_[p] ℂ_[p]),
    Rat.AbsoluteValue.padic_eq_padicNorm, ← Padic.eq_padicNorm]
  exact PadicComplex.norm_extends' p (q : ℚ_[p])

omit [Fact p.Prime] in
/-- An exact extension of `v` to an algebraic `L` is pulled back from the extension of `v` to the
algebraic closure of `F_v`, along a ring map. -/
private theorem exists_ringHom_eq_closureAbs {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ) (hv : v.IsNontrivial)
    (w : AbsoluteValueExtension v L) :
    ∃ τ : L →+* AlgebraicClosure v.Completion,
      ∀ x, w.1 x = absoluteValueExtension_algebraicClosureAbsoluteValue v hv (τ x) := by
  obtain ⟨τ, hτ⟩ := absoluteValueExtension_extension_exists_embedding v hv w
  exact ⟨τ, fun x ↦ by rw [hτ]; rfl⟩

omit [Fact p.Prime] in
/-- Transport of `completionTensorDecomposition_left`: if `E ≅ F_v`, the `M i` are the completions
`L_w`, indexed once each, compatibly with `E` and `L`, then `E ⊗_F L → ∏ᵢ M i` is bijective. -/
private theorem bijective_pi_productMap {F L E : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] [Field E] [Algebra F E]
    (v : AbsoluteValue F ℝ) (hv : v.IsNontrivial) (α : v.Completion →+* E)
    (hα : Function.Bijective α) (hαc : ∀ x, α (toCompletion v x) = algebraMap F E x)
    {I : Type} {M : I → Type} [∀ i, CommRing (M i)] [∀ i, Algebra F (M i)]
    (φ : ∀ i, E →ₐ[F] M i) (χ : ∀ i, L →ₐ[F] M i)
    (g : I → AbsoluteValueExtension v L) (hg : Function.Bijective g)
    (ψ : ∀ i, (g i).1.Completion →+* M i) (hψ : ∀ i, Function.Bijective (ψ i))
    (hψL : ∀ i x, ψ i (toCompletion (g i).1 x) = χ i x)
    (hψE : ∀ i b, ψ i (completionMap v (g i).1 (g i).2 b) = φ i (α b)) :
    Function.Bijective (AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (φ i) (χ i)) := by
  classical
  let : ∀ w : AbsoluteValueExtension v L, Algebra v.Completion w.1.Completion :=
    fun w ↦ completionAlgebra v w.1 w.2
  let Φ := completionTensorDecomposition_left (K := F) (L := L) v hv
  let αe : v.Completion ≃ₐ[F] E := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective α hα) hαc
  let T := Algebra.TensorProduct.congr αe (AlgEquiv.refl : L ≃ₐ[F] L)
  let Ψ : (∀ w : AbsoluteValueExtension v L, w.1.Completion) → ∀ i, M i :=
    fun y i ↦ ψ i (y (g i))
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun y y' h ↦ funext fun w ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hg.2 w
      exact (hψ i).1 (congrFun h i)
    let ge := Equiv.ofBijective g hg
    let y0 : ∀ i, (ge i).1.Completion := fun i ↦ (Equiv.ofBijective _ (hψ i)).symm (z i)
    refine ⟨Equiv.piCongrLeft (fun w ↦ w.1.Completion) ge y0, funext fun i ↦ ?_⟩
    have h := Equiv.piCongrLeft_apply_apply (fun w : AbsoluteValueExtension v L ↦ w.1.Completion)
      ge y0 i
    exact (congrArg (ψ i) h).trans ((Equiv.ofBijective _ (hψ i)).apply_symm_apply (z i))
  have hsq (z : v.Completion ⊗[F] L) :
      (AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (φ i) (χ i)) (T z) = Ψ (Φ z) := by
    induction z with
    | tmul b a =>
      funext i
      change φ i (α b) * χ i a = ψ i (Φ (b ⊗ₜ[F] a) (g i))
      rw [completionTensorDecomposition_left_tmul_apply, map_mul, ← hψE, ← hψL]
      rfl
    | add x y hx hy =>
      funext i
      have := congrFun (congrArg₂ (· + ·) hx hy) i
      simp only [Pi.add_apply] at this
      simp only [map_add, Pi.add_apply, this, Ψ]
  have hc : (AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (φ i) (χ i)) ∘ T = Ψ ∘ Φ :=
    funext hsq
  rw [← Function.Bijective.of_comp_iff _ T.bijective, hc]
  exact hΨ.comp Φ.bijective

/-- `ℚ_p ⊗_ℚ K` is the product of the completions of `K` at the places over `p`: if
`f : I → (K → ℂ_p)` represents each place of `K` over `p` exactly once, the canonical map
`ℚ_p ⊗_ℚ K → ∏ᵢ K_{f i}` is bijective (J. Neukirch, *Algebraic Number Theory*, Chapter II,
Proposition 8.3). This is `completionTensorDecomposition_left` of the ClassFieldTheory dependency
for `ℚ ⊆ K` and the `p`-adic absolute value: `i ↦ ‖f i ·‖` is a bijection onto the extensions of
that absolute value, as every extension is pulled back from `\bar{ℚ_p} → ℂ_p`, and `ℚ_p` and the
`K_{f i}` are complete with dense images of `ℚ` and `K`, so they are the completions. -/
theorem bijective_completionsMap_localField [NumberField K] {I : Type} (f : I → (K →+* ℂ_[p]))
    (hf : ∀ σ : K →+* ℂ_[p], ∃! i, ∀ x, ‖σ x‖ = ‖f i x‖) :
    Function.Bijective (completionsMap p K fun i ↦ localField p (f i)) := by
  classical
  let v := Rat.AbsoluteValue.padic p
  have hv : v.IsNontrivial := padic_isNontrivial p
  obtain ⟨α, hαb, hαi, hαc⟩ := exists_completion_ringHom_bijective v (Rat.castHom ℚ_[p])
    (fun q ↦ Padic.eq_padicNorm q) (Padic.denseRange_ratCast p)
  let g : I → AbsoluteValueExtension v K := fun i ↦ ⟨embAbs p (f i), embAbs_extends p (f i)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h ↦ (hf (f i)).unique (fun _ ↦ rfl) fun x ↦ ?_, fun w ↦ ?_⟩
    · exact congrArg (fun u : AbsoluteValueExtension v K ↦ u.1 x) h
    obtain ⟨τ, hτ⟩ := exists_ringHom_eq_closureAbs v hv w
    let C := AlgebraicClosure v.Completion
    let : Algebra v.Completion ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).comp α).toAlgebra
    have : Module.IsTorsionFree v.Completion ℂ_[p] :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap v.Completion ℂ_[p]).injective
    have : Module.IsTorsionFree v.Completion C :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap v.Completion C).injective
    let β : C →ₐ[v.Completion] ℂ_[p] := IsAlgClosed.lift
    let R := uniqueAlgebraicExtension (K := v.Completion) (L := C)
      (completionAbsoluteValue v) (completionAbsoluteValue_complete v)
      (completionAbsoluteValue_isNontrivial v hv)
    have hβ : (NormedField.toAbsoluteValue ℂ_[p]).comp β.injective = R.extension := by
      refine R.unique _ fun b ↦ ?_
      change ‖β (algebraMap v.Completion C b)‖ = ‖b‖
      rw [β.commutes, ← hαi.norm_map_of_map_zero (map_zero α) b]
      exact PadicComplex.norm_extends' p (α b)
    obtain ⟨i, hi, -⟩ := hf ((β : C →+* ℂ_[p]).comp τ)
    refine ⟨i, Subtype.ext (AbsoluteValue.ext fun x ↦ ?_)⟩
    rw [hτ x]
    change ‖f i x‖ = R.extension (τ x)
    rw [← hβ, ← hi x]
    rfl
  have : ∀ i, CompleteSpace (localField p (f i)) := fun i ↦ FiniteDimensional.complete ℚ_[p] _
  choose ψ hψb hψi hψc using fun i ↦ exists_completion_ringHom_bijective (embAbs p (f i))
    (algebraMap K (localField p (f i))) (fun _ ↦ rfl) (denseRange_algebraMap_localField p (f i))
  refine bijective_pi_productMap v hv α hαb (fun q ↦ (hαc q).trans (by simp)) _ _ g hg ψ hψb
    hψc fun i ↦ congrFun ((denseRange_toCompletion v).equalizer
      ((hψi i).continuous.comp (completionMap_isometry v _ (g i).2).continuous)
      ((continuous_algebraMap ℚ_[p] (localField p (f i))).comp hαi.continuous)
      (funext fun q ↦ ?_))
  change ψ i (completionMap v _ (g i).2 (toCompletion v q)) =
    algebraMap ℚ_[p] (localField p (f i)) (α (toCompletion v q))
  rw [toCompletion_eq_algebraMap, completionMap_coe, hψc, ← toCompletion_eq_algebraMap, hαc]
  simp

end Completions

section Reduction

omit [Fact p.Prime] in
/-- A linear map that is injective on `U` does not lower its rank. -/
private theorem rank_le_rank_map {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) (U : Submodule R M)
    (h : ∀ x ∈ U, g x = 0 → x = 0) : Module.rank R U ≤ Module.rank R (U.map g) := by
  have hinj : Function.Injective (g ∘ₗ U.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ Subtype.ext (h x x.2 hx)
  rw [← rank_range_of_injective _ hinj, LinearMap.range_comp, Submodule.range_subtype]

omit [Fact p.Prime] in
/-- Two maps with the same kernel up to torsion have images of the same rank. -/
private theorem rank_range_eq_of_ker {R F M N : Type} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : F →ₗ[R] M) (g : F →ₗ[R] N) (h : ∀ c, g c = 0 ↔ ∃ m : ℕ, m ≠ 0 ∧ m • f c = 0) :
    Module.rank R (LinearMap.range f) = Module.rank R (LinearMap.range g) := by
  have hle : LinearMap.ker f ≤ LinearMap.ker g := fun c hc ↦
    (h c).2 ⟨1, one_ne_zero, by rw [LinearMap.mem_ker] at hc; rw [hc, smul_zero]⟩
  rw [← f.quotKerEquivRange.rank_eq, ← g.quotKerEquivRange.rank_eq,
    ← (Submodule.quotientQuotientEquivQuotient _ _ hle).rank_eq]
  refine (rank_quotient_eq_of_le_torsion ?_).symm
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨m, hm, hmc⟩ := (h c).1 hc
  refine (Submodule.mem_torsion_iff _).2
    ⟨⟨(m : R), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hm)⟩, ?_⟩
  change (m : R) • (LinearMap.ker f).mkQ c = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,
    map_smul, Nat.cast_smul_eq_nsmul, hmc]

/-- Over `ℤ_p ⊆ ℚ_p`, the `ℤ_p`-span and the `ℚ_p`-span of a set have the same rank. -/
private theorem rank_span_padicInt_eq {Y : Type} [AddCommGroup Y] [Module ℚ_[p] Y]
    [Module ℤ_[p] Y] [IsScalarTower ℤ_[p] ℚ_[p] Y] (S : Set Y) :
    Module.rank ℤ_[p] (Submodule.span ℤ_[p] S) = Module.rank ℚ_[p] (Submodule.span ℚ_[p] S) := by
  apply le_antisymm
  · have h : Submodule.span ℤ_[p] S ≤ (Submodule.span ℚ_[p] S).restrictScalars ℤ_[p] :=
      Submodule.span_le.2 fun _ hx ↦ Submodule.subset_span hx
    let i : Submodule.span ℤ_[p] S →ₗ[ℤ_[p]] Submodule.span ℚ_[p] S :=
      { toFun x := ⟨x, h x.2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    refine (LinearMap.rank_le_of_injective i fun x y hxy ↦
      Subtype.ext (congrArg (fun z : Submodule.span ℚ_[p] S ↦ (z : Y)) hxy)).trans_eq ?_
    exact (IsFractionRing.rank_right_eq ℤ_[p] ℚ_[p] _).symm
  · obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ_[p] S
    have : FaithfulSMul ℤ_[p] ℚ_[p] :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [← hspan, rank_span_set hli, ← rank_span_set (hli.restrict_scalars' ℤ_[p])]
    exact Submodule.rank_mono (Submodule.span_mono hbS)

variable {I : Type} (f : I → (K →+* ℂ_[p]))

/-- `kummerCost` along a family `f` of embeddings: the components of `kummerCost` at the `f i`. -/
def kummerCostAt (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ)) :
    continuousCohomology 1 (globalTateRep A Kb p) →ₗ[ℤ_[p]]
      ∀ i : I, continuousCohomology 1 (tateRep A (localField p (f i)) p) ⧸
        kummerImage A (localField p (f i)) p :=
  (LinearMap.pi fun i ↦ LinearMap.proj (f i)) ∘ₗ kummerCost p A Kb ι

/-- The `ℤ_p`-span of the local Kummer classes of global points along a family `f` of embeddings:
of the tuples `(κ_{f i}(P))_i` for `P ∈ A(K)`, in `∏ᵢ H¹(K_{f i}, T_pA)`. -/
def globalKummerAt :
    Submodule ℤ_[p] (∀ i : I, continuousCohomology 1 (tateRep A (localField p (f i)) p)) :=
  Submodule.span ℤ_[p] (Set.range fun (P : A.Point K) (i : I) ↦
    kummer A (localField p (f i)) p (A.map (Algebra.ofId K (localField p (f i))) P))

variable {A Kb p}

/-- **Standard result.** Embeddings over the same place give isomorphic localizations: if
`ρ, σ : K → ℂ_p` induce the same absolute value on `K`, there is an isomorphism
`H¹(G_{K_ρ}, T_pA) ≅ H¹(G_{K_σ}, T_pA)` carrying the integral Kummer image onto the integral
Kummer image and `loc_ρ` to `loc_σ`.

`σ ∘ ρ⁻¹` extends by continuity to an isomorphism `K_ρ ≅ K_σ` over `K`, and further to their
algebraic closures. Transport of structure along it gives the isomorphism, and it carries `A(K_ρ)`
onto `A(K_σ)`. It carries `loc_ρ` to the localization along a second embedding
`K̄ → \overline{K_σ}`, which differs from `ι σ` by an element of `Gal(K̄/K)`, and conjugation by
an element of a group acts trivially on its cohomology (J.-P. Serre, *Local Fields*, Chapter VII;
for profinite groups, Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Chapter I). This is
the remark of `PartI/Defect.lean` and of this file's module docstring that several `σ` over one
place give isomorphic components. -/
theorem exists_linearEquiv_locTate
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ)) {ρ σ : K →+* ℂ_[p]}
    (h : ∀ x, ‖ρ x‖ = ‖σ x‖) :
    ∃ e : continuousCohomology 1 (tateRep A (localField p ρ) p) ≃ₗ[ℤ_[p]]
        continuousCohomology 1 (tateRep A (localField p σ) p),
      (kummerImage A (localField p ρ) p).map e.toLinearMap = kummerImage A (localField p σ) p ∧
        ∀ c, e (locTate (A := A) (p := p) (ι ρ) 1 c) = locTate (A := A) (p := p) (ι σ) 1 c := by
  obtain ⟨e⟩ := exists_localField_algEquiv p h
  obtain ⟨E, hE⟩ := exists_algebraicClosure_algEquiv_extending (K := K) e
  exact ⟨TateTransport.equiv A p e E hE, TateTransport.map_kummerImage A p e E hE,
    TateTransport.equiv_locTate A p e E hE (ι ρ) (ι σ)⟩

/-- **Orthogonality of global classes and global points at the places over `p`** (draft §5,
proof of `lem:kcost`, `splitglobal.tex` l.489–501). Let `f : I → (K → ℂ_p)` represent each place
of `K` over `p` exactly once. Then the image `W` of the classes unramified outside `S` in
`∏ᵢ H¹(K_{f i}, T_pA) / κ(A(K_{f i}))` and the span `G` of the Kummer classes of `A(K)` in
`∏ᵢ H¹(K_{f i}, T_pA)` satisfy `rank W + rank G ≤ [K : ℚ] dim A`.

Rationally, write `V = V_pA` and `H¹_f(K_v, V) = κ_v(A(K_v)) ⊗ ℚ_p`.
* **Local duality** (J. S. Milne, *Arithmetic Duality Theorems*, I.3.4, with the Kummer
  sequences; equivalently Bloch–Kato, Proposition 3.8 and Example 3.11): with the Weil pairing of
  a polarization, `inv_v(· ∪ ·)` pairs `H¹(K_v, V) / H¹_f` perfectly with `H¹_f`.
* **Reciprocity** (*loc. cit.*, I.6.15, from `∑_v inv_v = 0` on `Br(K)`): for `c` global and
  `Q ∈ A(K)`, `∑_{v ∣ p} inv_v(loc_v c ∪ κ_v Q) = 0`; the places `v ∤ p` contribute nothing
  rationally (`H¹(K_v, V) = 0` there, CBirkbeck on #650).
* **Local dimensions**: `dim H¹(K_v, V) = 2 g [K_v : ℚ_p]` (Tate's local Euler characteristic,
  Milne, *loc. cit.*, I.2.8, with `H⁰ = H² = 0`) and `dim H¹_f = g [K_v : ℚ_p]` (A. Mattuck,
  Ann. of Math. 62 (1955)), and `∑_{v ∣ p} [K_v : ℚ_p] = [K : ℚ]`.

So `W` lies in the annihilator of `G` under a perfect pairing between `∏_v H¹/H¹_f` and
`∏_v H¹_f`, both of dimension `g [K : ℚ]`. This needs further decomposition: the local and global
duality statements are in `Standard/TateDuality.lean` and `Standard/PoitouTate.lean` (#847). -/
theorem rank_kummerCostAt_add_rank_globalKummerAt_le [NumberField K] (S : Finset ℕ)
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ))
    (hf : ∀ σ : K →+* ℂ_[p], ∃! i, ∀ x, ‖σ x‖ = ‖f i x‖) :
    Module.rank ℤ_[p] ((unramifiedOutside p A Kb S).map (kummerCostAt p A Kb f ι)) +
        Module.rank ℤ_[p] (globalKummerAt p A f) ≤ (Module.finrank ℚ K * A.dimNat : ℕ) := by
  classical
  have : Finite I := Finite.of_injective f fun i j hij ↦
    (hf (f i)).unique (fun _ ↦ rfl) fun x ↦ by rw [hij]
  have := Fintype.ofFinite I
  have hcost : kummerCostAt p A Kb f ι = LinearMap.pi fun i ↦
      (kummerImage A (localField p (f i)) p).mkQ ∘ₗ
        (ConcreteCategory.hom (locTate (A := A) (p := p) (ι (f i)) 1)).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hcost, globalKummerAt]
  exact rank_map_kummerCost_add_rank_span_kummer_le A (bijective_completionsMap_localField p f hf)
    (fun i ↦ ι (f i)) _

/-- **Standard result.** The Kummer map and the logarithm have the same kernel on
`A(K_σ) ⊗ ℤ_p`, up to torsion: for a finitely supported family of `ℤ_p`-coefficients `c` on
`A(K_σ)`, the class `∑ c(y) κ(y) ∈ H¹(G_{K_σ}, T_pA)` is torsion exactly when
`∑ c(y) log(y) = 0`, for the logarithm `u` of `A(ℂ_p)` in an origin chart. `K` is a number
field, so `K_σ` is a finite extension of `ℚ_p`; over `ℂ_p` itself all Kummer classes vanish.

The Kummer map extends to an injection of `A(K_σ)^∧_p` into `H¹(G_{K_σ}, T_pA)` (the Kummer
sequences; Milne, *Arithmetic Duality Theorems*, I.3), and `log` extends to a `ℤ_p`-linear map
`A(K_σ)^∧_p → Lie A ⊗ K_σ` whose kernel is the finite torsion subgroup and whose image is a
lattice (A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of Math. 62 (1955),
92–119; N. Bourbaki, *Lie Groups and Lie Algebras*, III §7.6). Together: Bloch–Kato,
*L-functions and Tamagawa numbers of motives*, Example 3.11, where `H¹_f = A(K_σ) ⊗ ℚ_p ≅ Lie`.
Here compactness gives a point representing both linear combinations. Its Kummer class
vanishes only if the point admits rational division by all powers of `p`, and the logarithm
has torsion kernel on the local points. -/
theorem kummer_torsion_iff_log [NumberField K] (σ : K →+* ℂ_[p]) (O : AV.OriginChart A)
    (u : O.Logarithm (EmbCp p σ)) (c : A.Point (localField p σ) →₀ ℤ_[p]) :
    (∃ m : ℕ, m ≠ 0 ∧ m • (c.sum fun y a ↦ a • kummer A (localField p σ) p y) = 0) ↔
      (c.sum fun y a ↦ (a : ℚ_[p]) • u.log (A.map (localFieldEmb p σ) y)) = 0 := by
  obtain ⟨P, hκ, hlog⟩ := exists_kummer_log_representative σ O u c
  rw [hκ, hlog]
  constructor
  · rintro ⟨m, hm, h⟩
    rw [← map_nsmul] at h
    have hz := log_eq_zero_of_kummer_eq_zero σ O u _ h
    rw [map_nsmul, map_nsmul] at hz
    exact nsmul_right_injective hm (hz.trans (smul_zero m).symm)
  · intro h
    obtain ⟨m, hm, hP⟩ := exists_nsmul_eq_zero_of_log_localField_eq_zero σ O u P h
    exact ⟨m, hm, by rw [← map_nsmul, hP, map_zero]⟩

/-- The rank of the span of the local Kummer classes of global points is the dimension of the
log image `ℒ_p(A/K)`: by `kummer_torsion_iff_log` the two maps have the same rational kernel. -/
theorem rank_globalKummerAt_eq [NumberField K] (O : AV.OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    Module.rank ℤ_[p] (globalKummerAt p A (fun σ : K →+* ℂ_[p] ↦ σ)) =
      Module.rank ℚ_[p] (defectLogSpace p A O u) := by
  classical
  let _ (σ : K →+* ℂ_[p]) : Module ℤ_[p] (EmbCp p σ) :=
    Module.compHom _ (algebraMap ℤ_[p] ℚ_[p])
  have _ (σ : K →+* ℂ_[p]) : IsScalarTower ℤ_[p] ℚ_[p] (EmbCp p σ) :=
    ⟨fun a b x ↦ by
      rw [show a • b = algebraMap ℤ_[p] ℚ_[p] a * b from Algebra.smul_def a b, mul_smul]
      rfl⟩
  let α : A.Point K → ∀ σ : K →+* ℂ_[p], continuousCohomology 1 (tateRep A (localField p σ) p) :=
    fun P σ ↦ kummer A (localField p σ) p (A.map (Algebra.ofId K (localField p σ)) P)
  let lt := AV.OriginChart.logTuple u
  have hσ (c : A.Point K →₀ ℤ_[p]) (σ : K →+* ℂ_[p]) :
      Finsupp.linearCombination ℤ_[p] (⇑lt) c σ = 0 ↔
        ∃ m : ℕ, m ≠ 0 ∧ m • Finsupp.linearCombination ℤ_[p] α c σ = 0 := by
    have h := kummer_torsion_iff_log (A := A) σ O (u σ)
      (c.mapDomain (A.map (Algebra.ofId K (localField p σ))))
    rw [Finsupp.sum_mapDomain_index
        (h := fun y (a : ℤ_[p]) ↦ a • kummer A (localField p σ) p y)
        (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_mapDomain_index
        (h := fun y (a : ℤ_[p]) ↦ (a : ℚ_[p]) • (u σ).log (A.map (localFieldEmb p σ) y))
        (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])] at h
    have e1 : Finsupp.linearCombination ℤ_[p] α c σ = c.sum fun P a ↦
        a • kummer A (localField p σ) p (A.map (Algebra.ofId K (localField p σ)) P) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      rfl
    have e2 : Finsupp.linearCombination ℤ_[p] (⇑lt) c σ = c.sum fun P a ↦ (a : ℚ_[p]) •
        (u σ).log (A.map (localFieldEmb p σ) (A.map (Algebra.ofId K (localField p σ)) P)) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← A.map_comp, Subsingleton.elim ((localFieldEmb p σ).comp
        (Algebra.ofId K (localField p σ))) (Algebra.ofId K (EmbCp p σ))]
      rfl
    rw [e1, e2]
    exact h.symm
  have hK (c : A.Point K →₀ ℤ_[p]) :
      Finsupp.linearCombination ℤ_[p] (⇑lt) c = 0 ↔
        ∃ m : ℕ, m ≠ 0 ∧ m • Finsupp.linearCombination ℤ_[p] α c = 0 := by
    rw [funext_iff]
    simp only [Pi.zero_apply, hσ]
    constructor
    · intro h
      choose m hm0 hm using h
      refine ⟨∏ σ, m σ, Finset.prod_ne_zero_iff.2 fun σ _ ↦ hm0 σ, funext fun σ ↦ ?_⟩
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ σ)
      rw [Pi.smul_apply, Pi.zero_apply, hk, mul_comm, mul_smul, hm σ, smul_zero]
    · rintro ⟨m, hm0, hm⟩ σ
      exact ⟨m, hm0, by rw [← Pi.smul_apply, hm, Pi.zero_apply]⟩
  have h1 : globalKummerAt p A (fun σ : K →+* ℂ_[p] ↦ σ) =
      LinearMap.range (Finsupp.linearCombination ℤ_[p] α) := by
    rw [Finsupp.range_linearCombination]
    rfl
  rw [h1, rank_range_eq_of_ker _ _ hK, Finsupp.range_linearCombination, rank_span_padicInt_eq,
    defectLogSpace, AV.OriginChart.logSpace, AV.MordellWeil.range_extend]

/-- The bound of `rank_kummerCostAt_add_rank_globalKummerAt_le` over all embeddings: several
embeddings over one place give isomorphic components (`exists_linearEquiv_locTate`). -/
theorem rank_kummerCost_add_rank_globalKummerAt_le [NumberField K] (S : Finset ℕ)
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ)) :
    Module.rank ℤ_[p] ((unramifiedOutside p A Kb S).map (kummerCost p A Kb ι)) +
        Module.rank ℤ_[p] (globalKummerAt p A (fun σ : K →+* ℂ_[p] ↦ σ)) ≤
      (Module.finrank ℚ K * A.dimNat : ℕ) := by
  classical
  let s : Setoid (K →+* ℂ_[p]) :=
    ⟨fun ρ σ ↦ ∀ x, ‖ρ x‖ = ‖σ x‖,
      ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h h' x ↦ (h x).trans (h' x)⟩⟩
  let f : Quotient s → (K →+* ℂ_[p]) := Quotient.out
  have hrep (σ : K →+* ℂ_[p]) : ∀ x, ‖f (Quotient.mk s σ) x‖ = ‖σ x‖ :=
    Quotient.mk_out (s := s) σ
  have hf (σ : K →+* ℂ_[p]) : ∃! i, ∀ x, ‖σ x‖ = ‖f i x‖ :=
    ⟨Quotient.mk s σ, fun x ↦ (hrep σ x).symm, fun i hi ↦
      (Quotient.out_eq i).symm.trans (Quotient.sound fun x ↦ (hi x).symm)⟩
  choose e he using fun σ ↦ exists_linearEquiv_locTate (A := A) ι (hrep σ)
  refine le_trans (add_le_add ?_ ?_) (rank_kummerCostAt_add_rank_globalKummerAt_le f S ι hf)
  · let π : (∀ σ : K →+* ℂ_[p], continuousCohomology 1 (tateRep A (localField p σ) p) ⧸
        kummerImage A (localField p σ) p) →ₗ[ℤ_[p]]
        ∀ i, continuousCohomology 1 (tateRep A (localField p (f i)) p) ⧸
          kummerImage A (localField p (f i)) p :=
      LinearMap.pi fun i ↦ LinearMap.proj (f i)
    have hmap : (unramifiedOutside p A Kb S).map (kummerCostAt p A Kb f ι) =
        ((unramifiedOutside p A Kb S).map (kummerCost p A Kb ι)).map π :=
      Submodule.map_comp _ _ _
    rw [hmap]
    refine rank_le_rank_map π _ fun x hx h0 ↦ ?_
    obtain ⟨c, -, rfl⟩ := Submodule.mem_map.1 hx
    funext σ
    have h1 : kummerCost p A Kb ι c (f (Quotient.mk s σ)) = 0 := congrFun h0 (Quotient.mk s σ)
    rw [kummerCost, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h1
    rw [Pi.zero_apply, kummerCost, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (ConcreteCategory.hom (locTate (A := A) (p := p) (ι σ) 1)) c ∈
      kummerImage A (localField p σ) p
    rw [← (he σ).2 c, ← (he σ).1]
    exact Submodule.mem_map_of_mem h1
  · let π : (∀ σ : K →+* ℂ_[p], continuousCohomology 1 (tateRep A (localField p σ) p)) →ₗ[ℤ_[p]]
        ∀ i, continuousCohomology 1 (tateRep A (localField p (f i)) p) :=
      LinearMap.pi fun i ↦ LinearMap.proj (f i)
    have hmap : globalKummerAt p A f = (globalKummerAt p A (fun σ : K →+* ℂ_[p] ↦ σ)).map π := by
      simp only [globalKummerAt, Submodule.map_span, ← Set.range_comp]
      rfl
    have hcomp (x) (hx : x ∈ globalKummerAt p A (fun σ : K →+* ℂ_[p] ↦ σ))
        (σ : K →+* ℂ_[p]) : x σ = e σ (x (f (Quotient.mk s σ))) := by
      induction hx using Submodule.span_induction generalizing σ with
      | mem x hx =>
        obtain ⟨P, rfl⟩ := hx
        change kummer A (localField p σ) p _ = e σ (kummer A (localField p (f _)) p _)
        rw [← locTate_globalKummer (ι σ) P, ← locTate_globalKummer (ι (f _)) P, (he σ).2]
      | zero => rw [Pi.zero_apply, Pi.zero_apply, (e σ).map_zero]
      | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx σ, hy σ, (e σ).map_add]
      | smul a x _ hx => exact (congrArg (a • ·) (hx σ)).trans ((e σ).map_smul a _).symm
    rw [hmap]
    refine rank_le_rank_map π _ fun x hx h0 ↦ ?_
    funext σ
    have h1 : x (f (Quotient.mk s σ)) = 0 := congrFun h0 (Quotient.mk s σ)
    exact (hcomp x hx σ).trans ((congrArg (e σ) h1).trans (e σ).map_zero)

end Reduction

/-- **The abstract core of Lemma 5.3** (draft §5, `lem:kcost`, `splitglobal.tex` l.483–508).
For an abelian variety `A` over a number field `K` and a finite set `S` of rational primes, the
classes of `G_{K,S}` have image of rank at most `δ_p(A/K)` in
`∏_{v ∣ p} H¹(K_v, T_pA) / κ_v(A(K_v))`.

Proof sketch (CBirkbeck, #650). Work rationally. Write `⟨a, b⟩_v = inv_v (a ∪ b)` with the Weil
pairing of `A` and `A^∨`.
* **Local duality** (J. S. Milne, *Arithmetic Duality Theorems*, I.3.4, with the Kummer
  sequences): at `v ∣ p`, `⟨·,·⟩_v` pairs `H¹(K_v, V_pA) / κ_v(A(K_v) ⊗ ℚ_p)` perfectly with
  `κ_v(A^∨(K_v) ⊗ ℚ_p) ≅ A^∨(K_v) ⊗ ℚ_p`.
* **Reciprocity against global points** (*loc. cit.*, I.6.15, from `∑_v inv_v = 0` on
  `Br(K)`): `∑_v ⟨loc_v c, κ_v Q⟩_v = 0` for `c` unramified outside `S` and `Q ∈ A^∨(K)`.
  Rationally only the `v ∣ p` contribute. At `v ∤ p` the group `A^∨(K_v)^∧_p` is finite, and
  `H¹(K_v, V_p) = 0` at infinite `v`. At the good `v ∉ S` both classes are unramified, so every
  level pairs to zero there.

So the image lies in the annihilator of `A^∨(K) ⊗ ℚ_p` in `⊕_{v ∣ p} (A^∨(K_v) ⊗ ℚ_p)^*`. By
the local logarithm, the image of `A^∨(K) ⊗ ℚ_p` in `⊕_{v ∣ p} A^∨(K_v) ⊗ ℚ_p` has dimension
`dim ℒ_p(A^∨/K)`. Its annihilator therefore has dimension `δ_p(A^∨/K) = δ_p(A/K)`, by isogeny
invariance (`A^∨` is isogenous to `A`). -/
theorem rank_kummerCost_le [NumberField K] (S : Finset ℕ)
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ))
    (O : AV.OriginChart A) (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    Module.rank ℤ_[p] ((unramifiedOutside p A Kb S).map (kummerCost p A Kb ι)) ≤
      (defect p A O u).toNat := by
  have hD := rank_kummerCost_add_rank_globalKummerAt_le S ι (A := A)
  rw [rank_globalKummerAt_eq O u] at hD
  set n := Module.finrank ℚ K * A.dimNat
  obtain ⟨w, hw⟩ := Cardinal.lt_aleph0.1
    ((self_le_add_right _ _).trans hD |>.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨l, hl⟩ := Cardinal.lt_aleph0.1
    ((self_le_add_left _ _).trans hD |>.trans_lt (Cardinal.natCast_lt_aleph0))
  rw [hw, hl] at hD
  have hD' : w + l ≤ n := by exact_mod_cast hD
  have hfin : Module.finrank ℚ_[p] (defectLogSpace p A O u) = l := by
    rw [Module.finrank, hl, Cardinal.toNat_natCast]
  rw [hw, defect, hfin, Int.toNat_sub]
  exact_mod_cast (show w ≤ n - l by omega)

end SectionConjecture.Standard
