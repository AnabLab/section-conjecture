import SectionConjecture.Standard.BrauerReciprocity
import SectionConjecture.Standard.PadicReduction
import SectionConjecture.NumberField.SemilocalPadic

/-!
# Finite places and cyclotomic coefficients in global reciprocity

Construct the local factors away from the specified prime and identify the local
invariants of each level of a global cyclotomic class. This supplies the two comparisons
for the isotropy argument of `splitglobal.tex`, lines 348–375.
-/

noncomputable section

open TauCeti TauCeti.ClassFieldTheory CategoryTheory ContCohomology TensorProduct

namespace SectionConjecture.Standard

section Places

open IsDedekindDomain NumberField
open scoped ValuativeRel

/-- The factors of `ℚ_ℓ ⊗_ℚ L` are the completions at the places over `ℓ`.
Their residue fields have characteristic `ℓ`, and the maps from `L` extend to maps
of algebraic closures. These are the factors used in the localization in
`splitglobal.tex`, lines 348–375. -/
theorem exists_complete_factors (L Lb : Type) [Field L] [NumberField L] [Field Lb]
    [Algebra L Lb] [IsAlgClosure L Lb] (q : Nat.Primes) :
    ∃ V : BrauerFactors L Lb q,
      ∀ i (p : ℕ), Nat.Prime p → p ≠ q.val → (p : 𝓀[V.F i]) ≠ 0 := by
  let ℓ := q.val
  have : Fact ℓ.Prime := ⟨q.property⟩
  let I := {v : HeightOneSpectrum (𝓞 L) // v.asIdeal.LiesOver (Semilocal.padicPrime ℓ).asIdeal}
  let F (i : I) := i.1.adicCompletion L
  let _ (i : I) : Algebra ℚ_[ℓ] (F i) := (Semilocal.padicToCompletion ℓ L i).toAlgebra
  have : Finite I := HeightOneSpectrum.finite_liesOver (𝓞 L) _
  refine ⟨⟨I, F, fun i ↦ IsAlgClosed.lift, ?_⟩, ?_⟩
  · let f : ℚ_[ℓ] ⊗[ℚ] L →ₐ[ℚ] (∀ i, F i) := AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[ℓ] (F i)).toRatAlgHom
        (algebraMap L (F i)).toRatAlgHom
    let e := (Algebra.TensorProduct.comm ℚ ℚ_[ℓ] L).toRingEquiv.trans
      (Semilocal.padicSemilocalEquiv ℓ L).toRingEquiv
    have he (z : ℚ_[ℓ] ⊗[ℚ] L) : f z = e z := by
      induction z using TensorProduct.inductionOn with
      | tmul a x =>
        funext i
        change Semilocal.padicToCompletion ℓ L i a * algebraMap L (F i) x =
          Semilocal.padicSemilocalEquiv ℓ L (x ⊗ₜ[ℚ] a) i
        rw [Semilocal.padicSemilocalEquiv_tmul, mul_comm]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact (funext he : ⇑f = ⇑e) ▸ e.bijective
  · intro i p hp hne hz
    change (p : 𝓀[F i]) = 0 at hz
    let _ : i.1.asIdeal.LiesOver (Semilocal.padicPrime ℓ).asIdeal := i.2
    let e := i.1.residueFieldEquivAdicCompletion (K := L)
    have hq : (p : 𝓞 L ⧸ i.1.asIdeal) = 0 := by
      apply e.injective
      simpa only [map_natCast, map_zero] using hz
    have hm : (p : 𝓞 L) ∈ i.1.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_natCast] using hq)
    have hr : (p : 𝓞 ℚ) ∈ (Semilocal.padicPrime ℓ).asIdeal :=
      (Ideal.mem_of_liesOver _ _ _).mpr (by simpa only [map_natCast] using hm)
    have hd : ℓ ∣ p := by
      simpa only [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
        Rat.HeightOneSpectrum.absNorm_asIdeal, Semilocal.natGenerator_padicPrime] using hr
    exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out hp).mp hd).symm

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- For a Brauer class with zero invariant away from the prime `q` and infinity,
the sum over the places above `q` has order dividing two. -/
theorem BrauerFactors.two_nsmul_invSum_eq_zero {q : Nat.Primes} (v : BrauerFactors L Lb q)
    (x : continuousCohomology 2 (globalUnitsRep L Lb))
    (hx : ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F], (q.val : 𝓀[F]) ≠ 0 →
        ∀ ι : Lb →ₐ[L] AlgebraicClosure F, brInv F (locBr ι x) = 0) :
    2 • v.invSum x = 0 := by
  classical
  choose w hw using exists_complete_factors L Lb
  let V := Function.update w q v
  have hoff (ℓ : Nat.Primes) (hℓ : ℓ ≠ q) : (V ℓ).invSum x = 0 := by
    rw [show V ℓ = w ℓ from Function.update_of_ne hℓ _ _]
    let _ := Fintype.ofFinite (w ℓ).I
    rw [BrauerFactors.invSum, finsum_eq_sum_of_fintype]
    exact Finset.sum_eq_zero fun i _ ↦ hx ((w ℓ).F i)
      (hw ℓ i q.val q.property (fun e ↦ hℓ (Subtype.ext e.symm))) ((w ℓ).ι i)
  have h := two_nsmul_finsum_brInv_eq_zero V x
  rwa [finsum_eq_single _ q hoff, show V q = v from Function.update_self _ _ _] at h

end Places

section Cyclotomic

variable (L Lb : Type) [Field L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- Projection of the cyclotomic Tate module to its `p^k`-th roots of unity, followed
by inclusion into the discrete units of the algebraic closure. -/
def globalCycloToUnits (p : ℕ) [Fact p.Prime] (k : ℕ) :
    TopRep.restrictScalarsInt.obj (globalCycloRep L Lb p) ⟶ globalUnitsRep L Lb :=
  let : TopologicalSpace (Additive Lbˣ) := ⊥
  let : DiscreteTopology (Additive Lbˣ) := ⟨rfl⟩
  TopRep.ofHom
    { toLinearMap := ((rootsOfUnity (p ^ k) Lb).subtype.toAdditive.toIntLinearMap).comp
        (PadicTateTwist.proj (p := p) (K := Lb) k).toIntLinearMap
      cont := (TateModule.isLocallyConstant_proj (p := p) (A := Additive Lbˣ) k).comp
        (fun a : TateModuleLevel p (Additive Lbˣ) k => (a : Additive Lbˣ)) |>.continuous
      isIntertwining' σ := ContinuousLinearMap.ext fun x => by
        apply (Additive.toMul (α := Lbˣ)).injective
        apply Units.ext
        exact PadicTateTwist.coe_tateModuleProj_galoisRepresentation σ x k }

variable {L Lb} {F : Type} [Field F] [CharZero F] [Algebra L F]

/-- The projection to `p^k`-th roots of unity and inclusion into the units commute
with the coefficient comparisons for localization. -/
theorem globalCycloToUnits_natural (ι : Lb →ₐ[L] AlgebraicClosure F)
    (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero ((p ^ k : ℕ) : F)] :
    (TopRep.resFunctor (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L))).map
        (globalCycloToUnits L Lb p k) ≫ unitsComparison ι =
      TopRep.resRestrictScalarsIntMap (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L))
        (cycloComparison ι) ≫ (cycloToMu F p k ≫ muToUnits F (p ^ k)) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro x
  apply (Additive.toMul (α := (SeparableClosure F)ˣ)).injective
  refine Units.ext (Subtype.ext ?_)
  let f := (Units.map (ι : Lb →* AlgebraicClosure F)).toAdditive
  change ι ↑(Additive.toMul (α := Lbˣ) (TateModule.proj k (x : PadicTateTwist p Lb))) =
    ↑(Additive.toMul (α := (AlgebraicClosure F)ˣ)
      (TateModule.proj k (TateModule.mapLinearMap f x)))
  exact congrArg (fun z : TateModuleLevel p (Additive (AlgebraicClosure F)ˣ) k =>
    (Additive.toMul (α := (AlgebraicClosure F)ˣ) z.val : AlgebraicClosure F))
    (TateModule.proj_map f (x : PadicTateTwist p Lb) k).symm

end Cyclotomic

/-- Localization commutes with the map from a global cyclotomic class to its
level-`p^k` Brauer class, including the comparison of coefficient rings. -/
theorem brInv_locBr_globalCycloToUnits
    {L Lb : Type} [Field L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]
    {F : Type} [Field F] [CharZero F] [Algebra L F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {p : ℕ} [Fact p.Prime] (ι : Lb →ₐ[L] AlgebraicClosure F)
    (y : continuousCohomology 2 (globalCycloRep L Lb p)) (k : ℕ) :
    brInv F (locBr ι (reduceCohomology (globalCycloToUnits L Lb p k) 2 y)) =
      cycloInv F p k (locCyclo ι 2 y) := by
  have : NeZero ((p ^ k : ℕ) : F) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  have h := reduceCohomology_natural _ _ (decompHom ι) (cycloComparison ι)
    (unitsComparison ι) (globalCycloToUnits_natural ι p k) 2 y
  unfold locBr
  rw [h]
  change brInv F (ContinuousCohomology.coeffMap (cycloToMu F p k ≫ muToUnits F (p ^ k)) 2
    ((ContCohomology.restrictScalarsIntEquiv (cycloRep F p) 2).symm (locCyclo ι 2 y))) = _
  rw [ContinuousCohomology.coeffMap_comp]
  rfl

end SectionConjecture.Standard
