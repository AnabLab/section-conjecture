import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # A uniform exponent for conjugation over finitely generated fields -/

namespace SectionConjecture.Standard.KummerImage

/-- If a permutation `p` of the `K`-embeddings `L →ₐ[K] M` acts as postcomposition with `σ`,
then `p ^ n` acts as postcomposition with `σ ^ n`. -/
private theorem perm_pow_apply_eq {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (σ : M ≃ₐ[K] M) (p : Equiv.Perm (L →ₐ[K] M))
    (hp : ∀ (f : L →ₐ[K] M) (a : L), p f a = σ (f a))
    (n : ℕ) (f : L →ₐ[K] M) (a : L) :
    (p ^ n) f a = (σ ^ n) (f a) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Equiv.Perm.one_apply, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, hp, ih]

/-- For a finite extension `L / K` and an extension `M / L`, there is a uniform positive exponent
`d` such that the `d`-th power of every `K`-automorphism of `M` fixes the image of `L` pointwise.
One can take `d` to be the order of the group of permutations of the finite set `L →ₐ[K] M`.
No separability or normality assumption is needed. -/
theorem exists_uniform_fixing_power (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] :
    ∃ d : ℕ, 0 < d ∧ ∀ σ : M ≃ₐ[K] M, ∀ a : L,
      (σ ^ d) (algebraMap L M a) = algebraMap L M a := by
  refine ⟨Nat.card (Equiv.Perm (L →ₐ[K] M)), Nat.card_pos, fun σ a => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (L →ₐ[K] M),
      ∀ (f : L →ₐ[K] M) (a : L), p f a = σ (f a) :=
    ⟨AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[K] L) σ, fun _ _ => rfl⟩
  have hone : p ^ Nat.card (Equiv.Perm (L →ₐ[K] M)) = 1 := pow_card_eq_one'
  have h := perm_pow_apply_eq σ p hp (Nat.card (Equiv.Perm (L →ₐ[K] M)))
    (IsScalarTower.toAlgHom K L M) a
  rw [hone, Equiv.Perm.one_apply] at h
  exact h.symm


open IntermediateField

/-- An algebraic extension of the coefficient field embeds into the ambient field with the
transcendence variables held fixed. -/
private theorem exists_rational_function_embedding
    {K E Ω ι : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [Algebra.IsAlgebraic K E] {x : ι → Ω} (hx : AlgebraicIndependent K x)
    (i : E →ₐ[K] Ω) :
    ∃ (G : IntermediateField K Ω) (e : FractionRing (MvPolynomial ι E) ≃+* G),
      (∀ a : E,
        (e (algebraMap (MvPolynomial ι E) _ (MvPolynomial.C a)) : Ω) = i a) ∧
      (∀ s : ι,
        (e (algebraMap (MvPolynomial ι E) _ (MvPolynomial.X s)) : Ω) = x s) := by
  let : Algebra E Ω := i.toAlgebra
  have : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  let G := IntermediateField.adjoin E (Set.range x)
  let e := (hx.extendScalars E).aevalEquivField
  refine ⟨G.restrictScalars K, e.toRingEquiv, fun a => ?_, fun s => ?_⟩
  · change (e (algebraMap _ _ (MvPolynomial.C a)) : Ω) = i a
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_C]
    rfl
  · change (e (algebraMap _ _ (MvPolynomial.X s)) : Ω) = x s
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

/-- Over a finitely generated field, conjugating embeddings of an algebraic extension can be done
by an automorphism whose uniformly bounded power fixes the finitely generated field. -/
theorem exists_uniform_conjugation {k K M Ω : Type}
    [Field k] [Field K] [Field M] [Field Ω] [Algebra k M] [Algebra K M]
    [Algebra M Ω] [Algebra K Ω] [IsScalarTower K M Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic M Ω] [Algebra k K] [IsScalarTower k K M]
    (hM : (⊤ : IntermediateField k M).FG) :
    ∃ d : ℕ, 0 < d ∧ ∀ (E : Type) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
      (i j : E →ₐ[K] Ω), ∃ σ : Ω ≃ₐ[K] Ω,
        (∀ a, σ (i a) = j a) ∧
        ∀ a : M, (σ ^ d) (algebraMap M Ω a) = algebraMap M Ω a := by
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K M
  let F := IntermediateField.adjoin K (Set.range ((↑) : S → M))
  have : Algebra.IsAlgebraic F M := hS.isAlgebraic_field
  have : IsScalarTower k F M := IsScalarTower.to₁₃₄ k K F M
  have hFG : (⊤ : IntermediateField F M).FG :=
    FG.of_restrictScalars (K := k) (by rwa [IntermediateField.restrictScalars_top])
  have : Algebra.EssFiniteType F M := IntermediateField.fg_top_iff.mp hFG
  have : FiniteDimensional F M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F M Ω
  obtain ⟨d, hd, hfix⟩ := exists_uniform_fixing_power F M Ω
  refine ⟨d, hd, ?_⟩
  intro E _ _ _ i j
  let x : S → Ω := fun s => algebraMap M Ω (s : M)
  have hx : AlgebraicIndependent K x :=
    (AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom K M Ω)
      (IsScalarTower.toAlgHom K M Ω).injective).mpr hS.1
  obtain ⟨G, e, he, heX⟩ := exists_rational_function_embedding hx i
  obtain ⟨H, f, hf, hfX⟩ := exists_rational_function_embedding hx j
  have closure_of_contains_variables (L : IntermediateField K Ω)
      (hL : ∀ s : S, x s ∈ L) : IsAlgClosure L Ω := by
    have hle : F.map (IsScalarTower.toAlgHom K M Ω) ≤ L := by
      change (IntermediateField.adjoin K _).map _ ≤ L
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact hL s
    let l : F →ₐ[K] L := (IsScalarTower.toAlgHom K F Ω).codRestrict L.toSubalgebra fun a =>
      hle ⟨a, a.2, rfl⟩
    let : Algebra F L := l.toAlgebra
    have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) L⟩
  have : IsAlgClosure G Ω :=
    closure_of_contains_variables G fun s => heX s ▸ (e (algebraMap _ _ (MvPolynomial.X s))).2
  have : IsAlgClosure H Ω :=
    closure_of_contains_variables H fun s => hfX s ▸ (f (algebraMap _ _ (MvPolynomial.X s))).2
  let τ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.trans f)
  have hτ (r : FractionRing (MvPolynomial S E)) : τ (e r : Ω) = (f r : Ω) := by
    change τ (algebraMap G Ω (e r)) = algebraMap H Ω (f r)
    rw [show τ = IsAlgClosure.equivOfEquiv Ω Ω (e.symm.trans f) from rfl,
      IsAlgClosure.equivOfEquiv_algebraMap]
    simp
  have hi (a : E) : τ (i a) = j a := by
    rw [← he a, ← hf a]
    exact hτ _
  have hxτ (s : S) : τ (x s) = x s :=
    (congrArg τ (heX s).symm).trans ((hτ _).trans (hfX s))
  let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := τ) fun a => by
    simpa only [AlgHom.commutes] using hi (algebraMap K E a)
  have hσF : σ.toAlgHom.comp (IsScalarTower.toAlgHom K F Ω) =
      IsScalarTower.toAlgHom K F Ω :=
    IntermediateField.adjoin_algHom_ext K fun a ha => by
      obtain ⟨s, rfl⟩ := ha
      exact hxτ s
  let σF : Ω ≃ₐ[F] Ω := AlgEquiv.ofRingEquiv (f := τ) fun a =>
    DFunLike.congr_fun hσF a
  refine ⟨σ, hi, fun a => ?_⟩
  change ((AlgEquiv.restrictScalarsHom K σF ^ d) : Ω ≃ₐ[K] Ω) (algebraMap M Ω a) = _
  rw [← map_pow]
  exact hfix σF a

end SectionConjecture.Standard.KummerImage
