import SectionConjecture.Standard.TateDuality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import SectionConjecture.Standard.GlobalEulerProduct

/-! # Embeddings of a number field through its finite and archimedean factors -/

noncomputable section

namespace SectionConjecture.Standard.BrauerSupport

open TensorProduct

noncomputable section

private def factorAlgHom {K I C : Type} [CommRing K] [CommRing C] [Algebra K C]
    {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (z : Σ i, A i →ₐ[K] C) : (∀ i, A i) →ₐ[K] C :=
  z.2.comp (Pi.evalAlgHom K A z.1)

private theorem bijective_factorAlgHom {K I C : Type} [CommRing K] [CommRing C] [IsDomain C]
    [Algebra K C] [Finite I] {A : I → Type} [∀ i, CommRing (A i)]
    [∀ i, Algebra K (A i)] : Function.Bijective (factorAlgHom (K := K) (A := A) (C := C)) := by
  classical
  constructor
  · rintro ⟨i, f⟩ ⟨j, g⟩ h
    have hij : i = j := by
      by_contra hn
      have he := DFunLike.congr_fun h (Pi.single i (1 : A i))
      change f (Pi.single i (1 : A i) i) = g (Pi.single i (1 : A i) j) at he
      simp [Ne.symm hn] at he
    subst j
    apply congrArg (Sigma.mk i)
    apply AlgHom.ext
    intro x
    have he := DFunLike.congr_fun h (Pi.single i x)
    change f (Pi.single i x i) = g (Pi.single i x i) at he
    simpa using he
  · intro f
    let s : PrimeSpectrum (∀ i, A i) := ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩
    obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq s
    let pr := Pi.evalAlgHom K A i
    have hpr : Function.Surjective pr := Function.surjective_eval i
    have hker : RingHom.ker pr.toRingHom ≤ RingHom.ker f.toRingHom := by
      intro x hx
      change x ∈ s.asIdeal
      rw [← hq]
      change pr x ∈ q.asIdeal
      rw [show pr x = 0 from RingHom.mem_ker.mp hx]
      exact q.asIdeal.zero_mem
    exact ⟨⟨i, AlgHom.liftOfSurjective pr hpr f hker⟩, AlgHom.liftOfSurjective_comp pr hpr f hker⟩

local instance ratScalarTower (A B : Type) [Field A] [CharZero A] [Field B] [CharZero B]
    [Algebra A B] : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap A B) x).symm

/-- The embeddings of the completions at `ℓ` into a separable closure of `ℚ_ℓ` enumerate the
embeddings of `L` into that closure, as used in the local terms of Brauer reciprocity. -/
theorem bijective_padic_embeddings (L : Type) [Field L] [NumberField L] (ℓ : Nat.Primes)
    {I : Type} [Finite I] (F : I → Type) [∀ i, Field (F i)] [∀ i, CharZero (F i)]
    [∀ i, Algebra L (F i)] [∀ i, Algebra ℚ_[ℓ.val] (F i)]
    (h : Function.Bijective (padicCompletionsMap ℓ.val L F)) :
    Function.Bijective (fun z : Σ i : I, F i →ₐ[ℚ_[ℓ.val]] SeparableClosure ℚ_[ℓ.val] ↦
      (z.2.toRingHom.comp (algebraMap L (F z.1))).toRatAlgHom) := by
  let K := ℚ_[ℓ.val]
  let C := SeparableClosure K
  let g : K ⊗[ℚ] L →ₐ[K] (∀ i, F i) :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K (∀ i, F i))
      (AlgHom.pi fun i ↦ (algebraMap L (F i)).toRatAlgHom)
  have hg (z : K ⊗[ℚ] L) : g z = padicCompletionsMap ℓ.val L F z := by
    induction z using TensorProduct.inductionOn with
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  let e := AlgEquiv.ofBijective g ((funext hg : ⇑g = _) ▸ h)
  let equiv := (AlgEquiv.arrowCongr e.symm (AlgEquiv.refl : C ≃ₐ[K] C)).trans
    (Algebra.TensorProduct.liftEquivRight ℚ K L C).symm
  have he (z : Σ i : I, F i →ₐ[K] C) : equiv (factorAlgHom z) =
      (z.2.toRingHom.comp (algebraMap L (F z.1))).toRatAlgHom := by
    apply AlgHom.ext
    intro x
    change z.2 (g ((1 : K) ⊗ₜ[ℚ] x) z.1) = z.2 (algebraMap L (F z.1) x)
    change z.2 (algebraMap K (F z.1) 1 * algebraMap L (F z.1) x) = _
    rw [map_one, one_mul]
  exact (funext he : (fun z ↦ equiv (factorAlgHom z)) = _) ▸
    equiv.bijective.comp bijective_factorAlgHom

end

end SectionConjecture.Standard.BrauerSupport

namespace SectionConjecture.Standard.BrauerSupport

open NumberField

/-- The nonreal complex embeddings modulo complex conjugation. -/
abbrev ArchComplexPlaces (L : Type) [Field L] := {w : InfinitePlace L // w.IsComplex}

noncomputable instance (L : Type) [Field L] [NumberField L] :
    Fintype (ArchComplexPlaces L) :=
  Fintype.ofFinite _

/-- Pick the complex embedding associated to the infinite place. -/
def archComplexRep (L : Type) [Field L] [CharZero L] (w : ArchComplexPlaces L) : L →ₐ[ℚ] ℂ :=
  w.val.embedding.toRatAlgHom

/-- Index the archimedean factors by real embeddings and conjugate pairs of nonreal embeddings. -/
abbrev ArchIndex (L : Type) [Field L] [CharZero L] :=
  (L →ₐ[ℚ] ℝ) ⊕ ArchComplexPlaces L

/-- The archimedean factor at a real or complex place. -/
def ArchField (L : Type) [Field L] [CharZero L] : ArchIndex L → Type
  | .inl _ => ℝ
  | .inr _ => ℂ

instance (L : Type) [Field L] [CharZero L] (i : ArchIndex L) : Field (ArchField L i) :=
  match i with
  | .inl _ => inferInstanceAs (Field ℝ)
  | .inr _ => inferInstanceAs (Field ℂ)

instance (L : Type) [Field L] [CharZero L] (i : ArchIndex L) : CharZero (ArchField L i) :=
  match i with
  | .inl _ => inferInstanceAs (CharZero ℝ)
  | .inr _ => inferInstanceAs (CharZero ℂ)

instance (L : Type) [Field L] [CharZero L] (i : ArchIndex L) : Algebra ℝ (ArchField L i) :=
  match i with
  | .inl _ => inferInstanceAs (Algebra ℝ ℝ)
  | .inr _ => inferInstanceAs (Algebra ℝ ℂ)

instance archAlgebra (L : Type) [Field L] [CharZero L] (i : ArchIndex L) :
    Algebra L (ArchField L i) :=
  match i with
  | .inl σ => σ.toRingHom.toAlgebra
  | .inr w => (archComplexRep L w).toRingHom.toAlgebra

instance (L : Type) [Field L] [CharZero L] (i : ArchIndex L) :
    FiniteDimensional ℝ (ArchField L i) :=
  match i with
  | .inl _ => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | .inr _ => inferInstanceAs (FiniteDimensional ℝ ℂ)

private def realPlaceEquiv (L : Type) [Field L] [CharZero L] :
    (L →ₐ[ℚ] ℝ) ≃ {w : InfinitePlace L // w.IsReal} := by
  let realEmbedding (σ : L →ₐ[ℚ] ℝ) : L →+* ℂ :=
    Complex.ofRealHom.comp σ.toRingHom
  have realEmbedding_isReal (σ : L →ₐ[ℚ] ℝ) :
      ComplexEmbedding.IsReal (realEmbedding σ) := by
    refine ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => ?_)
    exact Complex.conj_ofReal (σ x)
  refine
    { toFun := fun σ => ⟨InfinitePlace.mk (realEmbedding σ),
        InfinitePlace.isReal_mk_iff.mpr (realEmbedding_isReal σ)⟩
      invFun := fun w => (InfinitePlace.embedding_of_isReal w.prop).toRatAlgHom
      left_inv := fun σ => ?_
      right_inv := fun w => ?_ }
  · ext1 x
    apply Complex.ofReal_injective
    exact (InfinitePlace.embedding_of_isReal_apply
      (InfinitePlace.isReal_mk_iff.mpr (realEmbedding_isReal σ)) x).trans
      (RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal (realEmbedding_isReal σ)) x)
  · apply Subtype.ext
    have hh : realEmbedding ((InfinitePlace.embedding_of_isReal w.prop).toRatAlgHom) =
        w.val.embedding :=
      RingHom.ext (InfinitePlace.embedding_of_isReal_apply w.prop)
    exact (congrArg InfinitePlace.mk hh).trans (InfinitePlace.mk_embedding w.val)

private def realClosureEquiv : SeparableClosure ℝ ≃ₐ[ℝ] ℂ := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  exact IsSepClosure.equiv ℝ (SeparableClosure ℝ) ℂ

private def complexHomEquiv : Fin 2 ≃ (ℂ →ₐ[ℝ] SeparableClosure ℝ) := by
  let e : (ℂ →ₐ[ℝ] ℂ) ≃ (ℂ →ₐ[ℝ] SeparableClosure ℝ) :=
    AlgEquiv.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) realClosureEquiv.symm
  let pick (i : Fin 2) : ℂ →ₐ[ℝ] ℂ :=
    if i = 0 then AlgHom.id ℝ ℂ else Complex.conjAe.toAlgHom
  have hne : AlgHom.id ℝ ℂ ≠ Complex.conjAe.toAlgHom := by
    intro h
    have hI := AlgHom.congr_fun h Complex.I
    change Complex.I = (starRingEnd ℂ) Complex.I at hI
    have him := congrArg Complex.im (hI.trans Complex.conj_I)
    norm_num at him
  refine (Equiv.ofBijective pick ⟨?_, ?_⟩).trans e
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [pick, hne, Ne.symm hne]
  · intro f
    rcases Complex.real_algHom_eq_id_or_conj f with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private def archIndexEquiv (L : Type) [Field L] [NumberField L] :
    mixedEmbedding.index L ≃ (Σ i : ArchIndex L, ArchField L i →ₐ[ℝ] SeparableClosure ℝ) :=
  letI : Unique (ℝ →ₐ[ℝ] SeparableClosure ℝ) :=
    ⟨⟨Algebra.ofId _ _⟩, fun _ => Subsingleton.elim _ _⟩
  (Equiv.sumCongr
    ((realPlaceEquiv L).symm.trans
      (Equiv.sigmaUnique (L →ₐ[ℚ] ℝ) (fun _ => ℝ →ₐ[ℝ] SeparableClosure ℝ)).symm)
    (Equiv.sigmaEquivProdOfEquiv (fun _ : ArchComplexPlaces L => complexHomEquiv.symm)).symm).trans
    (Equiv.sumSigmaDistrib (fun i : ArchIndex L => ArchField L i →ₐ[ℝ] SeparableClosure ℝ)).symm

/-- Restricting the real and complex factors' embeddings gives each number field embedding
into the separable closure of the reals exactly once. -/
theorem archComposition_bijective (L : Type) [Field L] [NumberField L] :
    Function.Bijective (fun z : Σ i : ArchIndex L, ArchField L i →ₐ[ℝ] SeparableClosure ℝ =>
      (z.2.toRingHom.comp (algebraMap L (ArchField L z.1))).toRatAlgHom) := by
  let e := archIndexEquiv L
  let t : (L →+* ℂ) ≃ (L →ₐ[ℚ] SeparableClosure ℝ) :=
    (RingHom.equivRatAlgHom L ℂ).trans
      (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[ℚ] L)
        realClosureEquiv.symm.toRingEquiv.toRatAlgEquiv)
  let f (z : Σ i : ArchIndex L, ArchField L i →ₐ[ℝ] SeparableClosure ℝ) :
      L →ₐ[ℚ] SeparableClosure ℝ :=
    (z.2.toRingHom.comp (algebraMap L (ArchField L z.1))).toRatAlgHom
  have ht : f ∘ e = t ∘ mixedEmbedding.indexEquiv L := by
    funext j
    rcases j with w | ⟨w, j⟩
    · ext1 x
      apply realClosureEquiv.injective
      change realClosureEquiv (algebraMap ℝ (SeparableClosure ℝ)
          (InfinitePlace.embedding_of_isReal w.prop x)) =
        realClosureEquiv (realClosureEquiv.symm (w.val.embedding x))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      exact InfinitePlace.embedding_of_isReal_apply w.prop x
    · fin_cases j <;> ext1 x <;> rfl
  have hf : Function.Bijective (f ∘ e) :=
    ht ▸ t.bijective.comp (mixedEmbedding.indexEquiv L).bijective
  have he : (f ∘ e) ∘ e.symm = f := funext fun z => congrArg f (e.apply_symm_apply z)
  exact (congrArg Function.Bijective he).mp (hf.comp e.symm.bijective)

end SectionConjecture.Standard.BrauerSupport
