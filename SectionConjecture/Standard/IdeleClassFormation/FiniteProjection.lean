import SectionConjecture.Standard.IdeleClassFormation.IdeleProjection
import SectionConjecture.Ported.TauCeti.NumberField.Global.Ideles.FiniteSIdeles

/-!
# Lifting S-idèles in a number field

The infinite places all occur in the real tensor factor. For the finite places we
extend the prescribed semilocal units by 1 at each prime outside S. Hence the
projection from the full idèles is surjective even when restricted to idèles
that are units outside S.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields
  Semilocal
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] fact_prime_of_mem_filter_prime

variable (S : Finset ℕ)

/-- The allowed rational places are exactly the primes in S. -/
theorem placesAboveS_rat :
    placesAboveS ℚ S = Set.range fun p : S.filter Nat.Prime ↦ padicPrime p := by
  ext v
  simp only [placesAboveS, Set.mem_ofPred_eq, Ideal.IsPrime.prod_mem_iff, Set.mem_range]
  have key (p : S.filter Nat.Prime) : (p : 𝓞 ℚ) ∈ v.asIdeal ↔ padicPrime p = v := by
    have he : (padicPrime p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
      conv =>
        lhs
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (padicPrime p).asIdeal,
          Rat.HeightOneSpectrum.absNorm_asIdeal, natGenerator_padicPrime]
    rw [← Ideal.span_singleton_le_iff_mem, ← he]
    exact ⟨fun h ↦ HeightOneSpectrum.ext
      (Ideal.IsMaximal.eq_of_le (padicPrime p).isMaximal Ideal.IsPrime.ne_top' h),
      fun h ↦ h ▸ le_rfl⟩
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, (key ⟨p, hp⟩).mp h⟩,
    fun ⟨p, h⟩ ↦ ⟨p, p.2, (key p).mpr h⟩⟩

private theorem extendByOne {ι α : Type} {M : α → Type} [∀ i, One (M i)] (f : ι → α)
    (hf : Function.Injective f) (x : ∀ i, M (f i)) :
    ∃ y : ∀ a, M a, (∀ i, y (f i) = x i) ∧ ∀ a ∉ Set.range f, y a = 1 := by
  classical
  refine ⟨fun a ↦ if h : ∃ i, f i = a then
    Eq.rec (motive := fun b _ ↦ M b) (x h.choose) h.choose_spec else 1, ?_, ?_⟩
  · intro i
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    dsimp only
    rw [dite_eq_left h]
    exact (show ∀ (j : ι) (hj : f j = f i),
        Eq.rec (motive := fun b _ ↦ M b) (x j) hj = x i from by
      intro j hj
      obtain rfl := hf hj
      rfl) _ h.choose_spec
  · intro a ha
    exact dite_eq_right ha

variable (E : Type) [Field E] [NumberField E]

/-- At the infinite place of ℚ the projection is an isomorphism. -/
def infiniteProjectionEquiv : InfiniteAdeleRing E ≃+* E ⊗[ℚ] ℝ :=
  ((infiniteAdeleSemilocalEquiv ℚ E).trans
    (RingEquiv.piUnique fun v : InfinitePlace ℚ ↦ v.Completion ⊗[ℚ] E)).trans
    (semilocalFlip E (InfinitePlace.Completion.ringEquivRealOfIsReal
      Rat.isReal_infinitePlace).toRatAlgEquiv).toRingEquiv

/-- The underlying ring map of the infinite-place isomorphism is the projection. -/
theorem infiniteProjectionEquiv_apply (a : InfiniteAdeleRing E) :
    infiniteProjectionEquiv E a = infiniteAdeleProjection E a := by
  change semilocalFlip E _ (infiniteAdeleSemilocalEquiv ℚ E a Rat.infinitePlace) = _
  rw [infiniteAdeleSemilocalEquiv_apply]
  rfl

/-- The completion algebra used for the semilocal coordinates. -/
local instance completionAlgebra (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  @instAlgebraAdicCompletion (𝓞 ℚ) _ _ ℚ ℚ _ _ _ _ v (Algebra.id ℚ)

/-- Change the order and the completion in the tensor product for a rational prime. -/
def finiteProjectionEquiv (p : ℕ) [Fact p.Prime] :
    ((padicPrime p).adicCompletion ℚ ⊗[ℚ] E) ≃+* E ⊗[ℚ] ℚ_[p] :=
  (semilocalFlip E (Padic.adicCompletionEquiv (𝓞 ℚ) (natPrime p)).toAlgEquiv.symm).toRingEquiv

/-- The finite projection is the semilocal component in the new coordinates. -/
theorem finiteProjectionEquiv_apply (p : ℕ) [Fact p.Prime] (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    finiteProjectionEquiv E p (finiteIdeleSemilocalHom E (padicPrime p) a) =
      finiteAdeleProjection E p a := rfl

private theorem liftFiniteComponents (x : (SAdeleRing E S)ˣ) :
    ∃ a : (FiniteAdeleRing (𝓞 E) E)ˣ,
      (∀ p : S.filter Nat.Prime, finiteAdeleProjection E p a = x.val.1 p) ∧
        ∀ v ∉ placesAboveS ℚ S, finiteIdeleSemilocalHom E v a = 1 := by
  let f : S.filter Nat.Prime → HeightOneSpectrum (𝓞 ℚ) := fun p ↦ padicPrime p
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : Nat.Primes ↦ z.val)
      (Rat.HeightOneSpectrum.primesEquiv.symm.injective h))
  let u (p : S.filter Nat.Prime) : (E ⊗[ℚ] ℚ_[p])ˣ :=
    Units.map ((Pi.evalMonoidHom _ p).comp (MonoidHom.fst _ _)) x
  obtain ⟨y, hy, hy'⟩ := extendByOne (M := fun v ↦ (v.adicCompletion ℚ ⊗[ℚ] E)ˣ)
    f hf (fun p ↦ (Units.mapEquiv (finiteProjectionEquiv E p).toMulEquiv).symm (u p))
  have hint : ∀ᶠ v in Filter.cofinite, y v ∈ semilocalIntegralUnits E v :=
    (Set.finite_range f).eventually_cofinite_notMem.mono fun v hv ↦ by
      rw [hy' v hv]
      exact one_mem _
  refine ⟨finiteIdeleOfSemilocalUnits y hint, ?_, ?_⟩
  · intro p
    rw [← finiteProjectionEquiv_apply, finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
    change finiteProjectionEquiv E p (y (f p)) = _
    rw [hy]
    exact congrArg Units.val
      ((Units.mapEquiv (finiteProjectionEquiv E p).toMulEquiv).apply_symm_apply (u p))
  · intro v hv
    rw [finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
    exact hy' v (by rwa [placesAboveS_rat] at hv)

private theorem liftInfiniteComponents (x : (SAdeleRing E S)ˣ) :
    ∃ b : (InfiniteAdeleRing E)ˣ, infiniteAdeleProjection E b = x.val.2 := by
  let e := Units.mapEquiv (infiniteProjectionEquiv E).toMulEquiv
  let u : (E ⊗[ℚ] ℝ)ˣ := Units.map (MonoidHom.snd _ _) x
  refine ⟨e.symm u, ?_⟩
  rw [← infiniteProjectionEquiv_apply]
  exact congrArg Units.val (e.apply_symm_apply u)

/-- For any ground field K in E, the idèle conditions outside S agree with
those for the places of ℚ over S. -/
theorem sIdeles_placesAboveS (K : Type) [Field K] [NumberField K] [Algebra K E] :
    sIdeles E (placesAboveS K S) = sIdeles E (placesAboveS ℚ S) := by
  ext x
  change (∀ w ∉ primesAbove (𝓞 K) (𝓞 E) (placesAboveS K S),
    Valued.v (w.ideleFiniteCoord x : w.adicCompletion E) = 1) ↔
    ∀ w ∉ primesAbove (𝓞 ℚ) (𝓞 E) (placesAboveS ℚ S),
      Valued.v (w.ideleFiniteCoord x : w.adicCompletion E) = 1
  rw [primesAbove_placesAboveS, primesAbove_placesAboveS]

/-- Every S-idèle at E lifts to a full idèle that is a unit at the places
outside S. In fact the construction takes the value 1 there. -/
theorem exists_idele_of_projection_with_support (K : Type) [Field K] [NumberField K]
    [Algebra K E]
    (x : (SAdeleRing E S)ˣ) :
    ∃ a : IdeleGroup (𝓞 E) E, a ∈ sIdeles E (placesAboveS K S) ∧
      Units.map (adeleProjection S E).toMonoidHom a = x ∧
      ∀ v ∉ placesAboveS ℚ S, finiteIdeleSemilocalHom E v
        (IdeleGroup.toFiniteIdele (𝓞 E) E a) = 1 := by
  obtain ⟨a, ha, ha'⟩ := liftFiniteComponents S E x
  obtain ⟨b, hb⟩ := liftInfiniteComponents S E x
  refine ⟨MulEquiv.prodUnits.symm (b, a), ?_, Units.ext (Prod.ext (funext ha) hb), ha'⟩
  have hfin : (placesAboveS ℚ S).Finite := by
    rw [placesAboveS_rat]
    exact Set.finite_range _
  rw [sIdeles_placesAboveS, ← hfin.coe_toFinset]
  apply (toFiniteIdele_mem_finiteSIdeles_iff (S := hfin.toFinset) (L := E)).mp
  change a ∈ finiteSIdeles E hfin.toFinset
  refine mem_finiteSIdeles_iff.mpr fun v hv ↦ ?_
  rw [ha' v (by simpa using hv)]
  exact one_mem _

/-- Every S-idèle admits a lift to an idèle that is a unit away from S. -/
theorem exists_idele_of_projection (K : Type) [Field K] [NumberField K] [Algebra K E]
    (x : (SAdeleRing E S)ˣ) :
    ∃ a : IdeleGroup (𝓞 E) E, a ∈ sIdeles E (placesAboveS K S) ∧
      Units.map (adeleProjection S E).toMonoidHom a = x := by
  obtain ⟨a, ha, hx, _⟩ := exists_idele_of_projection_with_support S E K x
  exact ⟨a, ha, hx⟩

end SectionConjecture.Standard
