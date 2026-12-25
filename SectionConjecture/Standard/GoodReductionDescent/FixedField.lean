import SectionConjecture.Standard.GoodReductionDescent.Inseparable

/-!
# Unramified descent of good reduction

Let `O` be a discrete valuation ring of a field `k`, `W` a valuation subring over `O` of an
algebraic closure `Ω` of `k`, and `I ⊆ Aut(Ω / k)` the inertia group of `W`. If an abelian variety
`A` has good reduction over `W ∩ L`, for an intermediate field `L ⊆ Ω^I` such that `W ∩ L` is a
discrete valuation ring, then `A` has good reduction over `O` (`hasGoodReduction_of_le_fixedField`).
The proof does not use the Néron–Ogg–Shafarevich criterion. Its pieces are:

* **Embedded descent** (`hasGoodReduction_of_embedding`). For any extension `O ⊆ O'` of discrete
  valuation rings, a good model of `A_T` over `O'` with a projective embedding that is defined over
  `k` on the generic fibre descends to `O`: the closure of `A` in projective space over `O` becomes
  the given model over `O'` by flatness, and the group law descends by the Néron mapping property.
* **Ample extension** (`exists_isAmple_extension`). If `R` is a strictly henselian discrete
  valuation ring of an algebraic extension `T` of `k`, a good model of `A_T` over `R` carries an
  ample line bundle that comes from `A` on the generic fibre.
* **Lattice descent** (`exists_sum_of_stable`, `le_of_stable`). For the inertia field `T`, a lattice
  of sections that is stable under the decomposition group is spanned by sections over `k`.
* **Descent from the inertia field** (`hasGoodReduction_of_inertiaField`), from the first three.
* **Purely inseparable descent** (`hasGoodReduction_of_isPurelyInseparable`). If `E / F` is purely
  inseparable, good reduction of `A_E` over a strictly henselian discrete valuation ring of `E`
  gives good reduction of `A` over `F`: a projective embedding is defined over a finite
  subextension, which a power of Frobenius maps to `F`, and `A` is isogenous to its Frobenius twist.

Two points need care.

* `L`, although fixed by `I`, may contain a finite extension of `k` whose Galois closure is
  ramified at `W`, because `I` is not normal in `Aut(Ω / k)`. So one cannot reduce to a finite
  Galois extension that is unramified at `W`. The lattice argument over the decomposition group
  replaces this reduction.
* In characteristic `p`, `Ω^I` contains the purely inseparable closure of `k`, so `W ∩ L` may be
  ramified over `O`. This is why the last piece is needed.
-/

noncomputable section

open scoped Pointwise

namespace SectionConjecture.Standard.GoodReductionDescent

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)
  {L : IntermediateField k Ω}

/-- The inertia group of `W` over an intermediate field `L` consists of the elements of the inertia
group over `k` that fix `L`. -/
theorem mem_inertia_iff (σ : Ω ≃ₐ[L] Ω) :
    σ ∈ (W.inertiaSubgroup L).map (W.decompositionSubgroup L).subtype ↔
      σ.restrictScalars k ∈ (W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨⟨(τ : Ω ≃ₐ[L] Ω).restrictScalars k, τ.2⟩, ?_, rfl⟩
    exact MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ RingEquiv.congr_fun
      (MonoidHom.mem_ker.mp hτ) r)
  · rintro ⟨τ, hτ, h⟩
    have hσ : σ ∈ W.decompositionSubgroup L := by
      have := τ.2
      rw [show (τ : Ω ≃ₐ[k] Ω) = σ.restrictScalars k from h] at this
      exact this
    obtain ⟨τ, hτ'⟩ := τ
    obtain rfl : τ = σ.restrictScalars k := h
    refine ⟨⟨σ, hσ⟩, ?_, rfl⟩
    exact MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ RingEquiv.congr_fun
      (MonoidHom.mem_ker.mp hτ) r)

/-- The inertia field over `k` lies in the inertia field over an intermediate field. -/
theorem inertiaField_le (L : IntermediateField k Ω) :
    inertiaField k W ≤ (inertiaField L W).restrictScalars k := by
  intro x hx
  refine ⟨?_, ?_⟩
  · refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx.1 _ ((mem_inertia_iff W σ).mp hσ)
  · exact mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp hx.2).tower_top L)

/-- If `L` is fixed by the inertia group of `W` over `k`, so is the inertia field of `W`
over `L`. -/
theorem inertiaField_le_fixedField (hL : L ≤ IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype)) :
    (inertiaField L W).restrictScalars k ≤ IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype) := by
  intro x hx
  refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
  let σ' : Ω ≃ₐ[L] Ω := { σ.toRingEquiv with
    commutes' := fun y ↦ (IntermediateField.mem_fixedField_iff _ _).mp (hL y.2) σ hσ }
  exact (IntermediateField.mem_fixedField_iff _ _).mp hx.1 σ' ((mem_inertia_iff W σ').mpr hσ)

/-- **Unramified descent of good reduction.** Let `L` be an intermediate field of `Ω / k` fixed by
the inertia group of `W` over `k`. If `A_L` has good reduction over the discrete valuation ring
`W ∩ L`, then `A` has good reduction over `O = W ∩ k`. The inertia field `E` of `W` over `L` is
purely inseparable over the inertia field `T` of `W` over `k`, and good reduction passes from `L` to
`E`, from `E` to `T`, and from `T` to `k`. -/
theorem hasGoodReduction_of_le_fixedField [IsAlgClosure k Ω] (O : ValuationSubring k)
    [IsDiscreteValuationRing O] (hW : W.comap (algebraMap k Ω) = O)
    (hL : L ≤ IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype))
    [IsDiscreteValuationRing (W.comap (algebraMap L Ω))] (A : SAV.AbVar k)
    (h : (A.baseChange L).HasGoodReduction (W.comap (algebraMap L Ω))) :
    A.HasGoodReduction O := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure L Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) L⟩
  have : IsDiscreteValuationRing (W.comap (algebraMap k Ω)) := by rwa [hW]
  let T := inertiaField k W
  let E := inertiaField L W
  have := isDiscreteValuationRing_inertiaField k W
  have := isDiscreteValuationRing_inertiaField L W
  obtain ⟨_, _⟩ := henselianLocalRing_inertiaField L W
  let i : T →+* E := (IntermediateField.inclusion (inertiaField_le W L)).toRingHom
  let : Algebra T E := i.toAlgebra
  have hi (x : T) : algebraMap E Ω (algebraMap T E x) = algebraMap T Ω x := rfl
  have : IsPurelyInseparable T E := by
    obtain ⟨p, _⟩ := ExpChar.exists k
    have : ExpChar T p := expChar_of_injective_algebraMap (algebraMap k T).injective p
    refine (isPurelyInseparable_iff_pow_mem T p).mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := (isPurelyInseparable_iff_pow_mem (separableClosure k Ω) p).mp inferInstance
      (x : Ω)
    obtain ⟨y, hy⟩ := hn
    have hy' : (y : Ω) = (x : Ω) ^ p ^ n := hy
    have hT : (x : Ω) ^ p ^ n ∈ T :=
      ⟨pow_mem (inertiaField_le_fixedField W hL x.2) _, hy' ▸ y.2⟩
    exact ⟨n, ⟨_, hT⟩, Subtype.ext rfl⟩
  have hE : (twistBy (algebraMap L E) (A.baseChange L)).HasGoodReduction
      (W.comap (algebraMap E Ω)) :=
    hasGoodReduction_twistBy (algebraMap L E) rfl h (CategoryTheory.Iso.refl _)
  have hE' : ((A.baseChange T).baseChange E).HasGoodReduction (W.comap (algebraMap E Ω)) := by
    refine hasGoodReduction_twistBy (RingHom.id E) (ValuationSubring.ext _ _ fun x ↦ Iff.rfl) hE ?_
    exact twistByComp _ _ _ (RingHom.id_comp _) _ ≪≫
      twistByComp (algebraMap k L) (algebraMap L E) _ rfl A ≪≫
      (twistByComp (algebraMap k T) (algebraMap T E) _ rfl A).symm
  have hT : (A.baseChange T).HasGoodReduction (W.comap (algebraMap T Ω)) :=
    hasGoodReduction_of_isPurelyInseparable (O := W.comap (algebraMap T Ω))
      (W.comap (algebraMap E Ω)) rfl (A.baseChange T) hE'
  exact hasGoodReduction_of_inertiaField O W hW A rfl rfl hT

end SectionConjecture.Standard.GoodReductionDescent
