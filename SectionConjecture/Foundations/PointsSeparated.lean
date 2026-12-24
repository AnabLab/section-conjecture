import Mathlib.AlgebraicGeometry.Stalk
import SectionConjecture.AbelianVarieties.ReductionMod

/-!
# Points are separated by their reductions (#1158)

Draft §2 (`intnorms.tex` l.427–450) takes `p`-adic limits of points of a good model `𝒜` over
`O_{ℂ_p}`. Such limits are unique: a point of `𝒜(O_{ℂ_p})` is determined by its reductions
modulo all powers of `p`.

* `SectionConjecture.Spec_hom_ext_of_iInf_eq_bot`: two morphisms `Spec R → X`, for a local ring
  `R`, are equal if they agree on `Spec (R ⧸ I i)` for ideals `I i` with `⋂ I i = 0`. Both send
  the closed point to the same point, so they factor through one affine open `Spec B ⊆ X`, and
  the two ring maps `B → R` agree modulo every `I i`.
* `SectionConjecture.PadicComplexInt.iInf_span_natCast_pow_eq_bot`: `⋂_m p^m O_{ℂ_p} = 0`.
* `SAV.AbVar.GoodModel.eq_of_forall_reductionMod_eq`: for a good model `𝒜` over `O` and a
  valuation ring `W` over `O`, two points of `A(Ω)` with the same reductions modulo ideals `I i`
  of `W` with `⋂ I i = 0` are equal.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SectionConjecture

universe u

/-- Two morphisms from the spectrum of a local ring `R` to a scheme are equal if they agree on
`Spec (R ⧸ I i)` for a family of ideals `I i` of `R` with zero intersection. -/
theorem Spec_hom_ext_of_iInf_eq_bot {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} {f g : Spec (.of R) ⟶ X} {ι : Type*} (I : ι → Ideal R)
    (hI : ⨅ i, I i = ⊥)
    (h : ∀ i, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) ≫ g) : f = g := by
  obtain ⟨i, hi⟩ : ∃ i, I i ≠ ⊤ := by
    by_contra! H
    have h1 : (1 : R) ∈ ⨅ i, I i := Submodule.mem_iInf _ |>.mpr fun i => H i ▸ Submodule.mem_top
    rw [hI, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have : Nontrivial (R ⧸ I i) := Ideal.Quotient.nontrivial_iff.mpr hi
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (I i)) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (I i)) Ideal.Quotient.mk_surjective
  -- `f` and `g` agree on the closed point, which comes from `Spec (R ⧸ I i)`.
  have hx : f (closedPoint (CommRingCat.of R)) = g (closedPoint (CommRingCat.of R)) := by
    have h1 := Spec_closedPoint (R := .of R) (S := .of (R ⧸ I i))
      (f := CommRingCat.ofHom (Ideal.Quotient.mk (I i)))
    have h2 := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))) f
      (closedPoint (CommRingCat.of (R ⧸ I i)))
    have h3 := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))) g
      (closedPoint (CommRingCat.of (R ⧸ I i)))
    rw [h i, h1] at h2
    rw [h1] at h3
    exact h2.symm.trans h3
  -- Both factor through an affine open `U` containing the image of the closed point.
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (closedPoint (CommRingCat.of R)))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hf := Scheme.preimage_eq_top_of_closedPoint_mem f hxU
  have hg := Scheme.preimage_eq_top_of_closedPoint_mem g (hx ▸ hxU)
  have ef := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _) hf.ge
  have eg := IsAffineOpen.SpecMap_appLE_fromSpec g hU (isAffineOpen_top _) hg.ge
  rw [IsAffineOpen.fromSpec_top, Iso.eq_inv_comp, Scheme.isoSpec_Spec_hom,
    ← Spec.map_comp_assoc] at ef eg
  -- The two ring maps `Γ(X, U) → R` agree modulo every `I j`.
  suffices e : f.appLE U ⊤ hf.ge ≫ (Scheme.ΓSpecIso (.of R)).hom =
      g.appLE U ⊤ hg.ge ≫ (Scheme.ΓSpecIso (.of R)).hom by
    rw [← ef, ← eg, e]
  ext t
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← hI, Submodule.mem_iInf]
  intro j
  have hj := h j
  rw [← ef, ← eg, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, cancel_mono] at hj
  have hj' := congr(($(Spec.map_injective hj)).hom t)
  rw [← Ideal.Quotient.eq]
  simpa using hj'

/-- `⋂_m p^m O_{ℂ_p} = 0`: an element of `O_{ℂ_p}` divisible by every power of `p` has absolute
value at most `p^{-m}` for all `m`. -/
theorem PadicComplexInt.iInf_span_natCast_pow_eq_bot (p : ℕ) [Fact p.Prime] :
    ⨅ m : ℕ, Ideal.span {(p : PadicComplexInt p) ^ m} = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Submodule.mem_iInf] at hz
  rw [Ideal.mem_bot]
  have hle : ∀ m : ℕ, Valued.v (z : ℂ_[p]) ≤ (1 / (p : NNReal)) ^ m := by
    intro m
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp (hz m)
    have hw : Valued.v (w : ℂ_[p]) ≤ 1 := w.2
    calc Valued.v ((w * (p : PadicComplexInt p) ^ m : PadicComplexInt p) : ℂ_[p])
        = Valued.v (w : ℂ_[p]) * Valued.v (p : ℂ_[p]) ^ m := by
          push_cast
          rw [map_mul, map_pow]
      _ ≤ 1 * (1 / (p : NNReal)) ^ m := by
          rw [PadicComplex.valuation_p]
          gcongr
      _ = (1 / (p : NNReal)) ^ m := one_mul _
  have hlt : 1 / (p : NNReal) < 1 := by
    rw [div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : Valued.v (z : ℂ_[p]) = 0 :=
    le_antisymm (ge_of_tendsto' (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) zero_le
  exact Subtype.ext ((Valuation.zero_iff _).mp h0)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- `A(Ω)` is the set of `Ω`-points of the model `𝒜`, since the generic fibre of `𝒜` is `A`. -/
theorem _root_.SAV.AbVar.GoodModel.bijective_genericPoint :
    Function.Bijective (𝒜.genericPoint (Ω := Ω)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let i : specOver ((algebraMap k Ω).comp (algebraMap O k)) ≅
      (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := (Over.mapPullbackAdj a).homEquiv (SAV.spec k Ω) 𝒜.sch
  exact (𝒜.generic.symm.homToEquiv.trans (adj.symm.trans i.homFromEquiv.symm)).bijective

/-- **Points are separated by their reductions.** If `x, y ∈ A(Ω)` have the same reduction
modulo every ideal `I i` of `W`, and `⋂ I i = 0`, then `x = y`: their extensions to `𝒜(W)` agree
on every `Spec (W ⧸ I i)` (`Spec_hom_ext_of_iInf_eq_bot`). -/
theorem _root_.SAV.AbVar.GoodModel.eq_of_forall_reductionMod_eq
    (hW : W.comap (algebraMap k Ω) = O) {ι : Type*} (I : ι → Ideal W) (hI : ⨅ i, I i = ⊥)
    {x y : A.Point Ω} (h : ∀ i, 𝒜.reductionMod hW (I i) x = 𝒜.reductionMod hW (I i) y) :
    x = y := by
  refine 𝒜.bijective_genericPoint.1 ((𝒜.integralPointEquiv hW).symm.injective ?_)
  refine Additive.toMul.injective (Over.OverMorphism.ext ?_)
  exact Spec_hom_ext_of_iInf_eq_bot I hI fun i => congrArg (fun z => (Additive.toMul z).left) (h i)

end SectionConjecture
