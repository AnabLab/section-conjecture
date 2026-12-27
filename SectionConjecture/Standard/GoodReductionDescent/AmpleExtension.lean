import SectionConjecture.Standard.GoodReductionDescent.Ample
import SectionConjecture.Standard.GoodReductionDescent.ExtendLine
import SectionConjecture.Standard.Projective

/-!
# An ample line bundle on the model from an ample line bundle on the descended generic fibre

Let `A` be an abelian variety over `k`, `T` an algebraic extension of `k` and `𝒵` an abelian scheme
over a strictly henselian discrete valuation ring of `T` with generic fibre `A_T`.

* `exists_isAmple_extension`: there is an ample line bundle on `𝒵` which restricts to the pullback
  of a line bundle from `A`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open LineBundle Scheme

namespace SectionConjecture.Standard.GoodReductionDescent

/-- **Incomparability** for integral morphisms of schemes. -/
theorem eq_of_specializes {X Y : Scheme.{0}} (q : X ⟶ Y) [IsIntegralHom q] {y y' : X}
    (h : y ⤳ y') (e : q y = q y') : y = y' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy', -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q y'))
    isOpen_univ
  have hU : IsAffineOpen U := hU
  let V := q ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage q
  have hyV' : y' ∈ V := hy'
  have hyV : y ∈ V := h.mem_open V.isOpen hyV'
  let P := hV.primeIdealOf ⟨y, hyV⟩
  let P' := hV.primeIdealOf ⟨y', hyV'⟩
  have h1 : P ⤳ P' := by
    refine hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_
    rwa [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf]
  let φ := q.appLE U V le_rfl
  have h2 : P.comap φ.hom = P'.comap φ.hom := by
    refine (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hyV).trans
      (Eq.trans ?_ (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hyV').symm)
    congr 1
    exact Subtype.ext e
  have h3 : P = P' := by
    by_contra hne
    let := φ.hom.toAlgebra
    have hint : Algebra.IsIntegral Γ(Y, U) Γ(X, V) := ⟨by
      have := q.isIntegral_app U hU
      rwa [q.app_eq_appLE] at this⟩
    have hle : P.asIdeal ≤ P'.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr h1
    have hlt : P.asIdeal < P'.asIdeal := lt_of_le_of_ne hle fun h ↦ hne (PrimeSpectrum.ext h)
    exact (Ideal.IsIntegral.under_lt_under (R := Γ(Y, U)) hlt).ne
      (congrArg PrimeSpectrum.asIdeal h2)
  have h4 := congrArg hV.fromSpec h3
  rwa [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at h4

/-- An open subset of `X` that contains the generic point contains the preimage of an open
neighbourhood of the generic point of `Y`, for `q : X ⟶ Y` integral and surjective. -/
theorem exists_preimage_le {X Y : Scheme.{0}} (q : X ⟶ Y) [IsIntegralHom q] [Surjective q]
    [IsIntegral X] [IsIntegral Y] {V : X.Opens} (hV : genericPoint X ∈ V) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ q ⁻¹ᵁ U ≤ V := by
  have hc : IsClosed (q '' (V : Set X)ᶜ) := q.isClosedMap _ V.isOpen.isClosed_compl
  refine ⟨⟨(q '' (V : Set X)ᶜ)ᶜ, hc.isOpen_compl⟩, ?_, fun x hx ↦ ?_⟩
  · rintro ⟨x, hx, hxe⟩
    have h1 : q (genericPoint X) ⤳ q x := (genericPoint_specializes x).map q.continuous
    have h2 : q (genericPoint X) = q x :=
      (h1.antisymm (hxe ▸ genericPoint_specializes _)).eq
    exact hx (eq_of_specializes q (genericPoint_specializes x) h2 ▸ hV)
  · by_contra h
    exact hx ⟨x, h, rfl⟩

variable {k : Type} [Field k] {T : Type} [Field T] [Algebra k T] [Algebra.IsAlgebraic k T]
  {R : ValuationSubring T} [IsDiscreteValuationRing R] {A : SAV.AbVar k}

/-- The projection `A_T ⟶ A`. -/
abbrev proj (A : SAV.AbVar k) (T : Type) [Field T] [Algebra k T] :
    (A.baseChange T).sch.left ⟶ A.sch.left :=
  pullback.fst A.sch.hom (AV.baseMap k T)

omit [Algebra.IsAlgebraic k T] in
theorem isPullback_proj :
    IsPullback (proj A T) (A.baseChange T).sch.hom A.sch.hom (AV.baseMap k T) :=
  IsPullback.of_hasPullback _ _

instance : IsIntegralHom (proj A T) := by
  have : IsIntegralHom (AV.baseMap k T) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact MorphismProperty.of_isPullback isPullback_proj.flip this

instance : Surjective (proj A T) := by
  have : Surjective (AV.baseMap k T) := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback isPullback_proj.flip this

/-- **An ample line bundle on the model which comes from the base.** Let `𝒵` be a good model of
`A_T` over a strictly henselian discrete valuation ring `R` of `T`, and `η` the generic point of its
special fibre. There are a line bundle `L` on `A` with a section `s`, and an ample line bundle `M`
on `𝒵` with a section `s'`, such that `(M, s')` restricts to the pullback of `(L, s)` on `A_T` and
`s'` does not vanish at `η`. -/
theorem exists_isAmple_extension [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] (𝒵 : (A.baseChange T).GoodModel R)
    {η : 𝒵.sch.left} (hη : 𝒵.sch.hom η = closedPoint R)
    (hηg : ∀ x, 𝒵.sch.hom x = closedPoint R → η ⤳ x) :
    ∃ (L : A.sch.left.Line) (s : A.sch.left.Raw) (M : 𝒵.sch.left.Line) (s' : 𝒵.sch.left.Raw),
      L.Reg s ∧ M.Reg s' ∧ M.IsAmple ∧ IsUnit (s' η) ∧
      (genericInclusion 𝒵).lineMap M = (proj A T).lineMap L ∧
      (genericInclusion 𝒵).rawMap s' = (proj A T).rawMap s := by
  have := isNoetherian_model 𝒵
  have := isIntegral_model 𝒵
  have := isSeparated_model 𝒵
  have := A.integral
  have := (A.baseChange T).integral
  have : IsIntegral A.sch.left := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  have : IsIntegral (A.baseChange T).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange T).sch.hom
  let j := genericInclusion 𝒵
  let q := proj A T
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ := 𝒵.sch.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ η) isOpen_univ
  have hV : IsAffineOpen V := hV
  -- the generic point of the generic fibre lies in `V`
  have hjg : genericPoint (A.baseChange T).sch.left ∈ j ⁻¹ᵁ V := by
    obtain ⟨w, hw, y, hy⟩ := nonempty_preirreducible_inter V.isOpen j.isOpenEmbedding.isOpen_range
      ⟨η, hηV⟩ (Set.range_nonempty _)
    exact (genericPoint_specializes y).mem_open (j ⁻¹ᵁ V).isOpen (by
      change j y ∈ V
      rwa [hy])
  obtain ⟨U, hU, hUV⟩ := exists_preimage_le q hjg
  have := AbVar.isProjective A
  obtain ⟨L₀, hL₀⟩ := IsProjective.exists_isAmple A.sch.hom
  obtain ⟨n, hn, s, hs, hsg, hsa, hsU⟩ := hL₀.exists_unitOpen_le hU
  obtain ⟨M, s', hs', hM, hss, hsη⟩ := exists_extension_line 𝒵.sch.hom hη hηg j
    (mem_range_genericInclusion 𝒵) (hs.pull q) (by
      obtain ⟨y, hy⟩ := q.surjective (genericPoint A.sch.left)
      refine ⟨y, (q.isUnit_rawMap s y).mpr ?_⟩
      rw [hy]
      exact hs.mem_unitOpen.mp hsg)
  have hle : 𝒵.sch.left.unitOpen s' ≤ V := by
    refine le_of_codim (isIntegrallyClosed_stalk 𝒵.sch.hom) hV ⟨η, hηV⟩ fun x hx hxc ↦ ?_
    by_cases hx0 : 𝒵.sch.hom x = closedPoint R
    · rwa [eq_of_coheight hη hηg hx0 hxc]
    · obtain ⟨y, rfl⟩ := (mem_range_genericInclusion 𝒵 x).mpr hx0
      refine hUV (hsU ?_)
      refine hs.mem_unitOpen.mpr ((q.isUnit_rawMap s y).mp ?_)
      rw [← hss]
      exact (j.isUnit_rawMap s' y).mpr (hs'.mem_unitOpen.mp hx)
  have haff : IsAffineOpen (𝒵.sch.left.unitOpen s') := by
    have := hs'.isAffineOpen_inf hV
    rwa [inf_eq_right.mpr hle] at this
  exact ⟨L₀ ^ n, s, M, s', hs, hs',
    isAmple_of_section 𝒵 hs' haff (hs'.mem_unitOpen.mpr hsη) hη, hsη, hM, hss⟩

end SectionConjecture.Standard.GoodReductionDescent
