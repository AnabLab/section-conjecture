import SectionConjecture.Standard.GenericFibreDimension

/-!
# The smooth locus of a family of curves has relative dimension `1`

Let `X` be flat and of finite type over a discrete valuation ring `R`, with connected generic and
special fibres, special fibre of dimension `1`, and generic fibre of dimension at most `1`. Then
`X → Spec R` has relative dimension `1` at every point where it is smooth
(`PointHilbert.rdim_eq_one`).

At a smooth point of relative dimension `0` of a fibre, this fibre is a single point, as it is
connected. This is excluded for the special fibre, as its dimension is `1`. If the generic fibre is
a single point, then by Krull's principal ideal theorem and prime avoidance the local rings of `X`
at points of the special fibre have dimension at most `1`, so the special fibre has dimension `0`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence IsLocalRing

namespace SectionConjecture.PointHilbert

/-- Let `O` be a noetherian local ring and `ϖ ∈ O` such that exactly one prime ideal `p₀` does not
contain `ϖ`, and `p₀` is contained in all others. Then no prime ideal containing `ϖ` lies strictly
below the maximal ideal. -/
lemma false_of_unique_prime {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ϖ : O}
    (p₀ p₁ : Ideal O) [p₀.IsPrime] [p₁.IsPrime] (h1 : p₁ < maximalIdeal O) (hp₁ : ϖ ∈ p₁)
    (hu : ∀ q : Ideal O, q.IsPrime → ϖ ∉ q → q = p₀)
    (hg : ∀ q : Ideal O, q.IsPrime → ϖ ∈ q → p₀ < q) : False := by
  have hfin : ((Ideal.span {ϖ}).minimalPrimes).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing O _
  have hone (q : Ideal O) (hq : q.IsPrime) (h : ϖ ∈ q) : 1 ≤ q.height :=
    le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime (hg q hq h))
  have htwo {q q' : Ideal O} (hq : q.IsPrime) (hq' : q'.IsPrime) (h : ϖ ∈ q) (hlt : q < q') :
      ¬ q'.height ≤ 1 := fun h4 ↦ by
    have h5 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left (hone q hq h) 1).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans h4)
    norm_num at h5
  have h01 : p₀ < p₁ := hg p₁ inferInstance hp₁
  obtain ⟨f, hf, hf0, hfS⟩ : ∃ f ∈ maximalIdeal O, f ∉ p₀ ∧
      ∀ q ∈ (Ideal.span {ϖ}).minimalPrimes, f ∉ q := by
    by_contra! hcon
    have hsub : (maximalIdeal O : Set O) ⊆
        ⋃ q ∈ (↑(insert p₀ hfin.toFinset) : Set (Ideal O)), ((id q : Ideal O) : Set O) := by
      intro f hf
      by_cases h : f ∈ p₀
      · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) h
      · obtain ⟨q, hq, hfq⟩ := hcon f hf h
        exact Set.mem_biUnion (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hq))) hfq
    obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime (f := id) p₀ p₀ (fun q hq _ _ ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · assumption
      · exact (hfin.mem_toFinset.mp hq).1.1)).mp hsub
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact absurd (h01.trans h1) (not_lt_of_ge hle)
    · have hq' := hfin.mem_toFinset.mp hq
      exact htwo inferInstance inferInstance hp₁ h1 ((Ideal.height_mono hle).trans
        (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq'))
  obtain ⟨q', hq', -⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hf : Ideal.span {f} ≤ maximalIdeal O)
  have hq'p : q'.IsPrime := hq'.1.1
  have hfq' : f ∈ q' := hq'.1.2 (Ideal.mem_span_singleton_self f)
  by_cases hϖ : ϖ ∈ q'
  · obtain ⟨q, hq, hqq'⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hϖ : Ideal.span {ϖ} ≤ q')
    exact htwo hq.1.1 hq'p (hq.1.2 (Ideal.mem_span_singleton_self ϖ))
      (lt_of_le_of_ne hqq' fun e ↦ hfS q hq (e ▸ hfq'))
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q' hq')
  · exact hf0 (hu q' hq'p hϖ ▸ hfq')

/-- Let `X` be flat and locally of finite type over a discrete valuation ring. If the generic fibre
has only one point, then there are no strict specializations in the special fibre. -/
lemma false_of_genericFibre_subsingleton {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{0}} (f : X ⟶ Sp R) [LocallyOfFiniteType f] [Flat f]
    (hX : ∀ y z : X, f y = (⊥ : PrimeSpectrum R) → f z = (⊥ : PrimeSpectrum R) → y = z)
    {a b : X} (hab : a < b) (hb : f b = closedPoint R) : False := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let O := X.presheaf.stalk a
  let ι := X.fromSpecStalk a
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of R ⟶ O, Spec.map ρ = ι ≫ f := ⟨_, Spec.map_preimage _⟩
  have hfι (q : PrimeSpectrum O) : f (ι q) = PrimeSpectrum.comap ρ.hom q :=
    ((Scheme.Hom.comp_apply ι f q).symm.trans (congrArg (fun g : Spec O ⟶ _ ↦ g q) hρ.symm))
  have hsp (y : X) (h : y ⤳ a) : ∃ q : PrimeSpectrum O, ι q = y := by
    have : y ∈ Set.range ι := by rw [Scheme.range_fromSpecStalk]; exact h
    exact this
  have hbot {q : PrimeSpectrum O} (h : ρ.hom ϖ ∉ q.asIdeal) : f (ι q) = (⊥ : PrimeSpectrum R) := by
    rw [hfι]
    refine PrimeSpectrum.ext (by_contra fun h0 ↦ h ?_)
    have h1 : (PrimeSpectrum.comap ρ.hom q).asIdeal = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime h0 inferInstance)
    have h2 : ϖ ∈ (PrimeSpectrum.comap ρ.hom q).asIdeal := h1 ▸ hϖ.not_isUnit
    exact h2
  -- every point generalizes to a point of the generic fibre
  have hgen (y : X) : ∃ c, c ⤳ y ∧ f c = (⊥ : PrimeSpectrum R) :=
    Flat.generalizingMap f ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le)
  obtain ⟨c, hca, hc⟩ := hgen a
  obtain ⟨p₀, hp₀⟩ := hsp c hca
  obtain ⟨p₁, hp₁⟩ := hsp b hab.le
  have hle {q q' : PrimeSpectrum O} : ι q ⤳ ι q' ↔ q ≤ q' :=
    ι.isEmbedding.isInducing.specializes_iff.trans (PrimeSpectrum.le_iff_specializes _ _).symm
  have hmem {q : PrimeSpectrum O} (h : ρ.hom ϖ ∈ q.asIdeal) : f (ι q) ≠ (⊥ : PrimeSpectrum R) := by
    rw [hfι]
    intro h0
    have h1 : ϖ ∈ (PrimeSpectrum.comap ρ.hom q).asIdeal := h
    rw [h0] at h1
    exact hϖ.ne_zero h1
  refine false_of_unique_prime (ϖ := ρ.hom ϖ) p₀.asIdeal p₁.asIdeal ?_ ?_ (fun q hq h ↦ ?_)
    fun q hq h ↦ ?_
  · refine lt_of_le_of_ne (le_maximalIdeal p₁.2.ne_top) fun e ↦ hab.not_ge ?_
    have h1 : p₁ = closedPoint O := PrimeSpectrum.ext e
    rw [← hp₁, h1]
    exact (X.fromSpecStalk_closedPoint (x := a)).le
  · have h1 : (PrimeSpectrum.comap ρ.hom p₁).asIdeal = maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal ((hfι p₁).symm.trans ((congrArg f hp₁).trans hb))
    have h2 : ϖ ∈ (PrimeSpectrum.comap ρ.hom p₁).asIdeal := h1 ▸ hϖ.not_isUnit
    exact h2
  · have h1 : ι ⟨q, hq⟩ = ι p₀ := hX _ _ (hbot h) ((congrArg f hp₀).trans hc)
    exact congrArg PrimeSpectrum.asIdeal (ι.isEmbedding.injective h1)
  · obtain ⟨c', hc', hc'0⟩ := hgen (ι ⟨q, hq⟩)
    obtain rfl := hX _ _ hc'0 hc
    rw [← hp₀] at hc'
    refine lt_of_le_of_ne (hle.mp hc') fun e ↦ hmem (q := ⟨q, hq⟩) h ?_
    rw [← show p₀ = ⟨q, hq⟩ from PrimeSpectrum.ext e, hp₀, hc]

/-- A point without proper specializations is closed. -/
lemma isClosed_of_isMin {X : Scheme.{0}} {x : X} (hx : IsMin x) : IsClosed {x} := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have h : x ⤳ y := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm (hx h) h).eq

/-- In a connected scheme of finite type over a field, a point that is closed and generic is the
only point. -/
lemma eq_of_isMax_of_isClosed {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] [ConnectedSpace X] {x : X} (hx : IsMax x) (hc : IsClosed {x}) (y : X) :
    y = x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have ho : IsOpen {x} := by
    rw [← subset_interior_iff_isOpen, Set.singleton_subset_iff, Scheme.mem_interior_closed_iff hc]
    exact fun y hy ↦ (Specializes.antisymm hy (hx hy)).eq
  have h : ({x} : Set X) = Set.univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, rfl⟩
  exact (h ▸ Set.mem_univ y : y ∈ ({x} : Set X))

/-- At a smooth point of a connected curve the relative dimension is `1`. -/
lemma rdim_eq_one_of_field {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] [ConnectedSpace X] (hd : Order.krullDim X = 1) {x : X}
    (hx : f.SmoothAt x) : f.rdim x = 1 := by
  have h1 : (f.rdim x : WithBot ℕ∞) ≤ 1 := by
    rw [← hd, ← Scheme.topologicalKrullDim_eq]
    exact hx.rdim_le
  have h1' : f.rdim x ≤ 1 := by exact_mod_cast h1
  refine le_antisymm h1' (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  have h2 := hx.rdim_eq
  rw [h0, Nat.cast_zero, eq_comm, add_eq_zero] at h2
  have hu := eq_of_isMax_of_isClosed f (Order.coheight_eq_zero.mp h2.2)
    (isClosed_of_isMin (Order.height_eq_zero.mp h2.1))
  have : Subsingleton X := ⟨fun a b ↦ (hu a).trans (hu b).symm⟩
  have h3 : Order.krullDim X ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [hd] at h3
  exact absurd h3 (by decide)

/-- **The smooth locus of a family of curves has relative dimension `1`.** Let `X` be flat and
proper over a discrete valuation ring `R`, with connected fibres and special fibre of dimension
`1`. Then `X → Spec R` has relative dimension `1` at every point where it is smooth. -/
theorem rdim_eq_one {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{0}} (f : X ⟶ Sp R) [IsProper f] [Flat f] [GeometricallyConnected f]
    (hd : Order.krullDim ↥(pullback f (Sp.map (residue R))) = 1) {x : X} (hx : f.SmoothAt x) :
    f.rdim x = 1 := by
  have hconn {k : Type} [Field k] (a : Sp k ⟶ Sp R) : ConnectedSpace ↥(pullback f a) :=
    GeometricallyConnected.geometrically_connectedSpace a _ _ (IsPullback.of_hasPullback ..)
  -- a point of `X` over the image of `Spec k` comes from the fibre
  have hpre {k : Type} [Field k] (φ : R →+* k) (y : X)
      (h : f y = PrimeSpectrum.comap φ ⊥) : ∃ y' : ↥(pullback f (Sp.map φ)),
        pullback.fst f (Sp.map φ) y' = y := by
    obtain ⟨y', h1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := Sp.map φ) y
      (⊥ : PrimeSpectrum k) h
    exact ⟨y', h1⟩
  have key {k : Type} [Field k] (φ : R →+* k) (h : f x = PrimeSpectrum.comap φ ⊥)
      (h1 : Order.krullDim ↥(pullback f (Sp.map φ)) = 1) : f.rdim x = 1 := by
    obtain ⟨x', rfl⟩ := hpre φ x h
    have sq := IsPullback.of_hasPullback f (Sp.map φ)
    have := hconn (Sp.map φ)
    exact (hx.rdim_baseChange sq).symm.trans (rdim_eq_one_of_field _ h1 (hx.baseChange sq))
  have hclosed : PrimeSpectrum.comap (residue R) ⊥ = closedPoint R :=
    PrimeSpectrum.ext IsLocalRing.ker_residue
  have hbot : PrimeSpectrum.comap (algebraMap R (FractionRing R)) ⊥ = ⊥ :=
    PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective R (FractionRing R)))
  by_cases hs : (show PrimeSpectrum R from f x).asIdeal = ⊥
  · refine key (algebraMap R (FractionRing R)) (hbot ▸ PrimeSpectrum.ext hs) ?_
    have hle := GenericFibreDimension.krullDim_fibre_le_one f hd.le (algebraMap R (FractionRing R))
    refine le_antisymm hle ?_
    by_contra hlt
    -- otherwise the generic fibre is discrete and connected
    have hmin (y : ↥(pullback f (Sp.map (algebraMap R (FractionRing R))))) :
        Order.height y = 0 ∧ Order.coheight y = 0 := by
      constructor <;> by_contra h0
      · obtain ⟨z, hz⟩ := not_isMin_iff.mp (fun h ↦ h0 (Order.height_eq_zero.mpr h))
        exact hlt (Order.one_le_krullDim_iff.mpr ⟨z, y, hz⟩)
      · obtain ⟨z, hz⟩ := not_isMax_iff.mp (fun h ↦ h0 (Order.coheight_eq_zero.mpr h))
        exact hlt (Order.one_le_krullDim_iff.mpr ⟨y, z, hz⟩)
    have := hconn (Sp.map (algebraMap R (FractionRing R)))
    have hu (y z : ↥(pullback f (Sp.map (algebraMap R (FractionRing R))))) : y = z :=
      eq_of_isMax_of_isClosed (pullback.snd f _) (Order.coheight_eq_zero.mp (hmin z).2)
        (isClosed_of_isMin (Order.height_eq_zero.mp (hmin z).1)) y
    obtain ⟨a, b, hab⟩ := Order.one_le_krullDim_iff.mp hd.ge
    have : IsClosedImmersion (Sp.map (residue R)) :=
      IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
    have hab' : pullback.fst f (Sp.map (residue R)) a < pullback.fst f (Sp.map (residue R)) b :=
      Scheme.Hom.strictMono_of_isPreimmersion _ hab
    refine false_of_genericFibre_subsingleton f (fun y z hy hz ↦ ?_) hab' ?_
    · obtain ⟨y', rfl⟩ := hpre (algebraMap R (FractionRing R)) y (hy.trans hbot.symm)
      obtain ⟨z', rfl⟩ := hpre (algebraMap R (FractionRing R)) z (hz.trans hbot.symm)
      rw [hu y' z']
    · refine (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg
        (fun g : _ ⟶ Sp R ↦ g b) (pullback.condition (f := f) (g := Sp.map (residue R)))).trans
        ((Scheme.Hom.comp_apply _ _ _).trans ?_))
      refine Eq.trans ?_ hclosed
      exact congrArg (PrimeSpectrum.comap (residue R)) (Subsingleton.elim _ _)
  · refine key (residue R) ?_ hd
    rw [hclosed]
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      (Ring.DimensionLEOne.maximalOfPrime hs (show PrimeSpectrum R from f x).2))

end SectionConjecture.PointHilbert
