import SectionConjecture.PartI.LevelChart
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# The cover space dominates each coordinate curve

Proposition 7.2 (layerfinite.tex l.94–99) uses that "the maps [of the image of the cover space]
to the individual curves at level `n` are dominant". This file proves the form of this statement
that the proof of `exists_resCoord_eq_of_levelMap` uses.

Let `y` be a point of the cover space `LevelSpace U s` over a nondegenerate locus. Fix a
coordinate `σ : E → ℚ̄`, with coordinate curve `ι = coordOf j σ`.

* `finite_inclusion_levelChart_of_le`: the chart of the cover is finite over the chart of the
  curve as soon as its function field lies in a finite extension of `K̄ · F`. This replaces the
  openness of `U` in `finite_inclusion_levelChart`, which is not known for the levels of a
  section that is not assumed continuous.
* `comap_single_eq_bot`: the coordinate `ι` of `y` is the generic point of the chart of the
  cover. Nondegeneracy says this for the image of `y` in the chart of `𝒳`, and the chart of the
  cover is integral over that of `𝒳`.
* `exists_algHom_lift_of_comap_eq_bot` (Chevalley's theorem and the Nullstellensatz): a dominant
  map of varieties over an algebraically closed field `k` is onto on the `k`-points of a dense
  open subset `D(t)` of the target. Here the source is the closure of `y`.
* `exists_resCoord_eq_of_generates`: for each `K̄`-point `χ` of `D(t)`, the value of `P (s ι)`
  at `χ` is, after transport to `ℚ̄`, the coordinate `σ` of a `ℚ̄`-point `z` of the image `Z` of
  the closure of `y` in `B = (Res_{E/ℚ} F_b)_{ℚ̄}`. So if an abelian subvariety `C` contains
  `Z(ℚ̄) − u`, then the coordinates `σ` of `C(ℚ̄)` contain the differences of these values. If
  these differences generate `F_b(K̄)`, the coordinate `σ` maps `C(ℚ̄)` onto `F_b(ℚ̄)`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IntermediateField AlgebraicGeometry CategoryTheory SAV AV Weil

/-! ### Points over a dense open (Chevalley's theorem) -/

section Lift

/-- The frontier of a constructible set is nowhere dense. This is
`Topology.IsConstructible.isNowhereDense_frontier` of TauCeti
(`TauCeti/Topology/Constructible.lean`), whose module is not otherwise built here. -/
private theorem isNowhereDense_frontier_of_isConstructible {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : Topology.IsConstructible s) : IsNowhereDense (frontier s) := by
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rw [IsNowhereDense, isClosed_frontier.closure_eq, ← frontier_compl]
    exact interior_frontier hU.isClosed_compl
  | union s _ t _ hs ht =>
    apply (hs.union ht).mono
    exact (frontier_union_subset s t).trans (by intro x hx; grind)
  | compl s _ hs => simpa only [frontier_compl] using hs

/-- A dense constructible set has dense interior (TauCeti's
`Topology.IsConstructible.dense_interior`). -/
private theorem dense_interior_of_isConstructible {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : Topology.IsConstructible s) (hd : Dense s) : Dense (interior s) := by
  have h := (isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_frontier, isNowhereDense_frontier_of_isConstructible hs⟩).2
  have hi : (frontier s)ᶜ = interior s := by
    simpa [hd.closure_eq, Set.sdiff_eq] using closure_sdiff_frontier s
  exact hi ▸ h

/-- **A dominant map is onto on the points of a dense open** (Chevalley's theorem and the
Nullstellensatz; draft Proposition 7.2, layerfinite.tex l.94–99, "its maps to the individual curves
are dominant"). Let `f : A → R` be a map of algebras of finite type over an algebraically closed
field `k`, with `A` a domain, and let `Q` be a prime of `R` lying over the generic point of
`Spec A`. Then there is `t ≠ 0` in `A` such that every `k`-point of `Spec A` in `D(t)` is the
image of a `k`-point of `V(Q)`.

Proof: `A → R/Q` is injective and of finite presentation, so by Chevalley's theorem
(`PrimeSpectrum.isConstructible_comap_image`) the image of `Spec(R/Q)` is a constructible set
containing the generic point. Hence it is dense, and contains a dense open
(`dense_interior_of_isConstructible`), hence some `D(t)` with `t ≠ 0`. If `χ(t) ≠ 0`, the
kernel of `χ` is the image of a prime `q ⊇ Q`. A maximal ideal `M ⊇ q` has residue field finite
over `k` (Zariski's lemma), hence equal to `k`, and the resulting `k`-point of `V(Q)` lies over
`ker χ`. -/
theorem exists_algHom_lift_of_comap_eq_bot {k A R : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k A] [Algebra.FiniteType k R] (f : A →ₐ[k] R) (Q : Ideal R)
    [Q.IsPrime] (hQ : Q.comap f = ⊥) :
    ∃ t : A, t ≠ 0 ∧ ∀ χ : A →ₐ[k] k, χ t ≠ 0 →
      ∃ ψ : R →ₐ[k] k, Q ≤ RingHom.ker ψ ∧ ψ.comp f = χ := by
  let g : A →ₐ[k] R ⧸ Q := (Ideal.Quotient.mkₐ k Q).comp f
  have hg : RingHom.ker g.toRingHom = ⊥ := by
    ext a
    change (Ideal.Quotient.mk Q) (f a) = 0 ↔ a ∈ (⊥ : Ideal A)
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hQ]
  have hfp : g.toRingHom.FinitePresentation := by
    have h1 : (algebraMap k (R ⧸ Q)).FinitePresentation :=
      RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
    have hcomp : g.toRingHom.comp (algebraMap k A) = algebraMap k (R ⧸ Q) :=
      g.comp_algebraMap
    exact RingHom.FinitePresentation.of_comp_finiteType (algebraMap k A) (hcomp ▸ h1)
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hcons := PrimeSpectrum.isConstructible_range_comap hfp
  -- the image contains the generic point
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap g.toRingHom) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap g.toRingHom ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot, hg]
  have hdense : Dense (Set.range (PrimeSpectrum.comap g.toRingHom)) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_)
    refine closure_mono (Set.singleton_subset_iff.mpr hgen) ?_
    exact (PrimeSpectrum.le_iff_mem_closure _ _).mp bot_le
  have hint := dense_interior_of_isConstructible hcons hdense
  obtain ⟨x₀, hx₀⟩ := hint.nonempty
  obtain ⟨_, ⟨t, rfl⟩, hxt, htsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx₀ isOpen_interior
  refine ⟨t, ?_, fun χ hχ ↦ ?_⟩
  · rintro rfl
    change x₀ ∈ (PrimeSpectrum.basicOpen (0 : A) : Set (PrimeSpectrum A)) at hxt
    rw [PrimeSpectrum.basicOpen_zero] at hxt
    exact hxt
  -- the kernel of `χ` is in `D(t)`, hence in the image
  let p : PrimeSpectrum A := ⟨RingHom.ker χ, RingHom.ker_isPrime _⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap g.toRingHom) :=
    interior_subset (htsub (show t ∉ RingHom.ker χ from hχ))
  obtain ⟨q, hq⟩ := hp
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  let : Field ((R ⧸ Q) ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k ((R ⧸ Q) ⧸ M) := inferInstance
  have : Module.Finite k ((R ⧸ Q) ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsAlgebraic k ((R ⧸ Q) ⧸ M) := Algebra.IsAlgebraic.of_finite k _
  let θ : ((R ⧸ Q) ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  let ψ : R →ₐ[k] k := (θ.comp (Ideal.Quotient.mkₐ k M)).comp (Ideal.Quotient.mkₐ k Q)
  refine ⟨ψ, fun r hr ↦ ?_, ?_⟩
  · change θ (Ideal.Quotient.mk M (Ideal.Quotient.mk Q r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, map_zero]
  · apply AlgHom.ext
    intro a
    -- `a - χ a` lies in `ker χ = g⁻¹ q ⊆ g⁻¹ M`, which `ψ ∘ f` kills
    have hmem : a - algebraMap k A (χ a) ∈ RingHom.ker χ := by
      simp [RingHom.mem_ker]
    have hmem' : g (a - algebraMap k A (χ a)) ∈ M := by
      apply hqM
      have : RingHom.ker χ = q.asIdeal.comap g.toRingHom := congrArg PrimeSpectrum.asIdeal hq.symm
      rw [this] at hmem
      exact hmem
    have h0 : (ψ.comp f) (a - algebraMap k A (χ a)) = 0 := by
      change θ (Ideal.Quotient.mk M (g (a - algebraMap k A (χ a)))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem', map_zero]
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
    simpa using h0

end Lift

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

/-! ### Finiteness of the cover charts -/

section Finite

/-- **The chart of the cover is finite over the chart of the curve when its function field lies in
a finite extension** (draft Theorem 7.5, layerfinite.tex l.3–5). This is
`finite_inclusion_levelChart` with the openness of `U` replaced by its consequence: `levelGeom U`
lies in a finite extension `L` of the geometric function field `K̄ · F`. The elements of
`levelChart U b` are integral over the Dedekind domain `geomChart b`, so
`finite_of_isIntegral_of_injective` applies. -/
theorem finite_inclusion_levelChart_of_le (hF : IsCurveFunctionField K F)
    {U : Subgroup (Pi1 K F)} (L : IntermediateField (geomField K F) (Ω F))
    [FiniteDimensional (geomField K F) L] (hL : ∀ x ∈ levelGeom K F U, x ∈ L) (b : Bool) :
    (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.Finite := by
  let A := geomChart K F b
  let G := geomField K F
  let : Algebra A G := geomChartAlgebra K F b
  have : IsFractionRing A G := geomChart_isFractionRing hF b
  have : IsDedekindDomain A := geomChart_isDedekindDomain hF b
  let i : F →+* G := (algebraMap F (Ω F)).codRestrict G fun x ↦
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ G) ⟨x, rfl⟩
  let : Algebra F G := i.toAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero G := charZero_of_injective_algebraMap i.injective
  let : Algebra A L := ((algebraMap G L).comp (algebraMap A G)).toAlgebra
  have : IsScalarTower A G L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let v : L →ₐ[A] Ω F := { L.val.toRingHom with commutes' := fun _ ↦ rfl }
  let g : levelChart K F U b →+* L :=
    (levelChart K F U b).val.toRingHom.codRestrict L fun x ↦ hL x x.2.2
  exact finite_of_isIntegral_of_injective (K := G) _ g
    (fun x y h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : Ω F)) h)) (RingHom.ext fun _ ↦ rfl)
    fun x ↦ (isIntegral_algHom_iff v L.val.injective).mp x.2.1

end Finite

/-! ### The coordinates of a point over a nondegenerate locus -/

section Coordinate

/-- Distinct charts of the space of base tuples are disjoint. -/
theorem eq_of_chartPoint_eq {s s' : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)}
    {η' : PrimeSpectrum (ChartRing K F E s')} (h : chartPoint s η = chartPoint s' η') : s = s' := by
  classical
  by_contra hne
  let e : TowerRing K F E := Pi.single s 1
  have h1 : e ∉ (chartPoint s η).asIdeal := by
    change Pi.single (M := fun s ↦ ChartRing K F E s) s 1 s ∉ η.asIdeal
    rw [Pi.single_eq_same]
    exact η.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
  have h2 : e ∈ (chartPoint s' η').asIdeal := by
    change Pi.single (M := fun s ↦ ChartRing K F E s) s 1 s' ∈ η'.asIdeal
    rw [Pi.single_eq_of_ne (Ne.symm hne)]
    exact η'.asIdeal.zero_mem
  exact h1 (h ▸ h2)

open Classical in
/-- **Over a nondegenerate locus, each coordinate of a point of the cover space is generic**
(draft Proposition 7.2, layerfinite.tex l.94–99: the maps to the individual curves are dominant).
If the image `η` of `y` in the chart of `𝒳` is nondegenerate, the coordinate `ι` of `η` is the
generic point of the chart of `X` (`Nondegenerate`). The chart of the cover is integral over
that of `X`, so a prime of it over the generic point is zero. -/
theorem comap_single_eq_bot {U : Subgroup (Pi1 K F)} {s : Coord K F E → Bool}
    {y : LevelSpace K F E U s} (hy : NondegenerateAt (levelProj U s y)) (ι : Coord K F E) :
    y.asIdeal.comap (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι) = ⊥ := by
  classical
  obtain ⟨s', η, hη, he⟩ := hy
  obtain rfl := eq_of_chartPoint_eq he
  have hη' : PrimeSpectrum.comap (levelChartMap U s).toRingHom y = η :=
    PrimeSpectrum.comap_injective_of_surjective _ (Function.surjective_eval s) he
  have h1 := hη.1 ι
  rw [← hη'] at h1
  have h2 : (y.asIdeal.comap (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι)).comap (conjRingToLevelRing U (s ι) ι) = ⊥ := by
    rw [← h1]
    ext a
    change _ ∈ y.asIdeal ↔ _ ∈ y.asIdeal
    rw [show (levelChartMap U s).toRingHom (chartCoord s ι a) = _ from
      levelChartMap_chartCoord U s ι a]
  have : IsDomain (LevelRing K F E U (s ι) ι) := inferInstanceAs (IsDomain (levelChart K F U (s ι)))
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, hpm, hp⟩ := x.2.1
  refine Ideal.comap_ne_bot_of_root_mem hx0 hx hpm.ne_zero ?_ h2
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p (conjRingToLevelRing U (s ι) ι).toRingHom
    (levelChart K F U (s ι)).val.toRingHom x
  exact h.trans hp

end Coordinate

/-! ### Values of the map to `B` at points -/

section Values

/-- The coordinates of the points of `B = (Res_{L/ℚ} F)_{ℚ̄}` are natural in the `ℚ̄`-algebra. -/
theorem resPointEquiv_map {L : Type} [Field L] [NumberField L] {Fb : AbVar L}
    (W : Restriction ℚ L Fb) {R M : Type} [CommRing R] [Algebra (AlgebraicClosure ℚ) R]
    [Algebra ℚ R] [IsScalarTower ℚ (AlgebraicClosure ℚ) R] [CommRing M]
    [Algebra (AlgebraicClosure ℚ) M] [Algebra ℚ M] [IsScalarTower ℚ (AlgebraicClosure ℚ) M]
    (φ : R →ₐ[AlgebraicClosure ℚ] M) (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R)
    (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    resPointEquiv W M ((W.abVar.baseChange (AlgebraicClosure ℚ)).map φ x) σ =
      Fb.map (twistMap σ φ) (resPointEquiv W R x σ) := by
  simp only [resPointEquiv, AddEquiv.trans_apply]
  rw [baseChangePointEquiv_map, Restriction.pointEquiv_map]
  have h1 : Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) M)
      (Fb.map (Algebra.TensorProduct.map (AlgHom.id L L) (φ.restrictScalars ℚ))
        (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) =
      Fb.map (piMap (K := L) (fun σ => Twist σ R) (fun σ => twistMap σ φ))
        (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)
          (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) := by
    change Fb.map _ (Fb.map _ _) = Fb.map _ (Fb.map _ _)
    rw [← Fb.map_comp, ← Fb.map_comp]
    refine congrArg (fun f => Fb.map f _) ?_
    apply AlgHom.ext
    intro t
    exact splitHom_map φ t
  rw [h1, piRingPointEquiv_map]

variable (j : AlgebraicClosure ℚ →+* Kbar K F)

/-- The coordinates of `levelPoint` are the given points `P (s ι)`, included into the factor
`ι = coordOf j σ` (the definition of `levelPoint`). -/
theorem resPointEquiv_levelPoint (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    {Fb : AbVar E} (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    letI := levelAlgebra (E := E) j U s
    haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    resPointEquiv W (LevelChartRing K F E U s) (levelPoint j U s W P) σ =
      Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ))) := by
  let := levelAlgebra (E := E) j U s
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact congrFun ((resPointEquiv W (LevelChartRing K F E U s)).apply_symm_apply
    fun σ ↦ Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ)))) σ

/-- `j : ℚ̄ → K̄` is an isomorphism, as `K̄` is algebraic over `ℚ`. -/
def coordRingEquiv : AlgebraicClosure ℚ ≃+* Kbar K F :=
  RingEquiv.ofBijective j ⟨j.injective, by
    let e := IsAlgClosure.equivOfAlgebraic ℚ K (Kbar K F) (AlgebraicClosure ℚ)
    exact (Algebra.IsAlgebraic.algHom_bijective₂ j.toRatAlgHom e.toAlgHom).1.2⟩

/-- The identification of `K̄` with the coordinate `σ`: the automorphism `ι.aut` of `K̄` for
`ι = coordOf j σ`, followed by `j⁻¹`. It is `E`-linear when `E` acts on `ℚ̄` through `σ`. -/
def coordTwist (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    Kbar K F →ₐ[E] Twist σ (AlgebraicClosure ℚ) where
  toRingHom := (coordRingEquiv j).symm.toRingHom.comp (coordOf j σ).aut.toRingHom
  commutes' a := by
    change (coordRingEquiv j).symm ((coordOf j σ).aut (algebraMap K (Kbar K F) (a : K))) = σ a
    rw [Coord.aut_apply_embedding]
    exact (coordRingEquiv j).symm_apply_apply (σ a)

/-- The inverse of `coordTwist`. -/
def coordTwistInv (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    Twist σ (AlgebraicClosure ℚ) →ₐ[E] Kbar K F where
  toRingHom := (coordOf j σ).aut.symm.toRingHom.comp (coordRingEquiv j).toRingHom
  commutes' a := by
    change (coordOf j σ).aut.symm (j (σ a)) = algebraMap K (Kbar K F) (a : K)
    rw [RingEquiv.symm_apply_eq, Coord.aut_apply_embedding]
    rfl

theorem coordTwist_comp_inv (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    (coordTwist j σ).comp (coordTwistInv j σ) = AlgHom.id E _ := by
  apply AlgHom.ext
  intro x
  let x' : AlgebraicClosure ℚ := x
  change (coordRingEquiv j).symm ((coordOf j σ).aut ((coordOf j σ).aut.symm
    (coordRingEquiv j x'))) = x'
  rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

/-- A `K̄`-point of the chart `levelChart U b` of the cover, as an `E`-algebra map. -/
def levelEval {U : Subgroup (Pi1 K F)} {b : Bool}
    (χ : levelChart K F U b →ₐ[Kbar K F] Kbar K F) : LevelCoord K F E U b →ₐ[E] Kbar K F where
  toRingHom := χ.toRingHom
  commutes' a := χ.commutes (algebraMap K (Kbar K F) (a : K))

/-- A `K̄`-point of the chart of the cover, as a `K̄`-point of its conjugate along `ι`. -/
def conjEval {U : Subgroup (Pi1 K F)} {b : Bool} (ι : Coord K F E)
    (χ : levelChart K F U b →ₐ[Kbar K F] Kbar K F) :
    LevelRing K F E U b ι →ₐ[Kbar K F] Kbar K F where
  toRingHom := ι.aut.toRingHom.comp χ.toRingHom
  commutes' c := by
    change ι.aut (χ (algebraMap (Kbar K F) (levelChart K F U b) (ι.aut.symm c))) = c
    rw [χ.commutes]
    exact ι.aut.apply_symm_apply c

end Values

/-! ### The coordinates of the image of the cover space -/

section Generate

variable (j : AlgebraicClosure ℚ →+* Kbar K F)

open Classical in
/-- **The values of the map to `B` at the points of the closure of `y`** (the definition of
`levelMap`). Let `ψ` be a `K̄`-point of the closure of `y`, whose coordinate `ι = coordOf j σ` is
the `K̄`-point `χ` of the chart of the cover (conjugated by `ι.aut`, as in `LevelRing`). Then the
image of `ψ` in `B = (Res_{E/ℚ} F_b)_{ℚ̄}` is a `ℚ̄`-point `z` of the closure of the image of `y`,
whose coordinate `σ` is the value of `P (s ι)` at `χ`, transported to `ℚ̄` by `coordTwist`. -/
theorem exists_resCoord_eq_levelEval (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    {Fb : AbVar E} (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    (y : LevelSpace K F E U s) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ)
    (ψ : LevelChartRing K F E U s →ₐ[Kbar K F] Kbar K F) (hψy : y.asIdeal ≤ RingHom.ker ψ)
    (χ : levelChart K F U (s (coordOf j σ)) →ₐ[Kbar K F] Kbar K F)
    (hψ : ψ.comp (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ)) = conjEval (coordOf j σ) χ) :
    ∃ z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
      image z ∈ closure {levelMap j U s W P y} ∧
      resCoord W σ z = Fb.map (coordTwist j σ) (Fb.map (levelEval χ) (P (s (coordOf j σ)))) := by
  let := levelAlgebra (E := E) j U s
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let ψ' : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ :=
    { toRingHom := (coordRingEquiv j).symm.toRingHom.comp ψ.toRingHom
      commutes' := fun q ↦ by
        change (coordRingEquiv j).symm (ψ (algebraMap (Kbar K F) _ (j q))) = q
        rw [ψ.commutes]
        exact (coordRingEquiv j).symm_apply_apply q }
  refine ⟨(W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ' (levelPoint j U s W P), ?_, ?_⟩
  · have hle : y ≤ PrimeSpectrum.comap ψ'.toRingHom default := by
      intro r hr
      change (coordRingEquiv j).symm (ψ r) ∈ (default : PrimeSpectrum (AlgebraicClosure ℚ)).asIdeal
      rw [show ψ r = 0 from hψy hr, map_zero]
      exact Ideal.zero_mem _
    have h := image_closure_subset_closure_image (continuous_levelMap j U s W P)
      ⟨_, (PrimeSpectrum.le_iff_mem_closure _ _).mp hle, rfl⟩
    rw [Set.image_singleton] at h
    exact h
  · have e3 : (twistMap σ ψ').comp (levelCoordIncl j U s σ) =
        (coordTwist j σ).comp (levelEval χ) := by
      apply AlgHom.ext
      intro x
      let x' : LevelRing K F E U (s (coordOf j σ)) (coordOf j σ) := x
      change (coordRingEquiv j).symm (ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x')) =
        (coordRingEquiv j).symm ((coordOf j σ).aut (χ x'))
      rw [show ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x') =
          conjEval (coordOf j σ) χ x' from
        DFunLike.congr_fun hψ x']
      rfl
    calc resCoord W σ ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ' (levelPoint j U s W P))
        = Fb.map (twistMap σ ψ') (resPointEquiv W _ (levelPoint j U s W P) σ) :=
          resPointEquiv_map W ψ' (levelPoint j U s W P) σ
      _ = Fb.map (twistMap σ ψ') (Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ)))) :=
          congrArg (Fb.map (twistMap σ ψ')) (resPointEquiv_levelPoint j U s W P σ)
      _ = Fb.map ((twistMap σ ψ').comp (levelCoordIncl j U s σ)) (P (s (coordOf j σ))) :=
          (Fb.map_comp _ _ _).symm
      _ = Fb.map ((coordTwist j σ).comp (levelEval χ)) (P (s (coordOf j σ))) :=
          congrArg (fun g ↦ Fb.map g (P (s (coordOf j σ)))) e3
      _ = Fb.map (coordTwist j σ) (Fb.map (levelEval χ) (P (s (coordOf j σ)))) := Fb.map_comp _ _ _

open Classical in
/-- **Each coordinate of the image of the cover space generates, given that the values on a
dense open part of the curve do** (draft Proposition 7.2, layerfinite.tex l.94–99: "its maps to
the individual curves at level `n` are dominant"). Let `y` be a point of the cover space over a
nondegenerate locus, `Z` the closure of its image in `B = (Res_{E/ℚ} F_b)_{ℚ̄}`, and `C` an abelian
subvariety of `B` containing `Z(ℚ̄) − u`. Fix a coordinate `σ`, with coordinate curve
`ι = coordOf j σ`. Suppose that for every nonzero `t` in the chart of the cover, the differences of
the values of `P (s ι)` at the `K̄`-points of the chart where `t` does not vanish generate
`F_b(K̄)`. Then the coordinate `σ` maps `C(ℚ̄)` onto `F_b(ℚ̄)`. The charts of the cover are assumed
finite over those of the curve (`hfin`), as they are for an open `U`
(`finite_inclusion_levelChart`).

Proof: the coordinate `ι` of `y` is generic (`comap_single_eq_bot`), so by Chevalley's theorem there
is `t ≠ 0` such that every `K̄`-point `χ` of `D(t)` is the coordinate `ι` of a `K̄`-point of the
closure of `y` (`exists_algHom_lift_of_comap_eq_bot`). Its image `z ∈ Z(ℚ̄)` has coordinate `σ`
equal to the value of `P (s ι)` at `χ`, transported to `ℚ̄` by `coordTwist`
(`resPointEquiv_map`, `resPointEquiv_levelPoint`). So the coordinates `σ` of `C(ℚ̄)` contain the
transported differences of these values, which generate. -/
theorem exists_resCoord_eq_of_generates (hF : IsCurveFunctionField K F)
    {U : Subgroup (Pi1 K F)}
    (hfin : ∀ b, (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.Finite)
    (s : Coord K F E → Bool)
    {Fb : AbVar E} (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    (y : LevelSpace K F E U s) (hy : NondegenerateAt (levelProj U s y))
    (C : Subvariety (W.abVar.baseChange (AlgebraicClosure ℚ)))
    (u : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ))
    (hC : ∀ z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
      image z ∈ closure {levelMap j U s W P y} → z - u ∈ C.points)
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ)
    (hgen : ∀ t : levelChart K F U (s (coordOf j σ)), t ≠ 0 →
      AddSubgroup.closure {v | ∃ χ χ' : levelChart K F U (s (coordOf j σ)) →ₐ[Kbar K F] Kbar K F,
        χ t ≠ 0 ∧ χ' t ≠ 0 ∧ v = Fb.map (levelEval χ) (P (s (coordOf j σ))) -
          Fb.map (levelEval χ') (P (s (coordOf j σ)))} = ⊤)
    (w : Fb.Point (Twist σ (AlgebraicClosure ℚ))) :
    ∃ c ∈ C.points, resCoord W σ c = w := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : IsDomain (LevelRing K F E U (s (coordOf j σ)) (coordOf j σ)) :=
    inferInstanceAs (IsDomain (levelChart K F U (s (coordOf j σ))))
  have hC' : Algebra.FiniteType (Kbar K F) (ChartRing K F E s) := by
    have (i : Coord K F E) : Algebra.FiniteType (Kbar K F) (ConjRing K F (s i) i) :=
      finiteType_conjRing hF _ i
    exact finiteType_piTensorProduct (Kbar K F) (fun i : Coord K F E ↦ ConjRing K F (s i) i)
  have hR : Algebra.FiniteType (Kbar K F) (LevelChartRing K F E U s) := by
    let := (levelChartMap (E := E) U s).toRingHom.toAlgebra
    have : Module.Finite (ChartRing K F E s) (LevelChartRing K F E U s) :=
      finite_piTensorProduct_map (fun ι ↦ conjRingToLevelRing U (s ι) ι)
        (fun ι ↦ hfin (s ι)) (levelChartMap U s) fun a ↦ by simp [levelChartMap]
    have : IsScalarTower (Kbar K F) (ChartRing K F E s) (LevelChartRing K F E U s) :=
      IsScalarTower.of_algebraMap_eq fun t => ((levelChartMap U s).commutes t).symm
    exact Algebra.FiniteType.trans (S := ChartRing K F E s) hC' inferInstance
  have hA : Algebra.FiniteType (Kbar K F) (LevelRing K F E U (s (coordOf j σ)) (coordOf j σ)) := by
    have h1 : (algebraMap (Kbar K F) (ConjRing K F (s (coordOf j σ)) (coordOf j σ))).FiniteType :=
      RingHom.finiteType_algebraMap.mpr (finiteType_conjRing hF _ (coordOf j σ))
    have h2 : (conjRingToLevelRing U (s (coordOf j σ)) (coordOf j σ)).toRingHom.FiniteType :=
      (hfin (s (coordOf j σ))).finiteType
    have h3 : (conjRingToLevelRing U (s (coordOf j σ)) (coordOf j σ)).toRingHom.comp
        (algebraMap (Kbar K F) (ConjRing K F (s (coordOf j σ)) (coordOf j σ))) =
        algebraMap (Kbar K F) (LevelRing K F E U (s (coordOf j σ)) (coordOf j σ)) :=
      (conjRingToLevelRing U (s (coordOf j σ)) (coordOf j σ)).comp_algebraMap
    exact RingHom.finiteType_algebraMap.mp (h3 ▸ h2.comp h1)
  obtain ⟨t, ht0, hlift⟩ := exists_algHom_lift_of_comap_eq_bot
    (PiTensorProduct.singleAlgHom (R := Kbar K F) (A := fun ι ↦ LevelRing K F E U (s ι) ι)
      (coordOf j σ))
    y.asIdeal (comap_single_eq_bot hy (coordOf j σ))
  -- the values at the points of `D(t)` are coordinates of points of `Z`
  have hval (χ : levelChart K F U (s (coordOf j σ)) →ₐ[Kbar K F] Kbar K F) (hχ : χ t ≠ 0) :
      ∃ z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
        image z ∈ closure {levelMap j U s W P y} ∧
        resCoord W σ z = Fb.map (coordTwist j σ) (Fb.map (levelEval χ) (P (s (coordOf j σ)))) := by
    obtain ⟨ψ, hψy, hψ⟩ := hlift (conjEval (coordOf j σ) χ) (by
      change (coordOf j σ).aut (χ t) ≠ 0
      exact (map_ne_zero _).mpr hχ)
    exact exists_resCoord_eq_levelEval j U s W P y σ ψ hψy χ hψ
  let S : AddSubgroup (Fb.Point (Twist σ (AlgebraicClosure ℚ))) := C.points.map (resCoord W σ)
  have hmem := (SetLike.ext_iff.mp (hgen t ht0) (Fb.map (coordTwistInv j σ) w)).mpr
    (AddSubgroup.mem_top _)
  have hsub : {v | ∃ χ χ' : levelChart K F U (s (coordOf j σ)) →ₐ[Kbar K F] Kbar K F,
      χ t ≠ 0 ∧ χ' t ≠ 0 ∧ v = Fb.map (levelEval χ) (P (s (coordOf j σ))) -
        Fb.map (levelEval χ') (P (s (coordOf j σ)))} ⊆ S.comap (Fb.map (coordTwist j σ)) := by
    rintro v ⟨χ, χ', hχ, hχ', rfl⟩
    obtain ⟨z, hz, hzv⟩ := hval χ hχ
    obtain ⟨z', hz', hzv'⟩ := hval χ' hχ'
    refine ⟨z - z', ?_, ?_⟩
    · have h := sub_mem (hC z hz) (hC z' hz')
      rwa [sub_sub_sub_cancel_right] at h
    · exact (AddMonoidHom.map_sub _ _ _).trans
        ((congrArg₂ (· - ·) hzv hzv').trans (AddMonoidHom.map_sub _ _ _).symm)
  have hw : Fb.map (coordTwist j σ) (Fb.map (coordTwistInv j σ) w) ∈ S :=
    (AddSubgroup.closure_le _).mpr hsub hmem
  obtain ⟨c, hc, hcw⟩ := hw
  refine ⟨c, hc, hcw.trans ?_⟩
  rw [← Fb.map_comp, coordTwist_comp_inv, Fb.map_id]

end Generate

end SectionConjecture.PartI

end
