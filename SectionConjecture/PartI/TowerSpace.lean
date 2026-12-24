import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Valuation.LocalSubring
import SectionConjecture.PartI.MarkedTuple

/-!
# The product of the conjugate curves and its base tuples

Draft §7 (`sec:criterion`) works on `𝒳 = ∏_i X^{(i)}` over `ℚ̄`, the product of the conjugates
of the curve along the embeddings of its field of definition. Theorem 7.5 (`thm:cutoff`) confines
the images of the tuples of marks at split testing primes, and Lemma 8.2 (`lem:graph`) reads off
point and graph conditions on their exceptional loci, after descent to a subfield `E ⊆ K`.

We take the coordinates to be the embeddings `E → K̄`, and for each one a fixed automorphism of
`K̄` extending it. Its restriction to `K` gives a conjugate of the curve over `K̄`. If the curve
descends to `E`, this is the conjugate of the descended curve along the embedding of `E`, but the
definition needs no descent.

We use affine charts. Fix a transcendental `u ∈ F`. The integral closures of `K[u]` and
`K[u⁻¹]` in `F` are the coordinate rings of the complements of the poles and of the zeros of
`u`, which cover the curve. Over the algebraic closure `K̄ ⊆ Ω F` their `K̄`-spans are the
coordinate rings of the base change. Twisting the `K̄`-structure by the automorphism of a
coordinate gives the conjugate. For each choice of a chart at every coordinate, the tensor product
of these rings over `K̄` is the coordinate ring of an affine open of `𝒳`. The space of base tuples
is the prime spectrum of the product of these finitely many rings, that is, the disjoint union
of the charts.

A tuple of marks at a split embedding `e` gives a point of a chart through the kernel of the
evaluation at its coordinates. The exceptional loci are the closed sets on which all tuples
satisfy one allowed point or graph condition. A locus is nondegenerate if every coordinate is
dominant and no two coordinates generate the same function field, that is, it lies on no graph
of an isomorphism (draft Lemma 7.1, `lem:separate`).
-/

noncomputable section

namespace SectionConjecture.PartI

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
variable (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
  (E : IntermediateField ℚ K)

/-- The coordinates of `𝒳`: the embeddings of the field of definition `E` into the algebraic
closure of the constants. -/
abbrev Coord := E →+* Kbar K F

variable {K F E}

/-- An automorphism of `K̄` extending the embedding `ι` of `E`. It selects the conjugate
coordinate `ι` among the coordinates of a marked tuple. -/
def Coord.aut (ι : Coord K F E) : RingAut (Kbar K F) :=
  Classical.epsilon fun τ : RingAut (Kbar K F) ↦
    τ.toRingHom.comp ((algebraMap K (Kbar K F)).comp (algebraMap E K)) = ι

variable (K F)

/-- A transcendental element of the function field. Its poles and zeros separate the two
charts. -/
def chartFun : F :=
  Classical.epsilon fun u : F ↦ Transcendental K u

/-- The coordinate ring of a chart of the curve: the integral closure of `K[u]` (for `true`) or
of `K[u⁻¹]` (for `false`) in the function field. -/
def chartBase (b : Bool) : Subalgebra K F :=
  (integralClosure (Algebra.adjoin K {if b then chartFun K F else (chartFun K F)⁻¹})
    F).restrictScalars K

/-- The chart after extension of the constants to `K̄`, inside the geometric function field. -/
def geomChart (b : Bool) : Subalgebra (Kbar K F) (Ω F) :=
  Algebra.adjoin (Kbar K F) (algebraMap F (Ω F) '' chartBase K F b)

/-- The chart of the conjugate curve along `ι`: the same ring as `geomChart K F b`, with the
constants acting through the inverse of `ι.aut`. -/
def ConjRing (b : Bool) (_ι : Coord K F E) : Type :=
  geomChart K F b

instance (b : Bool) (ι : Coord K F E) : CommRing (ConjRing K F b ι) :=
  inferInstanceAs (CommRing (geomChart K F b))

instance (b : Bool) (ι : Coord K F E) : Algebra (Kbar K F) (ConjRing K F b ι) :=
  ((algebraMap (Kbar K F) (geomChart K F b)).comp ι.aut.symm.toRingHom).toAlgebra

variable {K F} in
/-- The element of the geometric function field represented by an element of a conjugate
chart. -/
def ConjRing.val {b : Bool} {ι : Coord K F E} (a : ConjRing K F b ι) : Ω F :=
  (show geomChart K F b from a : Ω F)

variable (E)

/-- The coordinate ring of the chart of `𝒳` selecting the chart `s ι` at each coordinate `ι`. -/
abbrev ChartRing (s : Coord K F E → Bool) : Type :=
  PiTensorProduct (Kbar K F) fun ι : Coord K F E ↦ ConjRing K F (s ι) ι

/-- The product of the coordinate rings of all charts. -/
abbrev TowerRing : Type :=
  ∀ s : Coord K F E → Bool, ChartRing K F E s

/-- The space of base tuples: the disjoint union of the charts of `𝒳`. -/
abbrev TowerSpace : Type :=
  PrimeSpectrum (TowerRing K F E)

variable {K F E}

/-- A point of the chart `s`, as a point of the space of base tuples. -/
def chartPoint (s : Coord K F E → Bool) (η : PrimeSpectrum (ChartRing K F E s)) :
    TowerSpace K F E :=
  PrimeSpectrum.comap (Pi.evalRingHom (fun s ↦ ChartRing K F E s) s) η

open Classical in
/-- The inclusion of the coordinate `ι` into a chart of `𝒳`. -/
def chartCoord (s : Coord K F E → Bool) (ι : Coord K F E) :
    ConjRing K F (s ι) ι →ₐ[Kbar K F] ChartRing K F E s :=
  PiTensorProduct.singleAlgHom (R := Kbar K F) (A := fun ι ↦ ConjRing K F (s ι) ι) ι

/-- The subfield generated by the coordinate `ι` in the function field of the locus `η`. -/
def coordField {s : Coord K F E → Bool} (η : PrimeSpectrum (ChartRing K F E s))
    (ι : Coord K F E) : Subfield η.asIdeal.ResidueField :=
  Subfield.closure (Set.range fun a : ConjRing K F (s ι) ι ↦
    algebraMap (ChartRing K F E s) η.asIdeal.ResidueField (chartCoord s ι a))

/-- A nondegenerate locus of a chart (draft §7, before Lemma 7.1): it maps onto every coordinate
curve, and no two of its coordinates generate the same function field. The latter says that the
locus lies on no graph of an isomorphism between two coordinate curves. -/
def Nondegenerate {s : Coord K F E → Bool} (η : PrimeSpectrum (ChartRing K F E s)) : Prop :=
  (∀ ι, η.asIdeal.comap (chartCoord s ι) = ⊥) ∧ ∀ ι ι', ι ≠ ι' → coordField η ι ≠ coordField η ι'

/-- A nondegenerate point of the space of base tuples. -/
def NondegenerateAt (x : TowerSpace K F E) : Prop :=
  ∃ (s : Coord K F E → Bool) (η : PrimeSpectrum (ChartRing K F E s)), Nondegenerate η ∧
    x = chartPoint s η

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

omit [NumberField K] in
/-- A valuation subring of `Ω F` containing `u`, resp. `u⁻¹`, contains the corresponding chart
of the curve, since its trace on `F` is integrally closed. -/
theorem chartBase_le_comap (W : ValuationSubring (Ω F)) [Algebra K W]
    [IsScalarTower K W (Ω F)]
    (b : Bool) (hb : algebraMap F (Ω F) (if b then chartFun K F else (chartFun K F)⁻¹) ∈ W) :
    ∀ a ∈ chartBase K F b, algebraMap F (Ω F) a ∈ W := by
  let R : ValuationSubring F := W.comap (algebraMap F (Ω F))
  have hKR : ∀ k : K, algebraMap K F k ∈ R := by
    intro k
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K W (Ω F)]
    exact (algebraMap K W k).property
  let RK : Subalgebra K F :=
    { R.toSubring with algebraMap_mem' := hKR }
  have hadj : Algebra.adjoin K {if b then chartFun K F else (chartFun K F)⁻¹} ≤ RK := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ValuationSubring.mem_comap.mpr hb
  intro a ha
  let A := Algebra.adjoin K {if b then chartFun K F else (chartFun K F)⁻¹}
  let : Algebra A R := (Subring.inclusion (show A.toSubring ≤ R.toSubring from hadj)).toAlgebra
  have : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hint : IsIntegral R a := IsIntegral.tower_top (A := R) (R := A) ha
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := F)).mp hint
  rw [← hy]
  exact ValuationSubring.mem_comap.mp y.property

section Tuples

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
  {p : Nat.Primes} {e : Kbar K F →+* Qpbar p}

variable (E) in
/-- The points of a marked tuple (draft Theorem 7.5, `thm:cutoff`, "the image of the tuple in
`𝒳`"). In some chart, evaluation of each coordinate ring at the mark of its coordinate extends
`e` on the constants. The point is the kernel of the evaluation. -/
def tuplePoints (t : MarkedTuple φ f p e) : Set (TowerSpace K F E) :=
  {x | ∃ (s : Coord K F E → Bool) (χ : ChartRing K F E s →+* Qpbar p),
    (∀ c : Kbar K F, χ (algebraMap (Kbar K F) (ChartRing K F E s) c) = e c) ∧
    (∀ ι (a : ConjRing K F (s ι) ι), (a.val, χ (chartCoord s ι a)) ∈ t.value ι.aut) ∧
    x = chartPoint s ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩}

variable (E φ f) in
/-- The base tuples at the prime `p`: the points of the marked tuples at all split embeddings. -/
def baseTuples (p : Nat.Primes) : Set (TowerSpace K F E) :=
  {x | ∃ (e : Kbar K F →+* Qpbar p) (_ : SplitsConjugates p e) (t : MarkedTuple φ f p e),
    x ∈ tuplePoints E t}

variable (E φ f) in
/-- The exceptional loci (draft Theorem 7.5 and Lemma 8.2, `lem:graph`): closed sets with a
point or graph condition, allowed at `E`, that every tuple with a point in the set satisfies. -/
def exceptionalLoci : Set (Set (TowerSpace K F E)) :=
  {S | IsClosed S ∧ ∃ D : MarkCondition K F,
    D.Allowed E ∧
    ∀ (p : Nat.Primes), Odd p.val → ∀ (e : Kbar K F →+* Qpbar p), SplitsConjugates p e →
      ∀ (t : MarkedTuple φ f p e), ∀ x ∈ tuplePoints E t, x ∈ S → t.Satisfies D}

/-- **Every marked tuple has a point** (draft Theorem 7.5, `thm:cutoff`). The domain of each
coordinate of the tuple is a valuation ring of the geometric function field containing the
constants, hence contains `u` or `u⁻¹`, and so the integral closure of `K[u]` or of `K[u⁻¹]`.
Choose that chart at the coordinate. The values of the coordinates give `K̄`-algebra maps through
`e` on the constants, and their tensor product is the evaluation. -/
theorem tuplePoints_nonempty (t : MarkedTuple φ f p e) : (tuplePoints E t).Nonempty := by
  classical
  choose w Z g β _ _ hval using fun ι : Coord K F E ↦ t.marked ι.aut
  -- the constants lie in the domain of every coordinate
  have hconst (ι : Coord K F E) (c : Kbar K F) :
      ∃ hz : g ι (c : Ω F) ∈ (Z ι).W, β ι ((Z ι).r ⟨g ι c, hz⟩) = e (ι.aut c) := by
    have h := t.constants ι.aut c
    rw [hval ι] at h
    exact h.2
  let u := chartFun K F
  let s : Coord K F E → Bool := fun ι ↦ decide (algebraMap F (Ω F) u ∈ (Z ι).W)
  have hs (ι : Coord K F E) :
      algebraMap F (Ω F) (if s ι then u else u⁻¹) ∈ (Z ι).W := by
    by_cases h : algebraMap F (Ω F) u ∈ (Z ι).W
    · simp [s, h]
    · have h' := ((Z ι).W.mem_or_inv_mem (algebraMap F (Ω F) u)).resolve_left h
      simpa [s, h, map_inv₀] using h'
  -- the chart of each coordinate lies in the domain of its mark
  have hchart (ι : Coord K F E) : ∀ x ∈ geomChart K F (s ι), g ι x ∈ (Z ι).W := by
    let S : Subalgebra (Kbar K F) (Ω F) :=
      { carrier := {x | g ι x ∈ (Z ι).W}
        mul_mem' := fun {a b} (ha : g ι a ∈ (Z ι).W) (hb : g ι b ∈ (Z ι).W) ↦
          show g ι (a * b) ∈ (Z ι).W by rw [map_mul]; exact mul_mem ha hb
        add_mem' := fun {a b} (ha : g ι a ∈ (Z ι).W) (hb : g ι b ∈ (Z ι).W) ↦
          show g ι (a + b) ∈ (Z ι).W by rw [map_add]; exact add_mem ha hb
        algebraMap_mem' := fun c ↦ (hconst ι c).1 }
    have hle : geomChart K F (s ι) ≤ S := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      change g ι (algebraMap F (Ω F) a) ∈ (Z ι).W
      rw [AlgEquiv.commutes]
      exact chartBase_le_comap (Z ι).W (s ι) (hs ι) a ha
    exact fun x hx ↦ hle hx
  -- the chart of each coordinate lies in the geometric function field
  have hgeom (b : Bool) : ∀ x ∈ geomChart K F b, x ∈ geomField K F := by
    let G : Subalgebra (Kbar K F) (Ω F) :=
      { (geomField K F).toSubring with
        algebraMap_mem' := fun c ↦
          (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) c.property }
    have hle : geomChart K F b ≤ G := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, -, rfl⟩
      exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨a, rfl⟩
    exact fun x hx ↦ hle hx
  -- the evaluation at each coordinate
  let ρ (ι : Coord K F E) : ConjRing K F (s ι) ι →+* Qpbar p :=
    (β ι).comp ((Z ι).r.toRingHom.comp (RingHom.codRestrict
      ((g ι).toRingHom.comp (geomChart K F (s ι)).val.toRingHom) (Z ι).W.toSubring
      fun x ↦ hchart ι x x.property))
  have hρ (ι : Coord K F E) (a : ConjRing K F (s ι) ι) :
      ∃ hz : g ι a.val ∈ (Z ι).W, β ι ((Z ι).r ⟨g ι a.val, hz⟩) = ρ ι a :=
    ⟨hchart ι a.val (show geomChart K F (s ι) from a).property, rfl⟩
  let : Algebra (Kbar K F) (Qpbar p) := e.toAlgebra
  let ρA (ι : Coord K F E) : ConjRing K F (s ι) ι →ₐ[Kbar K F] Qpbar p :=
    { ρ ι with
      commutes' := fun c ↦ by
        obtain ⟨hz, h⟩ := hconst ι (ι.aut.symm c)
        change β ι ((Z ι).r ⟨g ι (ι.aut.symm c : Ω F), _⟩) = e c
        simpa only [RingEquiv.apply_symm_apply] using h }
  let M := (MultilinearMap.mkPiAlgebra (Kbar K F) (Coord K F E) (Qpbar p)).compLinearMap
    fun ι ↦ (ρA ι).toLinearMap
  let χ : ChartRing K F E s →ₐ[Kbar K F] Qpbar p :=
    PiTensorProduct.liftAlgHom M (by simp [M]) (fun x y ↦ by
      simp only [M, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib])
  have hχ (ι : Coord K F E) (a : ConjRing K F (s ι) ι) : χ (chartCoord s ι a) = ρ ι a := by
    change PiTensorProduct.lift M (PiTensorProduct.tprod (Kbar K F)
      (MonoidHom.mulSingle (fun ι ↦ ConjRing K F (s ι) ι) ι a)) = ρ ι a
    simp only [PiTensorProduct.lift.tprod, M, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
    rw [Fintype.prod_eq_single ι fun j hj ↦ by
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]]
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    rfl
  refine ⟨_, s, χ.toRingHom, fun c ↦ χ.commutes c, fun ι a ↦ ?_, rfl⟩
  rw [hval ι]
  refine ⟨hgeom (s ι) a.val (show geomChart K F (s ι) from a).property, ?_⟩
  obtain ⟨hz, h⟩ := hρ ι a
  exact ⟨hz, h.trans (hχ ι a).symm⟩

/-- **The loci with a constant coordinate or on a graph are exceptional** (draft Lemma 8.2,
`lem:graph`, "An equality of a coordinate to a fixed point is an abelian test by the Abel
embedding based at that point. A graph condition is an abelian test by the Abel difference on the
target curve."). Let `x` lie in the chart `s`, at a degenerate locus `η`.

* If the coordinate `ι` of `η` is a closed point, the chart of that coordinate is a Dedekind
  domain, and the domain of the coordinate `ι` of every tuple with a point in the closure of `x`
  is its localization at that point. This is a point condition. It is allowed since that
  valuation ring contains the constants and not all of `F`.
* If coordinates `ι ≠ ι'` generate the same function field, the identification is an isomorphism
  of the two conjugate curves. On the constants it acts as an automorphism of `K̄` restricting to
  different embeddings of `E`, so it moves a constant of `E`. Extend it to an automorphism `σ` of
  `Ω F`. Every tuple with a point in the closure lies on its graph, so pulling back its
  coordinate `ι` along `σ` gives its coordinate `ι'`, a mark. This is a graph condition, allowed
  at `E`. -/
theorem nondegenerateAt_of_closure_not_mem (hF : IsCurveFunctionField K F)
    (x : TowerSpace K F E) (hx : closure {x} ∉ exceptionalLoci E φ f) : NondegenerateAt x := by
  sorry

end Tuples

/-- **The charts are Noetherian.** The integral closure of `K[u]` in `F` is a finite
`K[u]`-module, since `F/K(u)` is finite and separable. So each chart of the curve is a finitely
generated `K`-algebra, each conjugate chart a finitely generated `K̄`-algebra, and so is their
tensor product over the finitely many coordinates. A finite product of Noetherian rings is
Noetherian. -/
theorem isNoetherianRing_towerRing (hF : IsCurveFunctionField K F) :
    IsNoetherianRing (TowerRing K F E) := by
  sorry

end SectionConjecture.PartI
