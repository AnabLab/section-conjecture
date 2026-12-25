import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Valuation.LocalSubring
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.PartI.ConstantSpaces
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.MarkedTuple
import SectionConjecture.PartI.TowerAlgebra
import SectionConjecture.Ported.WeilCurves.FunctionField.Chart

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
-- Keep the primality instance used in the original tuple definitions.
attribute [local instance high] OAI.NumberTheory.Transcendence.zhatFact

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

end Tuples

/-! ### The geometric coordinate rings and their localizations -/

section Charts

open scoped TensorProduct

omit [NumberField K] in
private theorem geomChart_le_geomField (b : Bool) :
    ∀ x ∈ geomChart K F b, x ∈ geomField K F := by
  let G : Subalgebra (Kbar K F) (Ω F) :=
    { (geomField K F).toSubring with
      algebraMap_mem' := fun c ↦
        (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) c.property }
  have hle : geomChart K F b ≤ G := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, _, rfl⟩
    exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨x, rfl⟩
  exact fun _ hx ↦ hle hx

/-- The embedding of a geometric chart into the geometric function field. -/
abbrev geomChartAlgebra (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
    (b : Bool) : Algebra (geomChart K F b) (geomField K F) :=
  ((geomChart K F b).val.toRingHom.codRestrict (geomField K F).toSubring
    fun x ↦ geomChart_le_geomField (K := K) (F := F) b x x.property).toAlgebra

set_option maxHeartbeats 400000 in
private theorem geomChart_properties (hF : IsCurveFunctionField K F) (b : Bool) :
    letI := geomChartAlgebra K F b
    IsDedekindDomain (geomChart K F b) ∧ IsFractionRing (geomChart K F b) (geomField K F) := by
  let C := Kbar K F
  let G : IntermediateField C (Ω F) := (geomField K F).toIntermediateField fun c ↦
    (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) c.property
  let f := IsScalarTower.toAlgHom K F (Ω F)
  have hG : G = IntermediateField.adjoin C (Set.range f) := by
    apply IntermediateField.toSubfield_injective
    have hC : Set.range (algebraMap C (Ω F)) = ((Kbar K F).toSubfield : Set (Ω F)) := by
      ext x
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [IntermediateField.adjoin_toSubfield, hC, Subfield.closure_union, Subfield.closure_eq]
    change geomField K F = (Kbar K F).toSubfield ⊔ Subfield.closure (Set.range f.toRingHom)
    rw [← RingHom.coe_fieldRange, Subfield.closure_eq]
    rfl
  have hcurve : IsCurveFunctionField C G := hG.symm ▸ isCurve_adjoin_of_algebraic_constants hF f
  let j : F →ₐ[K] G := f.codRestrict (G.toSubalgebra.restrictScalars K) fun x ↦
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨x, rfl⟩
  let μ : C ⊗[K] F →ₐ[C] G := Algebra.TensorProduct.lift (Algebra.ofId C G) j
    (fun _ _ ↦ mul_comm _ _)
  have hμ (x : F) : (μ ((1 : C) ⊗ₜ[K] x) : Ω F) = f x := by
    have h : μ ((1 : C) ⊗ₜ[K] x) = j x :=
      (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
    exact congrArg Subtype.val h
  let : Algebra (C ⊗[K] F) G := μ.toAlgebra
  have : IsScalarTower C (C ⊗[K] F) G :=
    IsScalarTower.of_algebraMap_eq (R := C) (S := C ⊗[K] F) (A := G) fun c ↦ (μ.commutes c).symm
  have : IsFractionRing (C ⊗[K] F) G := ConstantExtension.isFractionRing_tensor_of_adjoin
    hF f G hG μ hμ
  have hinc (x : F) : (ConstantExtension.inc (K := K) C G x : Ω F) = f x := hμ x
  let u := if b then chartFun K F else (chartFun K F)⁻¹
  have hu₀ : Transcendental K (chartFun K F) := by
    let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
    exact Classical.epsilon_spec (WeilCurves.FunctionField.exists_transcendental K F)
  have hu : Transcendental K u := by
    cases b
    · exact WeilCurves.FunctionField.transcendental_inv hu₀
    · exact hu₀
  let A := ConstantExtension.chart K u
  let B := ConstantExtension.chart C (ConstantExtension.inc (K := K) C G u)
  have hB : B.map G.val = geomChart K F b := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := ConstantExtension.lift_regular (k := C) (L := G) hF hu hx
      let m : C ⊗[K] A →ₐ[C] Ω F := G.val.comp
        (μ.comp (Algebra.TensorProduct.map (AlgHom.id C C) A.val))
      change G.val x ∈ geomChart K F b
      rw [← hz]
      change m z ∈ geomChart K F b
      clear hz hx x
      induction z using TensorProduct.inductionOn with
      | tmul c y =>
        have hprod : m (c ⊗ₜ[K] y) = (c : Ω F) * f y := rfl
        rw [hprod]
        exact mul_mem ((geomChart K F b).algebraMap_mem c)
          (Algebra.subset_adjoin ⟨y, y.property, rfl⟩)
      | add x y hx hy =>
        rw [map_add]
        exact add_mem hx hy
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨ConstantExtension.inc (K := K) C G x,
        ConstantExtension.inc_regular (k := C) (L := G) hx, hinc x⟩
  let e : B ≃ₐ[C] geomChart K F b :=
    (Subalgebra.equivMapOfInjective B G.val G.val.injective).trans (Subalgebra.equivOfEq _ _ hB)
  have he (x : B) : (e x : Ω F) = (x : G) := rfl
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  let : WeilCurves.FunctionField.IsFunctionField C G := hcurve.isFunctionField
  let : Fact (Transcendental C (ConstantExtension.inc (K := K) C G u)) :=
    ⟨ConstantExtension.inc_transcendental hcurve hu⟩
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain
    (WeilCurves.FunctionField.chartRing C (ConstantExtension.inc (K := K) C G u)))
  have : IsFractionRing B G := inferInstanceAs (IsFractionRing
    (WeilCurves.FunctionField.chartRing C (ConstantExtension.inc (K := K) C G u)) G)
  let : Algebra (geomChart K F b) G := geomChartAlgebra K F b
  refine ⟨?_, ?_⟩
  · have : IsNoetherianRing (geomChart K F b) := isNoetherianRing_of_ringEquiv B e.toRingEquiv
    have : Ring.DimensionLEOne (geomChart K F b) := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
    have : IsIntegrallyClosed (geomChart K F b) := IsIntegrallyClosed.of_equiv e.toRingEquiv
    exact { }
  · refine IsFractionRing.of_ringEquiv_left (K := G) e.symm.toRingEquiv fun x ↦ ?_
    apply G.val.injective
    exact (congrArg Subtype.val (e.apply_symm_apply x)).symm.trans (he (e.symm x))

/-- Each geometric chart ring is a Dedekind domain. -/
theorem geomChart_isDedekindDomain (hF : IsCurveFunctionField K F) (b : Bool) :
    IsDedekindDomain (geomChart K F b) := (geomChart_properties hF b).1

/-- The fraction field of either geometric chart is the geometric function field. -/
theorem geomChart_isFractionRing (hF : IsCurveFunctionField K F) (b : Bool) :
    letI := geomChartAlgebra K F b
    IsFractionRing (geomChart K F b) (geomField K F) := (geomChart_properties hF b).2

/-- At each prime of a geometric chart, every geometric function is either a
regular fraction or has a regular inverse. At the generic prime every function
is regular. This is the local chart step in draft §8 (`lem:graph`). -/
theorem exists_fraction_or_inv_geomChart (hF : IsCurveFunctionField K F) (b : Bool)
    (P : Ideal (geomChart K F b)) [P.IsPrime] {x : Ω F} (hx : x ∈ geomField K F) :
    ∃ a d : geomChart K F b, d ∉ P ∧
      (x * (d : Ω F) = (a : Ω F) ∨ (d : Ω F) = x * (a : Ω F)) := by
  let R := geomChart K F b
  let G := geomField K F
  let : Algebra R G := geomChartAlgebra K F b
  have : IsFractionRing R G := geomChart_isFractionRing hF b
  have : IsDedekindDomain R := geomChart_isDedekindDomain hF b
  let y : G := ⟨x, hx⟩
  by_cases hP : P = ⊥
  · obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) y
    exact ⟨a, d.val, by simp [hP, nonZeroDivisors.ne_zero d.property],
      Or.inl (congrArg Subtype.val h)⟩
  let v : IsDedekindDomain.HeightOneSpectrum R := ⟨P, inferInstance, hP⟩
  let W := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime G v
  have reg (z : G) (hz : z ∈ W) :
      ∃ a d : R, d ∉ P ∧ z * algebraMap R G d = algebraMap R G a := by
    change ∃ (a d : R) (_ : d ∈ v.asIdeal.primeCompl),
      z = algebraMap R G a * (algebraMap R G d)⁻¹ at hz
    obtain ⟨a, d, hd, rfl⟩ := hz
    have hd₀ : d ≠ 0 := nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors hd)
    have hmap : algebraMap R G d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R G)).mpr hd₀
    exact ⟨a, d, hd, by rw [mul_assoc, inv_mul_cancel₀ hmap, mul_one]⟩
  rcases eq_or_ne x 0 with rfl | hx₀
  · exact ⟨0, 1, Ideal.one_notMem P, Or.inl (by simp)⟩
  rcases W.mem_or_inv_mem y with h | h
  · obtain ⟨a, d, hd, he⟩ := reg y h
    exact ⟨a, d, hd, Or.inl (congrArg Subtype.val he)⟩
  · obtain ⟨a, d, hd, he⟩ := reg y⁻¹ h
    have he' : x⁻¹ * (d : Ω F) = (a : Ω F) := congrArg Subtype.val he
    refine ⟨a, d, hd, Or.inr ?_⟩
    rw [← he', ← mul_assoc, mul_inv_cancel₀ hx₀, one_mul]

/-- The subfield generated by a conjugate coordinate chart is the entire geometric
function field. The twist of the constants leaves the underlying ring unchanged. -/
theorem closure_range_conjRing {E : IntermediateField ℚ K}
    (hF : IsCurveFunctionField K F) (b : Bool) (ι : Coord K F E) :
    Subfield.closure (Set.range (fun a : ConjRing K F b ι ↦ a.val)) = geomField K F := by
  let R := geomChart K F b
  let G := geomField K F
  let : Algebra R G := geomChartAlgebra K F b
  have : IsFractionRing R G := geomChart_isFractionRing hF b
  apply le_antisymm
  · refine Subfield.closure_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact geomChart_le_geomField b _ (show geomChart K F b from a).property
  · intro x hx
    let y : G := ⟨x, hx⟩
    obtain ⟨a, d, _, h⟩ := IsFractionRing.div_surjective R y
    have hxy : x = (a : Ω F) / (d : Ω F) := congrArg Subtype.val h.symm
    rw [hxy]
    exact Subfield.div_mem _ (Subfield.subset_closure (Set.mem_range_self (a : ConjRing K F b ι)))
      (Subfield.subset_closure (Set.mem_range_self (d : ConjRing K F b ι)))

end Charts

/-! ### A graph from equality of coordinate fields -/

section Graph

private theorem exists_coordClosureEquiv (i : Coord K F E) :
    ∃ e : AlgebraicClosure E ≃+* Kbar K F,
      ∀ a, e (algebraMap E (AlgebraicClosure E) a) = i a := by
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let S := i.fieldRange
  let : Module.IsTorsionFree i.fieldRange (Kbar K F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap i.fieldRange (Kbar K F)).injective
  have : IsScalarTower ℚ S (Kbar K F) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat (algebraMap ℚ (Kbar K F))
      ((algebraMap S (Kbar K F)).comp (algebraMap ℚ S)))
  let : IsAlgClosure i.fieldRange (Kbar K F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) S⟩
  let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure E) (Kbar K F) i.rangeRestrictFieldEquiv
  exact ⟨e, fun a ↦ IsAlgClosure.equivOfEquiv_algebraMap
    (AlgebraicClosure E) (Kbar K F) i.rangeRestrictFieldEquiv a⟩

/-- The selected automorphism of the algebraic constants extends its coordinate embedding. -/
theorem Coord.aut_apply_embedding (i : Coord K F E) (a : E) :
    i.aut (algebraMap K (Kbar K F) (a : K)) = i a := by
  let i₀ : Coord K F E := (algebraMap K (Kbar K F)).comp (algebraMap E K)
  obtain ⟨e, he⟩ := exists_coordClosureEquiv i
  obtain ⟨e₀, he₀⟩ := exists_coordClosureEquiv i₀
  have h : ∃ τ : RingAut (Kbar K F), τ.toRingHom.comp i₀ = i := by
    refine ⟨e₀.symm.trans e, RingHom.ext fun x ↦ ?_⟩
    change e (e₀.symm (i₀ x)) = i x
    rw [← he₀ x, RingEquiv.symm_apply_apply, he]
  exact DFunLike.congr_fun (Classical.epsilon_spec h) a

private theorem exists_fractionRangeEquiv {A M : Type*} [CommRing A] [IsDomain A] [Field M]
    (f : A →+* M) (hf : Function.Injective f) (S : Subfield M)
    (hS : Subfield.closure (Set.range f) = S) :
    ∃ e : FractionRing A ≃+* S, ∀ a, (e (algebraMap A (FractionRing A) a) : M) = f a := by
  let g : FractionRing A →+* M := IsFractionRing.lift hf
  have hcomp (a : A) : g (algebraMap A (FractionRing A) a) = f a :=
    IsFractionRing.lift_algebraMap hf a
  have hg : g.fieldRange = S := (IsFractionRing.ringHom_fieldRange_eq_of_comp_eq
    (RingHom.ext hcomp)).trans hS
  exact ⟨g.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hg), hcomp⟩

variable {s : Coord K F E → Bool} (η : PrimeSpectrum (ChartRing K F E s))

private theorem exists_chartFieldEquiv (i : Coord K F E)
    (hgen : η.asIdeal.comap (chartCoord s i) = ⊥)
    (hclosure : Subfield.closure (Set.range (fun a : ConjRing K F (s i) i ↦ a.val)) =
      geomField K F) :
    ∃ e : geomField K F ≃+* coordField η i, ∀ a : ConjRing K F (s i) i,
      ∃ ha : a.val ∈ geomField K F, ((e ⟨a.val, ha⟩ : coordField η i) : η.asIdeal.ResidueField) =
        algebraMap (ChartRing K F E s) η.asIdeal.ResidueField (chartCoord s i a) := by
  let A := ConjRing K F (s i) i
  let : IsDomain A := inferInstanceAs (IsDomain (geomChart K F (s i)))
  let v : A →+* Ω F := (geomChart K F (s i)).val.toRingHom
  have hv : Function.Injective v := Subtype.val_injective
  let r : A →+* η.asIdeal.ResidueField :=
    (algebraMap (ChartRing K F E s) η.asIdeal.ResidueField).comp (chartCoord s i).toRingHom
  have hr : Function.Injective r := by
    rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
    exact hgen
  obtain ⟨ev, hev⟩ := exists_fractionRangeEquiv v hv (geomField K F) hclosure
  obtain ⟨er, her⟩ := exists_fractionRangeEquiv r hr (coordField η i) rfl
  refine ⟨ev.symm.trans er, fun a ↦ ?_⟩
  let x := ev (algebraMap A (FractionRing A) a)
  have hx : (x : Ω F) = a.val := hev a
  have hmem : a.val ∈ geomField K F := hx ▸ x.property
  have hax : (⟨a.val, hmem⟩ : geomField K F) = x := Subtype.ext hx.symm
  refine ⟨hmem, ?_⟩
  rw [hax, RingEquiv.trans_apply, ev.symm_apply_apply]
  exact her a

omit [NumberField K] in
private theorem isAlgClosure_geomField : IsAlgClosure (geomField K F) (Ω F) := by
  let j : F →+* geomField K F := (algebraMap F (Ω F)).codRestrict (geomField K F)
    fun x ↦ (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨x, rfl⟩
  let : Algebra F (geomField K F) := j.toAlgebra
  let : IsScalarTower F (geomField K F) (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) (geomField K F)⟩

/-- Two distinct dominant coordinates with the same generated field define a graph
automorphism (draft Lemma 8.2, `lem:graph`). Its restriction to the constants
identifies the selected embeddings, and every defining cross-product identity
of the graph holds in the prime ideal of the locus. -/
theorem exists_graphAut_of_coordField_eq (i i' : Coord K F E) (hi : i ≠ i')
    (hgen : ∀ j, η.asIdeal.comap (chartCoord s j) = ⊥)
    (he : coordField η i = coordField η i')
    (hclosure : ∀ j : Coord K F E, Subfield.closure
      (Set.range (fun a : ConjRing K F (s j) j ↦ a.val)) = geomField K F) :
    ∃ σ : RingAut (Ω F), (MarkCondition.graph i.aut σ).Allowed E ∧
      (∀ x : Kbar K F, σ (x : Ω F) = ((i.aut.symm (i'.aut x) : Kbar K F) : Ω F)) ∧
      ∀ (a b : ConjRing K F (s i) i) (c d : ConjRing K F (s i') i'),
        a.val * σ d.val = b.val * σ c.val →
          chartCoord s i a * chartCoord s i' d - chartCoord s i b * chartCoord s i' c ∈ η.asIdeal := by
  let G := geomField K F
  obtain ⟨e, heval⟩ := exists_chartFieldEquiv η i (hgen i) (hclosure i)
  obtain ⟨e', heval'⟩ := exists_chartFieldEquiv η i' (hgen i') (hclosure i')
  let u : G ≃+* G := (e'.trans (RingEquiv.subfieldCongr he.symm)).trans e.symm
  let : IsAlgClosure G (Ω F) := isAlgClosure_geomField
  let σ : RingAut (Ω F) := IsAlgClosure.equivOfEquiv (Ω F) (Ω F) u
  have hσ (x : G) : σ (x : Ω F) = (u x : Ω F) :=
    IsAlgClosure.equivOfEquiv_algebraMap (Ω F) (Ω F) u x
  let eval : G →+* η.asIdeal.ResidueField := (coordField η i).subtype.comp e.toRingHom
  let eval' : G →+* η.asIdeal.ResidueField := (coordField η i').subtype.comp e'.toRingHom
  have hu (x : G) : eval (u x) = eval' x := by
    change ((e (e.symm ((RingEquiv.subfieldCongr he.symm) (e' x))) : coordField η i) :
      η.asIdeal.ResidueField) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  let const : Kbar K F →+* G :=
    Subfield.inclusion (show (Kbar K F).toSubfield ≤ geomField K F from le_sup_left)
  let r := algebraMap (ChartRing K F E s) η.asIdeal.ResidueField
  let k := algebraMap (Kbar K F) (ChartRing K F E s)
  have hconst (j : Coord K F E) (p : G →+* η.asIdeal.ResidueField)
      (hp : ∀ a : ConjRing K F (s j) j, ∃ ha : a.val ∈ G,
        p ⟨a.val, ha⟩ = r (chartCoord s j a)) (x : Kbar K F) :
      p (const x) = r (k (j.aut x)) := by
    let a := algebraMap (Kbar K F) (ConjRing K F (s j) j) (j.aut x)
    have hav : ConjRing.val a = (x : Ω F) := by
      change ((algebraMap (Kbar K F) (geomChart K F (s j))
        (j.aut.symm (j.aut x)) : geomChart K F (s j)) : Ω F) = _
      rw [RingEquiv.symm_apply_apply]
      rfl
    obtain ⟨ha, hp⟩ := hp a
    have hc : (⟨a.val, ha⟩ : G) = const x := Subtype.ext hav
    rw [hc] at hp
    exact hp.trans (congrArg r ((chartCoord s j).commutes (j.aut x)))
  have hconstσ (x : Kbar K F) : σ (x : Ω F) = ((i.aut.symm (i'.aut x) : Kbar K F) : Ω F) := by
    have huconst : u (const x) = const (i.aut.symm (i'.aut x)) := by
      apply eval.injective
      rw [hu, hconst i' eval' heval', hconst i eval heval, RingEquiv.apply_symm_apply]
    exact (hσ (const x)).trans (congrArg Subtype.val huconst)
  refine ⟨σ, ⟨?_, ?_⟩, hconstσ, ?_⟩
  · intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hσ ⟨x, hx⟩]
      exact (u ⟨x, hx⟩).property
    · let y : G := u.symm ⟨σ x, hx⟩
      have hy : (y : Ω F) = x := σ.injective (by
        rw [hσ y]
        exact congrArg Subtype.val (u.apply_symm_apply ⟨σ x, hx⟩))
      exact hy ▸ y.property
  · by_contra! h
    apply hi
    refine RingHom.ext fun x ↦ ?_
    let c := algebraMap K (Kbar K F) (x : K)
    have hc : (c : Ω F) = algebraMap K (Ω F) (x : K) :=
      (IsScalarTower.algebraMap_apply K (Kbar K F) (Ω F) (x : K)).symm
    have hact : ((i.aut.symm (i'.aut c) : Kbar K F) : Ω F) = c := by
      rw [← hconstσ c, hc]
      exact h (x : K) x.property
    have heq : i'.aut c = i.aut c := i.aut.symm_apply_eq.mp (Subtype.ext hact)
    rw [Coord.aut_apply_embedding, Coord.aut_apply_embedding] at heq
    exact heq.symm
  · intro a b c d hab
    obtain ⟨ha, hea⟩ := heval a
    obtain ⟨hb, heb⟩ := heval b
    obtain ⟨hc, hec⟩ := heval' c
    obtain ⟨hd, hed⟩ := heval' d
    have hprod : (⟨a.val, ha⟩ : G) * u ⟨d.val, hd⟩ = ⟨b.val, hb⟩ * u ⟨c.val, hc⟩ := by
      apply Subtype.ext
      change a.val * (u ⟨d.val, hd⟩ : Ω F) = b.val * (u ⟨c.val, hc⟩ : Ω F)
      rwa [← hσ ⟨d.val, hd⟩, ← hσ ⟨c.val, hc⟩]
    apply Ideal.algebraMap_residueField_eq_zero.mp
    change r (chartCoord s i a * chartCoord s i' d - chartCoord s i b * chartCoord s i' c) = 0
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← hea, ← heb, ← hec, ← hed]
    change eval ⟨a.val, ha⟩ * eval' ⟨d.val, hd⟩ = eval ⟨b.val, hb⟩ * eval' ⟨c.val, hc⟩
    simpa only [map_mul, hu] using congrArg eval hprod

end Graph

/-! ### Identifying residue graphs by chart fractions -/

section Compare

open IsDedekindDomain
open scoped _root_.NumberField


variable
  {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
  {p : Nat.Primes}

/-- An evaluated chart fraction can be represented by a numerator and denominator
whose values do not vanish simultaneously. For an inverse fraction one interchanges
numerator and denominator. -/
theorem exists_chart_pair {s : Coord K F E → Bool}
    (χ : ChartRing K F E s →+* Qpbar p) (ι : Coord K F E) (x : Ω F)
    (hfrac : (∃ a b : ConjRing K F (s ι) ι,
        χ (chartCoord s ι b) ≠ 0 ∧ a.val = x * b.val) ∨
      ∃ a b : ConjRing K F (s ι) ι, χ (chartCoord s ι b) ≠ 0 ∧ a.val = x⁻¹ * b.val) :
    ∃ a b : ConjRing K F (s ι) ι, a.val = x * b.val ∧
      (χ (chartCoord s ι a) ≠ 0 ∨ χ (chartCoord s ι b) ≠ 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, 1, ?_, Or.inr ?_⟩
    · change (0 : Ω F) = 0 * (1 : Ω F)
      rw [zero_mul]
    · rw [map_one, map_one]
      exact one_ne_zero
  rcases hfrac with ⟨a, b, hb, ha⟩ | ⟨a, b, hb, ha⟩
  · exact ⟨a, b, ha, Or.inr hb⟩
  · refine ⟨b, a, ?_, Or.inl hb⟩
    rw [ha, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- At a maximal residue domain, a fraction with two evaluations that do not both
vanish is described by one equation in its proposed residue value. -/
private theorem mem_markedResidueGraph_iff_of_fraction {G : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p) {x a b : Ω F} {u v y : Qpbar p}
    (hx : x ∈ geomField K F) (ha : (a, u) ∈ G) (hb : (b, v) ∈ G)
    (hab : a = x * b) (hnz : u ≠ 0 ∨ v ≠ 0) :
    (x, y) ∈ G ↔ u = y * v := by
  obtain ⟨w, Z, g, β, hZ, -, rfl⟩ := hG
  obtain ⟨-, haZ, ha⟩ := ha
  obtain ⟨-, hbZ, hb⟩ := hb
  change β (Z.r ⟨g a, haZ⟩) = u at ha
  change β (Z.r ⟨g b, hbZ⟩) = v at hb
  have heval (h : g x ∈ Z.W) : u = β (Z.r ⟨g x, h⟩) * v := by
    have hm : (⟨g a, haZ⟩ : Z.W) = (⟨g x, h⟩ : Z.W) * ⟨g b, hbZ⟩ :=
      Subtype.ext (show g a = g x * g b by rw [hab, map_mul])
    rw [← ha, hm, map_mul, map_mul, hb]
  constructor
  · rintro ⟨-, h, hy⟩
    exact (heval h).trans (congrArg (· * v) hy)
  · intro hy
    have hv : v ≠ 0 := by
      intro hv
      have hu : u = 0 := by rw [hy, hv, mul_zero]
      exact hnz.elim (fun h ↦ h hu) (fun h ↦ h hv)
    have hb' : Z.r ⟨g b, hbZ⟩ ≠ 0 := by
      intro hzero
      apply hv
      rw [← hb, hzero, map_zero]
    have hb₀ : g b ≠ 0 := by
      intro hzero
      apply hb'
      rw [show (⟨g b, hbZ⟩ : Z.W) = 0 from Subtype.ext hzero, map_zero]
    have hxZ : g x ∈ Z.W := by
      have hxb : g a * (g b)⁻¹ = g x := by rw [hab, map_mul, mul_inv_cancel_right₀ hb₀]
      rw [← hxb]
      exact Z.W.mul_mem _ _ haZ (hZ _ hb')
    exact ⟨hx, hxZ, mul_right_cancel₀ hv ((heval hxZ).symm.trans hy)⟩

/-- A chart fraction with non-simultaneously vanishing coordinates belongs to the
domain of the mark precisely when its denominator has nonzero residue. -/
theorem exists_mem_markedTuple_iff_of_fraction {s : Coord K F E → Bool}
    {e : Kbar K F →+* Qpbar p} (t : MarkedTuple φ f p e) (χ : ChartRing K F E s →+* Qpbar p)
    (ι : Coord K F E)
    (hvalue : ∀ a : ConjRing K F (s ι) ι, (a.val, χ (chartCoord s ι a)) ∈ t.value ι.aut)
    {x : Ω F} (hx : x ∈ geomField K F) (a b : ConjRing K F (s ι) ι)
    (hab : a.val = x * b.val) (hnz : χ (chartCoord s ι a) ≠ 0 ∨ χ (chartCoord s ι b) ≠ 0) :
    (∃ z, (x, z) ∈ t.value ι.aut) ↔ χ (chartCoord s ι b) ≠ 0 := by
  have he (y : Qpbar p) :=
    mem_markedResidueGraph_iff_of_fraction (y := y) (t.marked ι.aut) hx (hvalue a) (hvalue b) hab hnz
  constructor
  · rintro ⟨y, hy⟩ hb
    have ha := (he y).mp hy
    rw [hb, mul_zero] at ha
    exact hnz.elim (fun h ↦ h ha) (fun h ↦ h hb)
  · intro hb
    exact ⟨_, (he _).mpr (div_mul_cancel₀ _ hb).symm⟩

/-- Cross-multiplication on the two coordinate charts identifies both domains and
residue values under the graph automorphism. This is the residue comparison for the
graph conditions in draft §8, Lemma 8.2 (`lem:graph`). -/
theorem markedTuple_preimage_eq_of_cross {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) (ι ι' : Coord K F E) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (hcross : ∀ (a b : ConjRing K F (s ι) ι) (c d : ConjRing K F (s ι') ι'),
      a.val * σ d.val = b.val * σ c.val →
      chartCoord s ι a * chartCoord s ι' d - chartCoord s ι b * chartCoord s ι' c ∈ η.asIdeal)
    {e : Kbar K F →+* Qpbar p} (t : MarkedTuple φ f p e) (χ : ChartRing K F E s →+* Qpbar p)
    (hχ : η.asIdeal ≤ RingHom.ker χ)
    (hvalue : ∀ i (a : ConjRing K F (s i) i), (a.val, χ (chartCoord s i a)) ∈ t.value i.aut)
    (hfrac : ∀ i : Coord K F E, ∀ x ∈ geomField K F,
      (∃ a b : ConjRing K F (s i) i, χ (chartCoord s i b) ≠ 0 ∧ a.val = x * b.val) ∨
      ∃ a b : ConjRing K F (s i) i, χ (chartCoord s i b) ≠ 0 ∧ a.val = x⁻¹ * b.val) :
    (Prod.map σ id) ⁻¹' t.value ι.aut = t.value ι'.aut := by
  ext ⟨x, y⟩
  change (σ x, y) ∈ t.value ι.aut ↔ (x, y) ∈ t.value ι'.aut
  by_cases hx : x ∈ geomField K F
  · have hσx := (hσ x).mp hx
    obtain ⟨a, b, hab, hab₀⟩ := exists_chart_pair χ ι (σ x) (hfrac ι _ hσx)
    obtain ⟨c, d, hcd, hcd₀⟩ := exists_chart_pair χ ι' x (hfrac ι' _ hx)
    have hmul : a.val * σ d.val = b.val * σ c.val := by
      rw [hab, hcd, map_mul]
      ac_rfl
    have hmul' := RingHom.mem_ker.mp (hχ (hcross a b c d hmul))
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hmul'
    rw [mem_markedResidueGraph_iff_of_fraction (t.marked ι.aut) hσx
        (hvalue ι a) (hvalue ι b) hab hab₀,
      mem_markedResidueGraph_iff_of_fraction (t.marked ι'.aut) hx
        (hvalue ι' c) (hvalue ι' d) hcd hcd₀]
    constructor
    · intro hy
      have hb₀ : χ (chartCoord s ι b) ≠ 0 := by
        intro hb
        have ha : χ (chartCoord s ι a) = 0 := by rw [hy, hb, mul_zero]
        exact hab₀.elim (fun h ↦ h ha) (fun h ↦ h hb)
      apply mul_left_cancel₀ hb₀
      rw [← hmul', hy]
      ac_rfl
    · intro hy
      have hd₀ : χ (chartCoord s ι' d) ≠ 0 := by
        intro hd
        have hc : χ (chartCoord s ι' c) = 0 := by rw [hy, hd, mul_zero]
        exact hcd₀.elim (fun h ↦ h hc) (fun h ↦ h hd)
      apply mul_right_cancel₀ hd₀
      rw [hmul', hy]
      ac_rfl
  · have hleft : (σ x, y) ∉ t.value ι.aut := by
      intro h
      obtain ⟨_, _, _, _, _, _, hh⟩ := t.marked ι.aut
      rw [hh] at h
      exact hx ((hσ x).mpr h.1)
    have hright : (x, y) ∉ t.value ι'.aut := by
      intro h
      obtain ⟨_, _, _, _, _, _, hh⟩ := t.marked ι'.aut
      rw [hh] at h
      exact hx h.1
    exact iff_of_false hleft hright

end Compare

/-! ### Specialization to the exceptional loci -/

section Specialization

open _root_.ValuationSubring
variable {s : Coord K F E → Bool}
  {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

/-- A nonzero prime of a geometric chart gives a valuation with an allowed
point condition. Its center detects the vanishing of every chart function. -/
theorem exists_allowed_point_center (b : Bool) (ι : Coord K F E)
    (P : Ideal (ConjRing K F b ι)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ W : ValuationSubring (Ω F), (MarkCondition.point ι.aut W).Allowed E ∧
      (∀ a : ConjRing K F b ι, a.val ∈ W) ∧
      ∀ a : ConjRing K F b ι, W.valuation a.val < 1 ↔ a ∈ P := by
  let : IsDomain (ConjRing K F b ι) := inferInstanceAs (IsDomain (geomChart K F b))
  let j : ConjRing K F b ι →+* Ω F := (geomChart K F b).val.toRingHom
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext h
  obtain ⟨W, hw, hcen⟩ := exists_valuationSubring_center j hj P
  refine ⟨W, ⟨fun c ↦ hw (algebraMap (Kbar K F) (geomChart K F b) c), ?_⟩, hw, hcen⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hja : j a ≠ 0 := (map_ne_zero_iff j hj).mpr ha0
  by_contra! h
  let i := (algebraMap F (Ω F)).codRestrict W.toSubring h
  let : Algebra F W := i.toAlgebra
  have : IsScalarTower F W (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ht : IsIntegral W (j a)⁻¹ :=
    IsIntegral.tower_top (R := F) (Algebra.IsIntegral.isIntegral (j a)⁻¹)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := Ω F)).mp ht
  have hinv : (j a)⁻¹ ∈ W := hy ▸ y.property
  have he := (W.valuation_le_one_iff _).mpr hinv
  rw [map_inv₀] at he
  exact ((one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hja))).mpr
    ((hcen a).mpr ha)).not_ge he

/-- Specialization stays in the same component of the disjoint union of charts. -/
theorem chartPoint_specialization (η : PrimeSpectrum (ChartRing K F E s))
    {s' : Coord K F E → Bool} (q : PrimeSpectrum (ChartRing K F E s'))
    (hq : chartPoint s' q ∈ closure {chartPoint s η}) :
    s = s' := by
  classical
  by_contra h
  have hle : (chartPoint s η).asIdeal ≤ (chartPoint s' q).asIdeal :=
    (PrimeSpectrum.le_iff_mem_closure _ _).mpr hq
  let v : TowerRing K F E := Function.update 1 s 0
  have hv : v ∈ (chartPoint s η).asIdeal := by
    change v s ∈ η.asIdeal
    simp [v]
  have hw : v s' ∈ q.asIdeal := hle hv
  apply q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
  simpa only [v, Function.update_of_ne (Ne.symm h), Pi.one_apply] using hw

/-- A tuple specializing from a chart prime admits an evaluation in the
same chart, killing the original prime (draft §8, `lem:graph`). -/
theorem exists_evaluation_of_tuplePoint (η : PrimeSpectrum (ChartRing K F E s))
    {p : Nat.Primes} {e : Kbar K F →+* Qpbar p} {t : MarkedTuple φ f p e}
    {x : TowerSpace K F E} (hx : x ∈ tuplePoints E t)
    (hcl : x ∈ closure {chartPoint s η}) :
    ∃ χ : ChartRing K F E s →+* Qpbar p, η.asIdeal ≤ RingHom.ker χ ∧
      ∀ ι (a : ConjRing K F (s ι) ι), (a.val, χ (chartCoord s ι a)) ∈ t.value ι.aut := by
  classical
  obtain ⟨s', χ, -, hχ, rfl⟩ := hx
  obtain rfl := chartPoint_specialization η _ hcl
  refine ⟨χ, ?_, hχ⟩
  have hle := (PrimeSpectrum.le_iff_mem_closure _ _).mpr hcl
  intro r hr
  let v : TowerRing K F E := Function.update 0 s r
  have hv : v ∈ (chartPoint s η).asIdeal := by
    change v s ∈ η.asIdeal
    simpa [v] using hr
  have hw : v s ∈ RingHom.ker χ := (show (chartPoint s η).asIdeal ≤ _ from hle) hv
  simpa [v] using hw

/-- Localizing the geometric chart at the evaluation prime supplies a
fraction for any function or its inverse. -/
theorem exists_marked_chart_fraction (hF : IsCurveFunctionField K F)
    {p : Nat.Primes} (χ : ChartRing K F E s →+* Qpbar p)
    (i : Coord K F E) (x : Ω F) (hx : x ∈ geomField K F) :
    (∃ a b : ConjRing K F (s i) i, χ (chartCoord s i b) ≠ 0 ∧ a.val = x * b.val) ∨
    ∃ a b : ConjRing K F (s i) i, χ (chartCoord s i b) ≠ 0 ∧ a.val = x⁻¹ * b.val := by
  let P : Ideal (geomChart K F (s i)) := (RingHom.ker χ).comap (chartCoord s i)
  have : P.IsPrime := RingHom.ker_isPrime (χ.comp (chartCoord s i).toRingHom)
  obtain ⟨a, d, hd, he⟩ := exists_fraction_or_inv_geomChart hF (s i) P hx
  have hd' : χ (chartCoord s i d) ≠ 0 := hd
  rcases he with he | he
  · exact Or.inl ⟨a, d, hd', he.symm⟩
  · have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at he
      exact hd ((show d = 0 from Subtype.ext he).symm ▸ P.zero_mem)
    refine Or.inr ⟨a, d, hd', ?_⟩
    change (a : Ω F) = x⁻¹ * (d : Ω F)
    rw [he, inv_mul_cancel_left₀ hx0]

/-- At a closed coordinate the specialization prime is unchanged. The chart
pair for a rational function tests its domain at both the mark and the fixed
valuation by nonvanishing of the same denominator. -/
theorem exceptionalLoci_of_closed_coordinate (hF : IsCurveFunctionField K F)
    (η : PrimeSpectrum (ChartRing K F E s)) (i : Coord K F E)
    (hi : η.asIdeal.comap (chartCoord s i) ≠ ⊥) :
    closure {chartPoint s η} ∈ exceptionalLoci E φ f := by
  let P := η.asIdeal.comap (chartCoord s i)
  let : IsDedekindDomain (ConjRing K F (s i) i) := geomChart_isDedekindDomain hF _
  let M : IsDedekindDomain.HeightOneSpectrum (ConjRing K F (s i) i) :=
    ⟨P, inferInstance, hi⟩
  have hP : P.IsMaximal := M.isMaximal
  obtain ⟨W, ha, hw, hcen⟩ := exists_allowed_point_center (s i) i P hi
  refine ⟨isClosed_closure, .point i.aut W, ha, ?_⟩
  intro p _ e _ t y hy hcl
  obtain ⟨χ, hχ, hv⟩ := exists_evaluation_of_tuplePoint η hy hcl
  have hker : P = (RingHom.ker χ).comap (chartCoord s i) :=
    hP.eq_of_le (RingHom.ker_isPrime (χ.comp (chartCoord s i).toRingHom)).ne_top (fun _ hx ↦ hχ hx)
  have hc (a : ConjRing K F (s i) i) :
      W.valuation a.val < 1 ↔ χ (chartCoord s i a) = 0 := by
    rw [hcen, hker]
    rfl
  change ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ t.value i.aut
  intro x hx
  obtain ⟨a, b, hab, hn⟩ := exists_chart_pair χ i x (exists_marked_chart_fraction hF χ i x hx)
  rw [exists_mem_markedTuple_iff_of_fraction t χ i (hv i) hx a b hab hn,
    ne_eq, ← hc b, ← W.valuation_le_one_iff]
  have h := congrArg W.valuation hab
  rw [map_mul] at h
  constructor
  · intro hx hb
    have ha' := hn.resolve_right (not_not.mpr ((hc b).mp hb))
    apply ha' ∘ (hc a).mp
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hb
  · intro hb
    have hb' := ((W.valuation_le_one_iff _).mpr (hw b)).antisymm (le_of_not_gt hb)
    rw [hb', mul_one] at h
    exact h ▸ (W.valuation_le_one_iff _).mpr (hw a)

end Specialization

section Tuples

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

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
  obtain ⟨s, η, rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq x
  change closure {chartPoint s η} ∉ exceptionalLoci E φ f at hx
  have hgen : ∀ i, η.asIdeal.comap (chartCoord s i) = ⊥ := by
    intro i
    by_contra hi
    exact hx (exceptionalLoci_of_closed_coordinate hF η i hi)
  refine ⟨s, η, ⟨hgen, ?_⟩, rfl⟩
  intro i i' hne heq
  obtain ⟨σ, ha, -, hcross⟩ := exists_graphAut_of_coordField_eq η i i' hne hgen heq
    (fun j ↦ closure_range_conjRing hF (s j) j)
  apply hx
  refine ⟨isClosed_closure, .graph i.aut σ, ha, ?_⟩
  intro p _ e _ t y hy hcl
  obtain ⟨χ, hχ, hv⟩ := exists_evaluation_of_tuplePoint η hy hcl
  change (Prod.map σ id) ⁻¹' t.value i.aut ∈ markedResidueGraphs φ f p
  rw [markedTuple_preimage_eq_of_cross η i i' σ ha.1 hcross t χ hχ hv
    (exists_marked_chart_fraction hF χ)]
  exact t.marked _

end Tuples

/-- Both normalized affine charts are finite type over the original number field. -/
theorem finiteType_chartBase (hF : IsCurveFunctionField K F) (b : Bool) :
    Algebra.FiniteType K (chartBase K F b) := by
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  have hu : Transcendental K (chartFun K F) :=
    Classical.epsilon_spec (WeilCurves.FunctionField.exists_transcendental K F)
  let u := if b then chartFun K F else (chartFun K F)⁻¹
  have : Fact (Transcendental K u) := by
    unfold u
    split
    · exact ⟨hu⟩
    · exact ⟨WeilCurves.FunctionField.transcendental_inv hu⟩
  exact inferInstanceAs (Algebra.FiniteType K (WeilCurves.FunctionField.chartRing K u))

/-- The geometric chart is finite type over the algebraic closure of the constants. -/
theorem finiteType_geomChart (hF : IsCurveFunctionField K F) (b : Bool) :
    Algebra.FiniteType (Kbar K F) (geomChart K F b) :=
  finiteType_adjoin_image_of_fg (chartBase K F b)
    ((chartBase K F b).fg_iff_finiteType.mpr (finiteType_chartBase hF b))
    (IsScalarTower.toAlgHom K F (Ω F))

/-- Conjugating the structure map preserves finite type. -/
theorem finiteType_conjRing (hF : IsCurveFunctionField K F) (b : Bool) (ι : Coord K F E) :
    Algebra.FiniteType (Kbar K F) (ConjRing K F b ι) := by
  have h := finiteType_precomp_ringEquiv ι.aut.symm (finiteType_geomChart hF b)
  exact h

/-- **The charts are Noetherian.** The integral closure of `K[u]` in `F` is a finite
`K[u]`-module, since `F/K(u)` is finite and separable. So each chart of the curve is a finitely
generated `K`-algebra, each conjugate chart a finitely generated `K̄`-algebra, and so is their
tensor product over the finitely many coordinates. A finite product of Noetherian rings is
Noetherian. -/
theorem isNoetherianRing_towerRing (hF : IsCurveFunctionField K F) :
    IsNoetherianRing (TowerRing K F E) := by
  classical
  have : ∀ s : Coord K F E → Bool, IsNoetherianRing (ChartRing K F E s) := by
    intro s
    have : ∀ i : Coord K F E, Algebra.FiniteType (Kbar K F) (ConjRing K F (s i) i) :=
      fun i ↦ finiteType_conjRing hF _ i
    exact isNoetherianRing_piTensorProduct (Kbar K F)
      (fun i : Coord K F E ↦ ConjRing K F (s i) i)
  unfold TowerRing
  infer_instance

end SectionConjecture.PartI
