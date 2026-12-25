import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Algebra.Module.Cardinality
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# Moving a local point on a standard smooth curve

Vary a coordinate outside the invertible Jacobian minor. Over a countable base field
we can take this coordinate transcendental, so the resulting point has zero kernel.
-/

noncomputable section

namespace SectionConjecture.Standard

open MvPolynomial Filter Topology
open scoped ContDiff

open OAI.NumberTheory.Transcendence.PolyImplicit in
/-- A nonzero Jacobian minor allows the unused coordinate to vary locally among common zeros. -/
theorem eventually_exists_aeval_zero {K F ι σ : Type} [Field K] [NontriviallyNormedField F]
    [CompleteSpace F] [Algebra K F] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (p : σ → MvPolynomial ι K) (x : ι → F) (hx : ∀ j, aeval x (p j) = 0)
    (m : σ → ι) (i : ι) (hi : i ∉ Set.range m)
    (hdet : (Matrix.of fun a b ↦ aeval x (pderiv (m a) (p b))).det ≠ 0) :
    ∀ᶠ t in 𝓝 (x i), ∃ y : ι → F, y i = t ∧ ∀ j, aeval y (p j) = 0 := by
  let d (j : σ) : (ι → F) →L[F] F := fderiv F (fun y ↦ aeval y (p j)) x
  have hd (j : σ) : HasStrictFDerivAt (fun y : ι → F ↦ aeval y (p j)) (d j) x :=
    ((contDiff_aeval (n := ω) (p j)).analyticOnNhd x (Set.mem_univ _)).hasStrictFDerivAt
  have hdSingle (j : σ) (k : ι) : d j (Pi.single k 1) = aeval x (pderiv k (p j)) :=
    fderiv_aeval_single (p j) x k
  let f (y : ι → F) : F × (σ → F) := (y i, fun j ↦ aeval y (p j))
  let D : (ι → F) →L[F] F × (σ → F) :=
    (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.pi d)
  have hf : HasStrictFDerivAt f D x :=
    (hasStrictFDerivAt_apply (𝕜 := F) i x).prodMk (hasStrictFDerivAt_pi.mpr hd)
  have hD : D.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨t, v⟩
    let A : Matrix σ σ F := Matrix.of fun a b ↦ aeval x (pderiv (m a) (p b))
    have hA : Function.Surjective A.vecMul :=
      Matrix.vecMul_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
    obtain ⟨u, hu⟩ := hA (fun j ↦ v j - t * d j (Pi.single i 1))
    let y : ι → F := t • Pi.single i 1 + ∑ a, u a • Pi.single (m a) 1
    refine ⟨y, Prod.ext ?_ (funext fun j ↦ ?_)⟩
    · have him (a : σ) : i ≠ m a := fun h ↦ hi ⟨a, h.symm⟩
      change y i = t
      simp [y, him]
    · change d j y = v j
      simp only [y, map_add, map_sum, map_smul, smul_eq_mul, hdSingle j (m _)]
      have huj : (∑ a, u a * aeval x (pderiv (m a) (p j))) =
          v j - t * d j (Pi.single i 1) := by
        simpa [Matrix.vecMul_apply_eq_sum, A] using congrFun hu j
      rw [huj, add_comm, sub_add_cancel]
  have hRange : Set.range f ∈ 𝓝 (f x) := by
    rw [← hf.map_nhds_eq_of_surj hD]
    exact Filter.range_mem_map
  have hfx : f x = (x i, 0) := Prod.ext rfl (funext hx)
  have htendsto : Tendsto (fun t : F ↦ (t, (0 : σ → F))) (𝓝 (x i)) (𝓝 (f x)) := by
    rw [hfx]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [htendsto.eventually hRange] with t ht
  obtain ⟨y, hy⟩ := ht
  exact ⟨y, congrArg Prod.fst hy, fun j ↦ congrFun (congrArg Prod.snd hy) j⟩

/-- Over a countable field, every neighbourhood in a complete nontrivially normed extension
contains a transcendental element. -/
private theorem frequently_transcendental {K F : Type} [Field K] [Countable K]
    [NontriviallyNormedField F] [CompleteSpace F] [Algebra K F] (x : F) :
    ∃ᶠ t in 𝓝 x, Transcendental K t :=
  mem_closure_iff_frequently.mp (((Algebraic.countable K F).dense_compl F) x)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A common zero of the presentation relations gives a point of the affine chart. -/
private theorem hom_of_relations {S ι σ : Type} [CommRing S] [Algebra K S]
    (P : Algebra.Presentation K S ι σ) (y : ι → F) (hy : ∀ j, aeval y (P.relation j) = 0) :
    ∃ φ : S →ₐ[K] F, ∀ i, φ (P.val i) = y i := by
  have h : RingHom.ker (aeval (R := K) P.val).toRingHom ≤
      RingHom.ker (aeval (R := K) y).toRingHom := by
    change RingHom.ker (aeval (R := K) P.val) ≤ _
    rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hy j
  refine ⟨AlgHom.liftOfSurjective _ P.aeval_val_surjective _ h, fun i ↦ ?_⟩
  have hi := DFunLike.congr_fun (AlgHom.liftOfSurjective_comp _ P.aeval_val_surjective _ h) (X i)
  simpa only [AlgHom.comp_apply, aeval_X] using hi

/-- On a one-dimensional affine variety, a point with a transcendental coordinate
lies over the generic point. A nonzero kernel would be maximal, so Zariski's lemma
would make every coordinate algebraic. -/
private theorem injective_of_transcendental_coord {S : Type} [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [Ring.DimensionLEOne S]
    (φ : S →ₐ[K] F) (a : S) (ha : Transcendental K (φ a)) : Function.Injective φ := by
  apply (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr
  by_contra hn
  have : (RingHom.ker φ).IsMaximal := Ring.DimensionLEOne.maximalOfPrime hn
    (RingHom.ker_isPrime φ)
  let : Field (S ⧸ RingHom.ker φ) := Ideal.Quotient.field _
  have : Algebra.FiniteType K (S ⧸ RingHom.ker φ) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ_surjective K _)
  have : Module.Finite K (S ⧸ RingHom.ker φ) := finite_of_finite_type_of_isJacobsonRing K _
  apply ha
  have h := (Algebra.IsAlgebraic.isAlgebraic (R := K)
    (Ideal.Quotient.mk (RingHom.ker φ) a)).algHom (Ideal.kerLiftAlg φ)
  rwa [Ideal.kerLiftAlg_mk] at h

/-- On a standard smooth curve chart over a countable field, a point over a complete
nontrivially normed field can be moved to a point with injective coordinate map
(draft §5, `splitglobal.tex` lines 15–17). -/
theorem exists_injective_of_standardSmooth {F : Type} [NontriviallyNormedField F]
    [CompleteSpace F] [Algebra K F] [Countable K] (S : Type) [CommRing S]
    [Algebra K S] [Algebra.FiniteType K S] [Ring.DimensionLEOne S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K S] (z : S →ₐ[K] F) :
    ∃ φ : S →ₐ[K] F, Function.Injective φ := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 1) (R := K) (S := S)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range P.map := by
    by_contra! h
    have hle := Nat.card_le_card_of_surjective P.map (show Function.Surjective P.map from h)
    change Nat.card ι - Nat.card σ = 1 at hdim
    omega
  let x := fun a ↦ z (P.val a)
  have hx (j : σ) : aeval x (P.relation j) = 0 := by
    rw [← MvPolynomial.comp_aeval_apply, P.aeval_val_relation, map_zero]
  have hdet : (Matrix.of fun a b ↦ aeval x (pderiv (P.map a) (P.relation b))).det ≠ 0 := by
    have he : Matrix.of (fun a b ↦ aeval x (pderiv (P.map a) (P.relation b))) =
        (aeval x).mapMatrix P.jacobiMatrix := by
      ext a b
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
    rw [he, ← AlgHom.map_det, ← MvPolynomial.comp_aeval_apply, ← P.algebraMap_apply,
      ← P.jacobian_eq_jacobiMatrix_det]
    exact (P.jacobian_isUnit.map z).ne_zero
  have h := eventually_exists_aeval_zero P.relation x hx P.map i hi hdet
  obtain ⟨t, ht, y, hyt, hy⟩ := ((frequently_transcendental (K := K) (x i)).and_eventually h).exists
  obtain ⟨φ, hφ⟩ := hom_of_relations P.toPresentation y hy
  exact ⟨φ, injective_of_transcendental_coord φ (P.val i) (by rwa [hφ, hyt])⟩

end SectionConjecture.Standard
