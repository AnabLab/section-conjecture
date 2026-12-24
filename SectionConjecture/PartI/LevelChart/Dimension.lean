import SectionConjecture.Standard.FiberDimension
import SectionConjecture.PartI.TowerSpace
import SectionConjecture.Foundations.AbVarProduct

/-!
# Dimension of the product charts and their images

In Theorem 7.5 each coordinate chart of the original curve has dimension at most one.
Noether normalization bounds the dimension of their tensor product. A morphism of
schemes of finite type over a field cannot increase the dimension of a point closure.
-/

noncomputable section

namespace SectionConjecture.PartI

/-- A finite tensor product of affine algebras of dimension at most one over a field has
dimension at most the number of factors. Each factor is integral over at most one
Noether normalization variable, and their images together give an integral map to the
tensor product. -/
private theorem ringKrullDim_piTensorProduct_le_natCard {k I : Type*} [Field k] [Finite I]
    (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Nontrivial (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra.FiniteType k (A i)] [∀ i, Ring.KrullDimLE 1 (A i)] :
    ringKrullDim (PiTensorProduct k A) ≤ (Nat.card I : WithBot ℕ∞) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose n f hfinj hfint using fun i : I ↦ exists_integral_inj_algHom_of_fg k (A i)
  have hn (i : I) : n i ≤ 1 := by
    have hd := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      (f i) (hfinj i) (hfint i)
    rw [Nat.card_fin] at hd
    have hdim := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 (A i))
    rw [hd] at hdim
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hdim)
  let V := Σ i : I, Fin (n i)
  let T := PiTensorProduct k A
  let inc (i : I) : A i →ₐ[k] T := PiTensorProduct.singleAlgHom i
  let g : MvPolynomial V k →ₐ[k] T :=
    MvPolynomial.aeval fun x ↦ inc x.1 (f x.1 (MvPolynomial.X x.2))
  let : Algebra (MvPolynomial V k) T := g.toAlgebra
  have hint (i : I) (a : A i) : IsIntegral (MvPolynomial V k) (inc i a) := by
    let r : MvPolynomial (Fin (n i)) k →ₐ[k] MvPolynomial V k :=
      MvPolynomial.rename (fun j ↦ (⟨i, j⟩ : V))
    have hcomp : (inc i).comp (f i) = g.comp r := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, r, MvPolynomial.rename_X, g, MvPolynomial.aeval_X]
    have ha : ((inc i).comp (f i)).toRingHom.IsIntegralElem (inc i a) :=
      (hfint i a).map (inc i).toRingHom
    rw [hcomp] at ha
    exact RingHom.IsIntegralElem.of_comp ha
  have : Algebra.IsIntegral (MvPolynomial V k) T := ⟨fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [Algebra.smul_def, ← g.commutes]
      refine IsIntegral.mul (isIntegral_algebraMap (x := MvPolynomial.C c)) ?_
      rw [← Finset.univ_prod_mulSingle x, PiTensorProduct.tprod_prod]
      refine IsIntegral.prod _ fun i _ ↦ ?_
      change IsIntegral (MvPolynomial V k) (inc i (x i))
      exact hint i (x i)
    | add x y hx hy => exact hx.add hy⟩
  have hcard : Nat.card V ≤ Nat.card I := by
    apply Nat.card_le_card_of_injective (fun x : V ↦ x.1)
    rintro ⟨i, a⟩ ⟨j, b⟩ (rfl : i = j)
    congr 1
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    have h := hn i
    omega
  refine (TauCeti.ringKrullDim_le_of_isIntegral (R := MvPolynomial V k) (S := T)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hcard)

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

/-- A chart of the product of conjugates has dimension at most `[E : ℚ]`
(draft Theorem 7.5, layerfinite.tex l.232–237). -/
theorem ringKrullDim_chartRing_le (hF : IsCurveFunctionField K F)
    (s : Coord K F E → Bool) :
    ringKrullDim (ChartRing K F E s) ≤ (Module.finrank ℚ E : WithBot ℕ∞) := by
  have (i : Coord K F E) : Nontrivial (ConjRing K F (s i) i) :=
    inferInstanceAs (Nontrivial (geomChart K F (s i)))
  have (i : Coord K F E) : Algebra.FiniteType (Kbar K F) (ConjRing K F (s i) i) :=
    finiteType_conjRing hF _ i
  have (i : Coord K F E) : Ring.KrullDimLE 1 (ConjRing K F (s i) i) := by
    have : IsDedekindDomain (geomChart K F (s i)) := geomChart_isDedekindDomain hF _
    exact inferInstanceAs (Ring.KrullDimLE 1 (geomChart K F (s i)))
  refine (ringKrullDim_piTensorProduct_le_natCard (k := Kbar K F)
    (fun i : Coord K F E ↦ ConjRing K F (s i) i)).trans ?_
  apply WithBot.coe_le_coe.mpr
  apply ENat.natCast_le_natCast.mpr
  rw [Nat.card_congr (RingHom.equivRatAlgHom E (Kbar K F))]
  exact card_algHom_le_finrank ℚ E (Kbar K F)

open AlgebraicGeometry CategoryTheory

/-- Over a field, the closure of the image of a point in a chart of finite type has dimension
at most that of the chart (draft Theorem 7.5, `layerfinite.tex`, lines 236–237). -/
theorem dim_closure_image_le {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    (f : SAV.spec k R ⟶ X) (y : Spec (.of R)) :
    topologicalKrullDim (closure {f.left y}) ≤ ringKrullDim R := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have h := Standard.topologicalKrullDim_closure_image_le p X.hom f.left f.w
    (Z := closure ({y} : Set (Spec (.of R)))) isClosed_closure isIrreducible_singleton.closure
  rw [closure_image_closure f.left.continuous, Set.image_singleton] at h
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact h.trans (topologicalKrullDim_subspace_le _ _)

end SectionConjecture.PartI
