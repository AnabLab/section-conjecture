import SectionConjecture.Standard.IsogenyFactor
import OAI.AlgebraicGeometry.Picard.Homomorphisms.FiniteGeometricPoints

/-!
# A right inverse up to multiplication in arbitrary characteristic

For the factorization in draft Lemma 4.1, the integer can be chosen after passing
to the scheme-theoretic kernel. Finiteness of its rational points suffices even
when the kernel is nonreduced.
-/

open SAV CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.Picard.Homomorphisms.FiniteGeometricPoints.Construction

namespace SectionConjecture.Standard

open AV IsogenyFactor
open LogBound.Vertical (base model model_abVar points)

/-- For the isogeny step in draft Lemma 4.1 (`splitlocal.tex`, lines 145–167),
the scheme kernel is proper and its rational points inject into the given finite kernel. -/
private theorem finite_kernel_of_points {k : Type} [Field k] [IsAlgClosed k]
    {A Q : AbVar k} {f : A.Point k →+ Q.Point k} {φ : A.sch ⟶ Q.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ)
    {F : model A ⟶ model Q} (hF : F.asOver = φ) (hfin : {x : A.Point k | f x = 0}.Finite) :
    IsFinite (kernel F).alg.π := by
  have hker := AGp.isKernel_ι F
  have : Finite ((kernel F).pt (base k k)) := by
    have hi := (points A k).symm.injective.comp (hker.inj (base k k))
    refine (Set.finite_range_iff hi).mp (hfin.subset ?_)
    rintro _ ⟨x, rfl⟩
    change f ((points A k).symm ((kernel.ι F).pt (base k k) x)) = 0
    apply (points Q k).injective
    rw [← pt_points hφ hF, AddEquiv.apply_symm_apply, map_zero]
    exact (hker.exact _).apply_apply_eq_zero x
  have : Finite (Over.mk (𝟙 (Spec (.of k))) ⟶ (kernel F).over) := by
    have hb : (base k k).hom = 𝟙 (Spec (.of k)) := spec_self k
    rw [← hb]
    exact Finite.of_equiv _ ((kernel F).evalOver (base k k)).symm
  have : IsProper (kernel F).over.hom := by
    have := hker.closed
    have := (model_abVar A).proper
    change IsProper (kernel F).alg.π
    rw [← (kernel.ι F).alg.over]
    infer_instance
  exact finite_morphism_of_proper_finite_rationalPoints (kernel F).over

/-- A represented surjection with finite kernel over an algebraically closed field
has a represented right inverse up to multiplication by a positive integer.
This is the isogeny step for draft Lemma 4.1 (`splitlocal.tex`, lines 145–167).
See Milne, *Abelian Varieties* (v2.00, 2008), Proposition 7.1 and Remark 8.6. -/
theorem exists_rightInverse_nsmul_of_finite_kernel {k : Type} [Field k] [IsAlgClosed k]
    {A Q : AbVar k} {f : A.Point k →+ Q.Point k} (hf : Represented f)
    (hsurj : Function.Surjective f) (hfin : {x : A.Point k | f x = 0}.Finite) :
    ∃ (d : ℕ) (g : Q.Point k →+ A.Point k), 0 < d ∧ Represented g ∧ ∀ y, f (g y) = d • y := by
  obtain ⟨φ, hφ⟩ := hf
  have := isMonHom_of_points hφ
  obtain ⟨F, hF⟩ := exists_agpHom φ
  have hs : Surjective F.alg.hom := by
    rw [← AGp.asOver_left, hF]
    exact surjective_of_points hφ hsurj
  have hisog : AGp.Isogeny F :=
    ⟨AGp.IsogenyTheory.finite (model_abVar A) F (finite_kernel_of_points hφ hF hfin),
      AGp.IsogenyTheory.flat (model_abVar A) (model_abVar Q) F hs, hs⟩
  obtain ⟨d, U, hd, -, hU⟩ := AGp.IsogenyTheory.quasiInv hisog
  let g : Q.Point k →+ A.Point k :=
    ((points A k).symm.toAddMonoidHom.comp (U.pt (base k k))).comp (points Q k).toAddMonoidHom
  have hg (y : Q.Point k) : points A k (g y) = U.pt (base k k) (points Q k y) := by
    simp [g]
  refine ⟨d, g, Nat.pos_of_ne_zero hd, ⟨U.asOver, fun y => ?_⟩, fun y => ?_⟩
  · apply ((model A).evalOver (base k k)).injective
    change points A k (g y) = _
    rw [hg]
    exact (AGp.evalOver_asOver U (Additive.toMul y)).symm
  · apply (points Q k).injective
    rw [← pt_points hφ hF, hg, map_nsmul]
    simpa using AGp.congr_pt hU (points Q k y)

end SectionConjecture.Standard
