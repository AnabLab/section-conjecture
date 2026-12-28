import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import OAI.NumberTheory.Transcendence.AffineSol

/-!
# Changing the scalar embedding on all lifts at once

Trmark 95–119 and trmean 205–226. Retain finitely many coordinates
of the point and of the full cover. The constants controlling their
transport precede both scalar embeddings and all choices of lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence
open scoped Classical

open MvPolynomial in
/-- Changing the action on the constants outside a fixed finite list
does not change which values can occur on the named functions. -/
theorem exists_rebased_sol {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (s : Finset A) :
    ∃ t : Finset k, ∀ {Ω : Type} [CommRing Ω] (i j : k →+* Ω), (∀ a ∈ t, i a = j a) →
      ∀ x : Sol i A, ∃ y : Sol j A, ∀ a ∈ s, y a = x a := by
  classical
  obtain ⟨v, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨u, hu⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance
    (RingHom.ker f.toRingHom)
  choose l hl using (show Function.Surjective f from hf)
  let p := u ∪ s.image l
  refine ⟨p.biUnion (fun q => q.support.image q.coeff), fun {Ω} _ i j hij x => ?_⟩
  let y (a : v) := x (f (X a))
  have he : eval₂Hom i y = x.toRingHom.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      change i c = x (f (algebraMap k _ c))
      rw [f.commutes, x.commutes]
    · exact fun a => eval₂Hom_X' _ _ _
  let := j.toAlgebra
  let w : MvPolynomial v k →ₐ[k] Ω := aeval y
  have hw (q : MvPolynomial v k) (hq : q ∈ p) : w q = x (f q) := by
    change eval₂Hom j y q = (x.toRingHom.comp f.toRingHom) q
    rw [← he, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq, eval₂_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hij _ (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _ hd⟩)]
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker w.toRingHom := by
    rw [← hu]
    refine Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr ?_
    have hq' : q ∈ RingHom.ker f.toRingHom := hu ▸ Ideal.subset_span hq
    have hz : f q = 0 := RingHom.mem_ker.mp hq'
    exact (hw q (Finset.mem_union_left _ hq)).trans (by rw [hz, map_zero])
  let z := f.liftOfSurjective hf w hk
  refine ⟨⟨z.toRingHom, z.commutes⟩, fun a ha => ?_⟩
  change z a = x a
  have h := hw (l a) (Finset.mem_union_right _ (Finset.mem_image_of_mem l ha))
  rw [← hl a]
  unfold z
  rw [AlgHom.liftOfSurjective_apply]
  exact h

namespace RebasePoints

variable {k A B Ω : Type} [Field k] [CommRing A] [CommRing B] [CommRing Ω] [Algebra k A]

/-- Test equality in one fibre on a finite generating set. -/
theorem ext {s : Finset A} (hs : Algebra.adjoin k (s : Set A) = ⊤)
    {i : k →+* Ω} {x y : Sol i A} (h : ∀ a ∈ s, x a = y a) : x = y := by
  let := i.toAlgebra
  apply (Sol.equivAlgHom (R := k) (L := Ω) (A := A)).injective
  exact AlgHom.ext_of_adjoin_eq_top hs (fun a ha => h a ha)

/-- Apply the change of constants on the values of a solution. -/
def mapEquiv {R E Ω : Type} [CommRing R] [CommRing E] [CommRing Ω] [Algebra R E]
    {x y : R →+* Ω} (g : Ω ≃+* Ω) (h : g.toRingHom.comp x = y) :
    Sol x E ≃ Sol y E where
  toFun p := (p.map g.toRingHom).ofEq h
  invFun p := (p.map g.symm.toRingHom).ofEq (by
    rw [← h]
    exact RingHom.ext fun a => g.symm_apply_apply _)
  left_inv p := Sol.ext fun _ => g.symm_apply_apply _
  right_inv p := Sol.ext fun _ => g.apply_symm_apply _

variable [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
private theorem inverse_on_generators (g : k ≃+* k)
    {s : Finset A} (hs : Algebra.adjoin k (s : Set A) = ⊤)
    (u : Sol ((algebraMap k A).comp g.toRingHom) A)
    (v : Sol ((algebraMap k A).comp g.symm.toRingHom) A)
    (hu : ∀ a ∈ s, u a = a) (hv : ∀ a ∈ s, v a = a) :
    Function.LeftInverse v u := by
  let w : Sol (algebraMap k A) A :=
    ⟨v.toRingHom.comp u.toRingHom, fun a => by
      change v (u (algebraMap k A a)) = _
      rw [u.commutes]
      exact (v.commutes (g a)).trans (congrArg (algebraMap k A) (g.symm_apply_apply a))⟩
  have he : w = (⟨RingHom.id A, fun _ => rfl⟩ : Sol (algebraMap k A) A) :=
    ext hs fun a ha => (congrArg v (hu a ha)).trans (hv a ha)
  exact fun a => DFunLike.congr_fun he a

/-- Change the coefficients on the algebra itself. Consequently the
comparison applies to whole families of points and to formal lifts. -/
theorem onAlgebra (s : Finset A) :
    ∃ t : Finset k, ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
      ∃ f : A ≃+* A, (∀ c, f (algebraMap k A c) = algebraMap k A (g c)) ∧
        ∀ a ∈ s, f a = a := by
  obtain ⟨v, hv⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨t, ht⟩ := exists_rebased_sol (k := k) (s ∪ v)
  refine ⟨t, fun g hg => ?_⟩
  let e : Sol (algebraMap k A) A := ⟨RingHom.id A, fun _ => rfl⟩
  have lift (b : k ≃+* k) (hb : ∀ a ∈ t, b a = a) :=
    ht (algebraMap k A) ((algebraMap k A).comp b.toRingHom)
      (fun a ha => congrArg (algebraMap k A) (hb a ha).symm) e
  obtain ⟨u, hu⟩ := lift g hg
  obtain ⟨w, hw⟩ := lift g.symm (fun a ha => g.symm_apply_eq.mpr (hg a ha).symm)
  have hu' (a) (ha : a ∈ v) : u a = a := hu a (Finset.mem_union_right _ ha)
  have hw' (a) (ha : a ∈ v) : w a = a := hw a (Finset.mem_union_right _ ha)
  have hl := inverse_on_generators g hv u w hu' hw'
  have hr := inverse_on_generators g.symm hv w u hw' hu'
  exact ⟨RingEquiv.ofBijective u.toRingHom ⟨hl.injective, hr.surjective⟩, u.commutes,
    fun a ha => hu a (Finset.mem_union_left _ ha)⟩

variable [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Algebra.FiniteType k B]

/-- Change both rings in a commuting square, keeping the chosen
functions on the base and the cover fixed. -/
theorem diagram (s : Finset A) (u : Finset B) :
    ∃ t : Finset k, ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
      ∃ (f : A ≃+* A) (j : B ≃+* B),
        (∀ c, f (algebraMap k A c) = algebraMap k A (g c)) ∧
        (∀ a ∈ s, f a = a) ∧ (∀ b ∈ u, j b = b) ∧
        ∀ a, j (algebraMap A B a) = algebraMap A B (f a) := by
  obtain ⟨v, hv⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨r, hr⟩ := onAlgebra (k := k) (s ∪ v)
  obtain ⟨t, ht⟩ := onAlgebra (k := k) (u ∪ v.image (algebraMap A B))
  refine ⟨r ∪ t, fun g hg => ?_⟩
  obtain ⟨f, hf, hf'⟩ := hr g (fun a ha => hg a (Finset.mem_union_left _ ha))
  obtain ⟨j, hj, hj'⟩ := ht g (fun a ha => hg a (Finset.mem_union_right _ ha))
  refine ⟨f, j, hf, fun a ha => hf' a (Finset.mem_union_left _ ha),
    fun b hb => hj' b (Finset.mem_union_left _ hb), ?_⟩
  let l : Sol ((algebraMap k B).comp g.toRingHom) A :=
    ⟨j.toRingHom.comp (algebraMap A B), fun c => by
      change j (algebraMap A B (algebraMap k A c)) = _
      rw [← IsScalarTower.algebraMap_apply]
      exact hj c⟩
  let r : Sol ((algebraMap k B).comp g.toRingHom) A :=
    ⟨(algebraMap A B).comp f.toRingHom, fun c => by
      change algebraMap A B (f (algebraMap k A c)) = _
      rw [hf, ← IsScalarTower.algebraMap_apply]
      rfl⟩
  have he : l = r := ext hv fun a ha =>
    (hj' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))).trans
      (congrArg (algebraMap A B) (hf' _ (Finset.mem_union_right _ ha)).symm)
  exact fun a => DFunLike.congr_fun he a

section Fibres
variable {R E Ω : Type} [CommRing R] [CommRing E] [CommRing Ω] [Algebra R E]

/-- Precompose each lift by the comparison upstairs. The inverse
uses the inverse comparison, so no lifts are discarded. -/
def changeFibre {x y : R →+* Ω} (g : Ω ≃+* Ω) (j : E ≃+* E) (f : R ≃+* R)
    (hj : ∀ a, j (algebraMap R E a) = algebraMap R E (f a))
    (hy : ∀ a, y a = g (x (f a))) : Sol x E ≃ Sol y E where
  toFun p := ⟨g.toRingHom.comp (p.toRingHom.comp j.toRingHom), fun a => by
    change g (p (j (algebraMap R E a))) = y a
    rw [hj, p.commutes, hy]⟩
  invFun p := ⟨g.symm.toRingHom.comp (p.toRingHom.comp j.symm.toRingHom), fun a => by
    change g.symm (p (j.symm (algebraMap R E a))) = x a
    have he : j.symm (algebraMap R E a) = algebraMap R E (f.symm a) :=
      j.symm_apply_eq.mpr (by rw [hj, f.apply_symm_apply])
    rw [he, p.commutes, hy, f.apply_symm_apply, g.symm_apply_apply]⟩
  left_inv p := Sol.ext fun a => by
    change g.symm (g (p (j (j.symm a)))) = p a
    rw [j.apply_symm_apply, g.symm_apply_apply]
  right_inv p := Sol.ext fun a => by
    change g (g.symm (p (j.symm (j a)))) = p a
    rw [j.symm_apply_apply, g.apply_symm_apply]

end Fibres
end RebasePoints
end SectionConjecture.LogBound.TraceCharts
