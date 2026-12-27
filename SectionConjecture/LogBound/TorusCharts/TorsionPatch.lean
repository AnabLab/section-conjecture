import SectionConjecture.LogBound.TorusCharts.TorsionCentre

/-!
# Reading torsion on an affine patch

Transfer the choice in trperiod 398–408 to the point functor used by
the scalar chart. Retain an extra nonvanishing on the patch.
-/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory PrimeSpectrum OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

open Vertical

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {G : AbVar k} {n N : ℕ}

/-- Underlying point of a specialization. -/
private theorem spec_point (a : R →ₐ[k] k) :
    (specMap a).left (default : PrimeSpectrum k) =
      (⟨RingHom.ker a, RingHom.ker_isPrime a⟩ : PrimeSpectrum R) := by
  change PrimeSpectrum.comap a.toRingHom (default : PrimeSpectrum k) = _
  rw [show (default : PrimeSpectrum k) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
  rfl

/-- An affine open of the total space around any point, inside any
specified open neighbourhood. -/
theorem patchWithin (A : AGp (Sp k)) (x : A.ratPt)
    (W : A.alg.X.Opens) (hx : x.val.support ∈ W) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (i : spec k R ⟶ A.over),
      IsOpenImmersion i.left ∧ Set.range i.left ⊆ (W : Set A.alg.X) ∧
      ∃ a : R →ₐ[k] k, specMap a ≫ i = (A.evalOver (base k k)).symm x := by
  obtain ⟨R, f, hf, hmem, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let : Algebra k R := (Spec.preimage (f ≫ A.alg.π)).hom.toAlgebra
  let i : spec k R ⟶ A.over := Over.homMk f (Spec.map_preimage _).symm
  have : IsOpenImmersion i.left := hf
  refine ⟨R, inferInstance, inferInstance, i, this, hsub, lift_spec_patch i _ ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim (α := PrimeSpectrum k) p (IsLocalRing.closedPoint k)]
  exact hmem

/-- Specialize a point of the universal extension supplied by an
open immersion, with the denominator still nonzero. -/
theorem torsionPatch [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (V : Universal G n) (hN : 0 < N) (i : spec k R ⟶ V.E.total.over)
    [IsOpenImmersion i.left] (a : R →ₐ[k] k) {d : R} (hd : a d ≠ 0) :
    ∃ (q : R →ₐ[k] k) (m : ℕ), 0 < m ∧ m.Coprime N ∧
      m • V.family.map q (V.E.total.evalOver (base k R) i) = 0 ∧ q d ≠ 0 := by
  let U : V.E.total.alg.X.Opens := ⟨i.left '' (basicOpen d : Set (PrimeSpectrum R)),
    i.left.isOpenEmbedding.isOpenMap _ (basicOpen d).2⟩
  have hne : (U : Set V.E.total.alg.X).Nonempty :=
    ⟨_, ⟨RingHom.ker a, RingHom.ker_isPrime a⟩, (mem_basicOpen _ _).mpr hd, rfl⟩
  obtain ⟨t, m, hm, hp, ht, w, hw, he⟩ := torsionCentre V hN U hne
  let F := (V.E.total.evalOver (base k k)).symm t
  have hF (p : PrimeSpectrum k) : F.left p = t.val.support := by
    rw [Subsingleton.elim (α := PrimeSpectrum k) p (IsLocalRing.closedPoint k)]
    rfl
  obtain ⟨q, hq⟩ := lift_spec_patch i F (by
    rintro _ ⟨p, rfl⟩
    exact ⟨w, he.trans (hF p).symm⟩)
  have eq : V.family.map q (V.E.total.evalOver (base k R) i) = t := by
    change (V.E.total.evalOver (base k k)) (specMap q ≫ i) = t
    exact (congrArg (V.E.total.evalOver (base k k)) hq).trans (Equiv.apply_symm_apply _ _)
  refine ⟨q, m, hm, hp, by rwa [eq], ?_⟩
  have hw' : (specMap q).left (default : PrimeSpectrum k) = w := by
    apply i.left.isOpenEmbedding.injective
    exact (congrArg (fun g => g.left (default : PrimeSpectrum k)) hq).trans
      ((hF _).trans he.symm)
  rw [spec_point] at hw'
  rw [← hw'] at hw
  exact (mem_basicOpen _ _).mp hw

end SectionConjecture.LogBound.TorusCharts
