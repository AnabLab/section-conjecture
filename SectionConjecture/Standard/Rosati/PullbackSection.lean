import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# Pullback sections and ample twists

The divisor in the Rosati positivity argument of Milne, *Abelian Varieties*, Theorem 17.3,
comes from a section vanishing on part of the image of a nonzero endomorphism. This is used
for the real homomorphism calculus in §2 of *The Abelian Zilber–Pink Conjecture*.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k]

/-- A positive power of the pullback by a nonzero endomorphism has a nonzero section
with a zero, as in Milne, *Abelian Varieties*, Theorem 17.3. -/
theorem exists_pullback_section [IsAlgClosed k] {A : AGp (Sp k)} (hA : A.AbVar)
    (H : A.alg.X.Line) (hH : H.IsAmple) (f : A.End) (hf : f ≠ 0) :
    ∃ (r : ℕ) (s : A.alg.X.Raw), 0 < r ∧ ((f.alg.hom.lineMap H) ^ r).Reg s ∧
      s ≠ 0 ∧ ∃ x, ¬ IsUnit (s x) := by
  obtain ⟨x, y, U, hx, hy⟩ : ∃ (x y : A.alg.X) (U : A.alg.X.Opens),
      f.alg.hom x ∈ U ∧ f.alg.hom y ∉ U := by
    by_contra! h
    have hconst (x y : A.alg.X) : f.alg.hom x = f.alg.hom y :=
      (inseparable_iff_forall_isOpen.mpr fun V hV =>
        ⟨h x y ⟨V, hV⟩, h y x ⟨V, hV⟩⟩).eq
    have := hA.toGood.geomIntegral
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.alg.π
    apply hf
    apply AGp.alg_injective
    apply SFT.Hom.ext
    refine ext_of_apply_eq A.alg.π Set.univ isOpen_univ.isLocallyClosed dense_univ
      (fun x _ _ => ?_) (f.alg.over.trans (0 : A ⟶ A).alg.over.symm)
    have he := hconst x ((0 : A ⟶ A).alg.hom x)
    rwa [← Scheme.Hom.comp_apply, ← SFT.comp_hom, ← AGp.comp_alg, Limits.zero_comp] at he
  obtain ⟨r, hr, t, ht, htx, _, hU⟩ := hH.exists_unitOpen_le hx
  refine ⟨r, f.alg.hom.rawMap t, hr, ?_, ?_, y, ?_⟩
  · rw [← map_pow]
    exact ht.pull f.alg.hom
  · have hu := (f.alg.hom.isUnit_rawMap t x).mpr (ht.mem_unitOpen.mp htx)
    exact fun e => hu.ne_zero (congrFun e x)
  · exact fun hu => hy (hU (ht.mem_unitOpen.mpr ((f.alg.hom.isUnit_rawMap t y).mp hu)))

/-- The twists by nonnegative powers of the pullback remain ample in the positivity
argument of Milne, *Abelian Varieties*, Theorem 17.3. -/
theorem ample_mul_pullback_pow {A : AGp (Sp k)} (L H : A.alg.X.Line)
    (hL : L.IsAmple) (hH : H.IsAmple) (f : A.End) (a : ℕ) :
    (L * (f.alg.hom.lineMap H) ^ a).IsAmple := by
  obtain ⟨r, hr, h⟩ := hH.exists_globallyGenerated
  rw [← LineBundle.isAmple_pow_iff hr, mul_pow, pow_right_comm, ← map_pow]
  exact (hL.pow hr).mul_globallyGenerated ((h.pull f.alg.hom).pow a)

end SectionConjecture.Standard.Rosati
