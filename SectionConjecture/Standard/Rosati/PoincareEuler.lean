import SectionConjecture.Standard.PolarizationTranslation
import SectionConjecture.Standard.Rosati.EulerIsogeny
import SectionConjecture.Standard.Rosati.EulerPolynomial
import SectionConjecture.Standard.Rosati.ProductIsogeny
import SectionConjecture.Standard.TateDegree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Twists of the Poincaré bundle

For a biadditive class `T` on `A × B` and a class `U` from `B`, pulling `T + m U`
back by multiplication by `m` on the first factor gives `m (T + U)`. If the two
dimensions are equal, the degree of this isogeny exhausts the degree bound
for the Euler polynomial. Thus `χ(T + m U)` is constant.

This gives the numerical comparison used for Rosati positivity in §2,
`lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture*. It leaves
the normalization of the Euler characteristic of the Poincaré bundle open.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] {A B D : AGp (Sp k)}

private theorem picMap_mul_left {T : AGp.Bi A B} (ht : AGp.IsBi A B T) (m : ℕ) :
    (AGp.prodMap (m : A.End) (𝟙 B)).alg.hom.picMap T = m • T := by
  have h := (T.pull (m : A.End) (𝟙 B)).eval_identity
  rw [AGp.Bi.eval_pull, AGp.end_natCast, Sec.map_nsmulHom, Sec.map_id, Sec.map_id,
    ht.nsmul_left, AGp.Bi.eval_identity] at h
  rw [AGp.end_natCast]
  exact h.symm

variable [IsAlgClosed k]

/-- Twisting a biadditive class by a line bundle on the second factor preserves
its Euler characteristic when the dimensions agree. -/
theorem euler_bi_twist (hA : A.AbVar) (hB : B.AbVar) (hd : B.dim = A.dim)
    {T : AGp.Bi A B} (ht : AGp.IsBi A B T) (M : B.alg.X.Pic) :
    (T + (AGp.snd A B).alg.hom.picMap M).euler (A.prod B).alg.π =
      T.euler (A.prod B).alg.π := by
  have hp := hA.prod hB
  have := hp.proper
  have hdim : Order.krullDim (A.prod B).alg.X ≤ ↑(2 * A.dim) := by
    rw [← Scheme.topologicalKrullDim_eq, hp.toGood.topologicalKrullDim, AGp.dim_prod,
      hd, two_mul]
  refine euler_add_eq_of_scaling _ hdim _ _ ?_
  intro m hm
  have hi : AGp.Isogeny (m : A.End) := by
    rw [AGp.end_natCast]
    exact AGp.DualTheory.mul hA m hm.ne'
  obtain ⟨ℓ, _, hℓ⟩ := FFPoly.exists_ell k
  obtain ⟨hf, hdeg⟩ := isogeny_prodMap_id B hi
  have h := euler_isogeny hf (T + m • (AGp.snd A B).alg.hom.picMap M)
  rw [map_add, picMap_mul_left ht, map_nsmul, Scheme.Hom.picMap_picMap,
    ← SFT.comp_hom, ← AGp.comp_alg, AGp.prodMap_snd, Category.comp_id,
    hdeg, TateDegree.degree_natCast hℓ hA hA.toGood.rdim_eq m hi, Nat.cast_pow] at h
  rw [smul_add]
  exact h

/-- The Euler characteristic in van der Geer–Moonen, *Abelian Varieties*,
Chapter IX, proof of (9.11), scales by the isogeny degree, independently of the
twist. No value for the Euler characteristic of `P` is required. -/
theorem euler_poincare_relative {P : AGp.Bi A D} {u : B ⟶ D} (hP : AGp.IsDual A D P)
    (hB : B.AbVar) (hu : AGp.Isogeny u) (M : B.alg.X.Pic) :
    (P.pull (𝟙 A) u + (AGp.snd A B).alg.hom.picMap M).euler (A.prod B).alg.π =
      u.degree * P.euler (A.prod D).alg.π := by
  have := (hP.left.prod hP.right).proper
  have hd := (AGp.IsogenyTheory.dim hB hP.right hu).trans (AGp.DualTheory.dim hP)
  obtain ⟨hf, hdeg⟩ := isogeny_id_prodMap A hu
  rw [euler_bi_twist hP.left hB hd (hP.bi.pull _ _), AGp.Bi.pull, euler_isogeny hf, hdeg]

end SectionConjecture.Standard.Rosati
