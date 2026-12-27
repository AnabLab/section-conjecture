import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.IntrinsicRankAnnihilation
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.KilledGroupEtale
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Unit

/-!
# Finite commutative group schemes in characteristic zero

Over a field of characteristic `0` they are étale. Draft §4, `splitlocal.tex` l.22–26, uses this for
the kernel of an isogeny: over an algebraically closed field it is a constant group, so taking the
quotient by it is taking the quotient by its points (`PartI/SplitNear/KernelQuotient.lean`).
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.IntrinsicRankAnnihilation.Construction
  (NormCharacters.finiteGroup_power_rank)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.KilledGroupEtale.Construction
  (flatGroup_etale_of_killed)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Unit.Construction
  (positive_integer_unit_on_characteristic_zero_base)

universe u

/-- **Standard result.** A finite commutative group scheme `G` over a field `k` of characteristic
`0` is étale. This is a case of Cartier's theorem, that every group scheme locally of finite type
over `k` is smooth (Stacks Project, Lemma 39.8.2, Tag 047N).

Searched Mathlib, TauCeti and openai/math. The last two have Cartier's theorem, for Hopf algebras of
finite type (`TauCeti.smoothCommHopfAlgProperty_of_charZero`) and for commutative algebraic groups
(`OAI.NumberTheory.Transcendence.AGp.cartier`). The finite case for group objects of
`Over (Spec k)` was not found, but it follows directly from two other results of openai/math.

Proof: the order `n` of `G` kills `G` (`finiteGroup_power_rank`). It is positive, as `G` has a unit
section, so it is invertible in `k`. A flat commutative group scheme of finite presentation that is
killed by an invertible integer is étale (`flatGroup_etale_of_killed`). -/
theorem etale_of_isFinite_of_charZero {k : Type u} [Field k] [CharZero k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G] [IsFinite G.hom] : Etale G.hom := by
  have hs : Surjective G.hom := by
    have : Surjective (η[G].left ≫ G.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Surjective (𝟙 _))
    exact Surjective.of_comp η[G].left G.hom
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  exact flatGroup_etale_of_killed G _
    (positive_integer_unit_on_characteristic_zero_base (𝟙 _) _
      ((Scheme.Hom.one_le_finrank_iff_surjective G.hom).mpr hs s))
    (NormCharacters.finiteGroup_power_rank k (Grp.mk G) s)

end SectionConjecture.Standard
