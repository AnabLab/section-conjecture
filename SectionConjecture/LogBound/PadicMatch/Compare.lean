import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# Comparing two marking systems

trmark l.256–267 and trradius l.373–392: at a receiver the markings of the common calculation and
those of the arc calculation are related by one constant bijection of the marking sets. Over `p`
a pointwise comparison is not enough, since `p`-adic disks are totally disconnected. Instead the
two systems are compared as ring maps into a single integral domain of series (after the arc
expansions are re-centred). There openai/math's `Torsor.unique_push` gives one group element.

* `existsUnique_push_eq`: two ring maps from the level into any integral domain that agree on
  the base and on the line coordinate differ by a unique element of the group. This is
  `MarkedChart.exists_push_eq_of` for any codomain.
* `push_comp_ringHom`: the action commutes with ring maps of the codomain (re-centring,
  specialization, evaluation), so one comparison carries over to all of them.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts

variable {S : Bottom} (M : MarkedChart S)

/-- **Two marking systems differ by one group element.** Two ring maps from the level into an
integral domain that agree on the base and on the line coordinate differ by a unique element of
the group. -/
theorem existsUnique_push_eq {R : Type*} [CommRing R] [IsDomain R] {y z : M.F.A →+* R}
    (hb : ∀ x : S.A, y (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) =
      z (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)))
    (hw : y (algebraMap S.C.B M.F.A S.C.w) = z (algebraMap S.C.B M.F.A S.C.w)) :
    ∃! g : M.G, M.F.push g y = z := by
  have := CompositeHeights.countable_cage S.C
  exact M.F.unique_push y z (S.C.hom_ext hb hw)

/-- The action of the group commutes with ring maps of the codomain. -/
theorem push_comp_ringHom {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (g : M.G)
    (y : M.F.A →+* R) : M.F.push g (φ.comp y) = φ.comp (M.F.push g y) := rfl

end SectionConjecture.LogBound.PadicMatch
