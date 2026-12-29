import SectionConjecture.LogBound.MovingGates.CommonChange
import SectionConjecture.LogBound.LocalSplitting.ReceiverLift

/-!
# Change of centre in all the common variables

Trmark 119–141. After correcting the designated slots the two
expansions agree on the étale coordinates. Use the image of the
specialized lift as the new centre. Formal unramifiedness gives
agreement as series on the entire chart.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts PadicMatch
open scoped Classical

namespace Receiver

variable {k R I Y A B K : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype I] [Fintype Y] [Fintype A] [Fintype B]
  {qa qb : R →+* qbar} {η : I → Option Y}
  {d : Axes B} {E E' : IntermediateField ℚ qbar}
  (l : Lift k qa (some : I → Option I)) (l' : Lift k qb η)
  (u : Axes.Inputs (d.right A) E I) (v : Axes.Inputs d E' Y)
  [NormedField K] [CompleteSpace K] (σ : qbar →+* K) (a : A → K) {b : B → K}

theorem read_spec [Algebra.FormallyUnramified (MvPolynomial I k) R]
    (hb : ∀ i, b i ≠ 0)
    (hconv : ∀ x, Absolute σ (Sum.elim a b) (l.read u x))
    (hres : ∀ x, (spec σ a (l.read u x)).coeff 0 = σ (qb x))
    (hu : ∀ i, Absolute σ (Sum.elim a b) (u.val i))
    (he : ∀ i, spec σ a (u.val i) =
      HahnSeries.C (σ (qb (coord k R i)) - σ (qa (coord k R i))) +
        up σ ((η i).elim 0 v.val)) (x : R) :
    spec σ a (l.read u x) = up σ (l'.read v x) := by
  let f := (specHom σ a hb).comp ((l.read u).codRestrict _ hconv)
  let g := (up (J := B) σ).comp (l'.read v)
  have hfg : f = g := by
    refine puiseux_ext_of (R₀ := MvPolynomial I k)
      (fun t => spec_support_nonneg σ a (l.read_nonneg u t))
      (fun t => up_support_nonneg σ (l'.read_nonneg v t)) ?_ ?_
    · refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
      · let r := algebraMap (MvPolynomial I k) R (MvPolynomial.C t)
        change spec σ a (l.read u r) = up σ (l'.read v r)
        have hh := hres r
        unfold r at *
        rw [l.read_ground, spec_C] at hh
        rw [l.read_ground, l'.read_ground, spec_C, up_C]
        exact congrArg HahnSeries.C (by
          simpa only [HahnSeries.C_apply, HahnSeries.coeff_single_same, ground,
            RingHom.comp_apply] using hh)
      · change spec σ a (l.read u (coord k R i)) = up σ (l'.read v (coord k R i))
        rw [l.read_coord, l'.read_coord, Option.elim_some,
          spec_add hb (absolute_C _) (hu i), spec_C, he i, map_add, up_C, map_sub]
        abel
    · intro t
      change (spec σ a (l.read u t)).coeff 0 = (up σ (l'.read v t)).coeff 0
      rw [coeff_up, l'.read_constant, hres]
  exact RingHom.congr_fun hfg x

variable {S : Bottom} (W : Coords S) (π : S.A →+* R)

/-- The input to the base comparison, with the difference of the
two centre values retained as the constant term. -/
theorem increment_spec (hb : ∀ i, b i ≠ 0)
    (hconv : ∀ x, Absolute σ (Sum.elim a b) (l.read u x))
    (he : ∀ x, spec σ a (l.read u x) = up σ (l'.read v x))
    (j : Fin (W.g + 1)) :
    spec σ a ((u.plug (l.increments W π)).U (some j)) =
      HahnSeries.C (σ (qb (π (W.u j))) - σ (qa (π (W.u j)))) +
        up σ ((v.plug (l'.increments W π)).U (some j)) := by
  have h := he (π (W.u j))
  have ha := hconv (π (W.u j))
  rw [← l.plug_series W π u j] at ha h
  rw [← l'.plug_series W π v j] at h
  have hc := ha.add (absolute_C (qa (π (W.u j)))).neg
  rw [add_neg_cancel_right] at hc
  rw [spec_add hb hc (absolute_C _), spec_C, map_add, up_C] at h
  rw [map_sub]
  exact (eq_sub_of_add_eq h).trans (by abel)

end Receiver
end SectionConjecture.LogBound.LocalSplitting
