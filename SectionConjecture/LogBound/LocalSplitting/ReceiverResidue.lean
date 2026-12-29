import SectionConjecture.LogBound.LocalSplitting.ReceiverComparison
import SectionConjecture.LogBound.PadicMatch.Algebraic

/-!
# Algebraic common centre

Trmark 122–125. Take the whole residue of the corrected arc series
map, then descend it to the algebraic closure using the étale chart.
The corrected slots need only have algebraic values, even when the
chosen time and correction roots are in a completion.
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
  {qa : R →+* qbar} {η : I → Option Y}
  {d : Axes B} {E E' : IntermediateField ℚ qbar}
  (l : Lift k qa (some : I → Option I))
  (u : Axes.Inputs (d.right A) E I) (v : Axes.Inputs d E' Y)
  [NormedField K] [CompleteSpace K] (σ : qbar →+* K) (a : A → K) {b : B → K}

private theorem residue (hb : ∀ i, b i ≠ 0)
    (hconv : ∀ x, Absolute σ (Sum.elim a b) (l.read u x)) :
    ∃ g : R →+* K, ∀ x, (spec σ a (l.read u x)).coeff 0 = g x := by
  let f := (specHom σ a hb).comp ((l.read u).codRestrict _ hconv)
  have hf : ∀ x, ∀ i ∈ (f x).support, 0 ≤ i :=
    fun x => spec_support_nonneg σ a (l.read_nonneg u x)
  obtain ⟨g, hg⟩ := exists_sew_comp f hf
  refine ⟨MvPowerSeries.constantCoeff.comp g, fun x => ?_⟩
  change (f x).coeff 0 = MvPowerSeries.constantCoeff (g x)
  rw [← hg, RingHom.comp_apply, coeff_zero_sew]

variable [Algebra.Etale (MvPolynomial I k) R]

omit [Fintype Y] in
theorem exists_centre (hb : ∀ i, b i ≠ 0)
    (hconv : ∀ x, Absolute σ (Sum.elim a b) (l.read u x))
    (hu : ∀ i, Absolute σ (Sum.elim a b) (u.val i))
    (h : I → qbar)
    (he : ∀ i, spec σ a (u.val i) =
      HahnSeries.C (σ (h i)) + up σ ((η i).elim 0 v.val)) :
    ∃ qb : R →+* qbar, (∀ i, qb (coord k R i) = qa (coord k R i) + h i) ∧
      (∀ x, (spec σ a (l.read u x)).coeff 0 = σ (qb x)) := by
  obtain ⟨g, hg⟩ := residue l u σ a hb hconv
  let pt := MvPolynomial.eval₂Hom (ground (k := k) I qa)
    (fun i => qa (coord k R i) + h i)
  have hcoord : ∀ i, g (coord k R i) = σ (qa (coord k R i) + h i) := by
    intro i
    have hv : ((η i).elim 0 v.val).coeff 0 = 0 := by
      cases η i with
      | none => simp
      | some j =>
        exact not_ne_iff.mp (fun e => (v.valid j).supp 0 e |>.2.1 rfl)
    rw [← hg, l.read_coord, Option.elim_some, spec_add hb (absolute_C _) (hu i),
      spec_C, he i, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_up, hv]
    simp
  have hp : g.comp (algebraMap (MvPolynomial I k) R) = σ.comp pt := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, ← hg, l.read_ground, spec_C]
      simp [pt]
    · simpa [pt, coord] using hcoord i
  obtain ⟨qb, heq⟩ := exists_of_mem_range σ g (mem_range_of_etale σ g pt hp)
  refine ⟨qb, fun i => σ.injective ?_, fun x => (hg x).trans (RingHom.congr_fun heq.symm x)⟩
  exact (RingHom.congr_fun heq _).trans (hcoord i)

end Receiver
end SectionConjecture.LogBound.LocalSplitting
