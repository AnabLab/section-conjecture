import SectionConjecture.LogBound.SeedEstimates.BranchVelocity

/-!
# Both terminal torus tuples on the given marking cover

The endpoint of a branch reads the same localized units as the desk.
For an undisplaced common argument these are the original algebraic
coordinates. On the sampled arc the unit calculation survives displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

/-- Apply to the terminal evaluation in the radial path of `marked_legs`. -/
theorem TorusSamples.Reserved.Sample.endpoint_ne_zero
    {h : ℕ} {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
    (b : TorusSamples.Reserved.Sample slots) {R : Type} [CommRing R]
    (q : R →+* ℂ) (z : Fin h → Rˣ)
    (last : ∀ j, q (z j).val = b.point (slots (.inl j))) (j : Fin h) :
    b.point (slots (.inl j)) ≠ 0 := by
  rw [← last]
  exact ((z j).isUnit.map q).ne_zero

namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open SAV AV Vertical TorusCharts PeriodFlags Division JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} [Algebra k K]
    [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    [Tangent.Current] {Pd : Desk K → Prop} {Dd : Subtype Pd} {ok : Inputs Pd}
    {h d R : ℕ} {D : Module.Basis (Fin (n + (Vertical.model G).dim)) k W.E.total.ratLie}
    (dim : h = n + (Vertical.model G).dim)
    {t : FrameData ((U.flagData hh hinj D).inArity dim) d R} (c : JetChart t Dd.1)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : Dd.1.A →+* A)
    (overlap : ∀ x y, U.toField hh hinj x = Dd.1.val y → algebraMap (Localization.Away U.h) A x = ι y)
    (live : LivePlan ok Dd) {N : Type} [Finite N] (π : MvPolynomial N ℚ →+* Dd.1.A)
    (onto : Function.Surjective π) {q : M.Cover A →+* ℂ}
    {β : unitInterval → Localization.Away M.d →+* ℂ} (v : EmbeddingReturn Dd.1)
    (br : (live.table π onto).Branch (RingHom.id (M.Cover A)) ((M.fromSpread A).comp ι) q β v)

include overlap br

set_option maxHeartbeats 400000 in
/-- No inverse chart at the endpoint is needed to identify the coordinates. -/
theorem branch_entry (j : Fin h) :
    Dd.1.eval v.y (c.entry (.inl j)) = β 1 ((M.values.reindex (finCongr dim)).coord j).val := by
  have coord : U.toField hh hinj ((U.atCentre a).y (finCongr dim j)).val =
      Dd.1.val (c.entry (.inl j)) := by
    subst h
    rw [U.atCentre_unit, U.toField_algebraMap, c.value] <;> rfl
  have read : (br.path 1).comp ((M.fromSpread A).comp ι) = Dd.1.eval v.y :=
    (br.readout ((M.fromSpread A).comp ι) (RingHom.id_comp _)).1
  rw [← read]
  change br.path 1 (M.fromSpread A (ι (c.entry (.inl j)))) = _
  rw [← overlap _ _ coord]
  refine (congrArg (br.path 1) (M.fromSpread_apply A ((U.atCentre a).y (finCongr dim j)).val)).trans ?_
  exact RingHom.congr_fun (br.above 1) _

set_option maxHeartbeats 400000 in
/-- Taking `x = g.q N` and `hx = TorusCharts.marked_unit hv g N` gives
the torus block of the ordinary tuple `TorusCharts.entries hv g N`. -/
theorem common_entry (x : O.R →ₐ[k] k) (hx : IsUnit (x M.d)) (ψ : k →+* ℂ)
    (finish : β 1 = ψ.comp (Fractions.lift M.d x hx).toRingHom) (j : Fin h) :
    Dd.1.eval v.y (c.entry (.inl j)) =
      ψ ((M.values.reindex (finCongr dim)).atPoint x hx j) := by
  rw [branch_entry a dim c M ι overlap live π onto v br, finish] <;> rfl

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
