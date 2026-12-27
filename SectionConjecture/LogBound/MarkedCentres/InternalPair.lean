import SectionConjecture.LogBound.MarkedCentres.LeftReading
import SectionConjecture.LogBound.PeriodBoxes.TraceBasis

/-!
# The common starting point on the chosen period sheet

Trmean 190–268, 316–323. Identify the fixed complex argument of
all lifts on a common tape at the representative used for the
observation. The coefficient change acts on the tape before
reading it at the chosen complex embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Projection Projection.Geometry

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open AGp.Mark

open AffinePackets.Graph.Extensions CategoryTheory AlgebraicGeometry Limits

namespace MarkedCentres

open TraceCharts Trace

open PeriodBoxes TraceRows

private theorem exp_of_project {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F}
    {n : ℕ} {ι : Type} [Fintype ι] (d : Divisors A n ι)
    (c : PeriodBoxes.Coordinates A (2 * n)) (v : Space n) (y : A.Point ℂ)
    (hp : TraceRows.project (d.sections c).region.B v = c.loc y) :
    (model A).exp (Vertical.base F ℂ) (d.u v) = points A ℂ y := by
  change TraceRows.project (c.periods d.u).choose v = c.loc y at hp
  rw [← (c.periods d.u).choose_spec, hp]
  simp [PeriodBoxes.Coordinates.point]

variable {k A N : Type} [Field k] [CommRing A] [Algebra k A] [CommRing N]
  {G : AbVar k} (T : OriginChart G) [Algebra k ℂ]

/-- At any representative of the observed period reading, the entire
ordered fibre has the same complex point of the pair chart. The
projected-point implication is `Centre.left_period hi τ φ he Q v`
at the label, and `PairPatch.common_pair_restriction` gives the pair
equality. -/
theorem internal_pair (τ : qbar →+* ℂ) (ι : k →+* qbar)
    (hι : algebraMap k ℂ = τ.comp ι)
    (g : qbar ≃ₐ[ℚ] qbar) (left right : T.R →ₐ[k] A) (inc : A →+* N)
    {Γ : Type} [Nonempty Γ] (b : Γ → N →+* qbar) (v : T.R →ₐ[k] k)
    (hl : ∀ j, (b j).comp (inc.comp left.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp ι).comp v.toRingHom)
    (hr : ∀ j, (b j).comp (inc.comp right.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp ι).comp T.origin.toRingHom)
    (hpair : ∀ i j, (b i).comp inc = (b j).comp inc)
    {F : Type} [Field F] [Algebra F ℂ] {B : AbVar F} {n : ℕ} {I : Type} [Fintype I]
    (d : Divisors B n I) (c : PeriodBoxes.Coordinates B (2 * n))
    (z : Space n) (y : B.Point ℂ)
    (hp : TraceRows.project (d.sections c).region.B z = c.loc y)
    (x₀ : G.Point ℂ)
    (hleft : (model B).exp (Vertical.base F ℂ) (d.u z) = points B ℂ y →
      ∀ L : T.R →ₐ[k] ℂ, L.toRingHom = (τ.comp ι).comp v.toRingHom → T.point L = x₀) :
    ∃ x : A →ₐ[k] ℂ,
      (∀ j, (τ.comp (g.toRingEquiv.toRingHom.comp (b j))).comp inc = x.toRingHom) ∧
      x.comp right = T.atZero ℂ ∧ T.point (x.comp left) = x₀ := by
  let i := Classical.arbitrary Γ
  obtain ⟨x, hx, hxR, hxL⟩ :=
    exists_pair_reading T τ ι hι g left right inc (b i) v (hl i) (hr i)
  refine ⟨x, fun j => ?_, hxR, hleft (exp_of_project d c z y hp) _ hxL⟩
  exact (congrArg (τ.comp g.toRingEquiv.toRingHom).comp (hpair j i)).trans hx

end MarkedCentres
end
end SectionConjecture.LogBound
