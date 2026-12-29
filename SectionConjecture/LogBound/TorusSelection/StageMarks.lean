import SectionConjecture.LogBound.TorusSelection.CalibratedFibre
import SectionConjecture.LogBound.TorusSelection.OrderGate
import SectionConjecture.LogBound.SeedBridge.RefinedPoint
import SectionConjecture.LogBound.SeedEstimates.FibreOrigins

/-!
# Select the rebased marks on the joint centre

The starting evaluation follows the very same chain of passes as
the registered equations. Fix the lift before the finite choice.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K]

  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ}
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedBridge AbelianPanel Filter

attribute [local instance] Clarity.holds
variable [Tangent.Current] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra K ℂ]
variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

    {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)

section

variable (D : Desk O.M) (iD : O.D ≤ D)
    {K' : IntermediateField K ℂ} (B : Centre U (2 * p) K K')
    (δ : D.A →+* B.ring) (marks₀ : B.Fibre → D.Mark) (x : D.A)
    (P : B.chart.Pullback l.sectionAtZero)
    [Module.Free (Localization.Away P.d) (P.Cover B.ring)]
    [Module.Finite (Localization.Away P.d) (P.Cover B.ring)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover B.ring)]
    (u₀ : Sol P.zeroPoint (P.Cover B.ring))
set_option quotPrecheck false in
local notation "pass₀" =>
  A.p.comp (A.f.comp (O.g.comp (Desk.arrow (show O.D ≤ D from iD))))

/-- A finite family indexed before the embedding, retaining the
specified lift and the actual mark at the original desk. -/
def MarkingAt : Prop :=
    ∃ (g : D.E →+* k), (∀ z, algebraMap k ℂ (g z) = z.val) ∧
    ∃ (J : Type) (_ : Finite J) (marks : Option J → D.Mark),
      marks none = marks₀ (P.fibreEquiv B.ring u₀) ∧
      (∀ j, D.eval (marks j) x ≠ 0) ∧
      (∀ j, B.multiple • A.E.total.exp (AbelianPanel.base A.H)
        (A.L ((pass₀).lift (marks (some j)))) = 0) ∧
      ∀ ψ : k →+* ℂ, ψ.comp g = algebraMap D.E ℂ → ∃ j,
        FibreAgreement D (fun v : B.Fibre => v.toRingHom.comp δ)
          (fun z => A.E.total.exp (AbelianPanel.base A.H) (A.L ((pass₀).lift z)))
          (fun y => atMark A.E.total A.Z ((pass₀).lift y))
          (P.fibreEquiv B.ring u₀) ψ (marks (some j))

set_option maxHeartbeats 400000 in
include overK constK chartK chartL in
omit [IsAlgClosed k] [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Module.Free (Localization.Away P.d) (P.Cover B.ring)]
  [Module.Finite (Localization.Away P.d) (P.Cover B.ring)]
  [Algebra.Etale (Localization.Away P.d) (P.Cover B.ring)] in
/-- Use the same morphism for the evaluation and every sheet of the cover. -/
theorem marking_at (facts : DeskFacts (B := B) D (algebraMap k ℂ) x δ marks₀) :
    MarkingAt O D iD B δ marks₀ x P u₀ := by
  let i₀ := P.fibreEquiv B.ring u₀
  have eq : B.M.genericPoint.comp (δ.comp (pass₀).ψ) =
      A.H.eval (A.p₀.lift A.D₀.zero) := by
    rw [← RingHom.comp_assoc, facts.2.1]
    exact O.refined_point (show O.D ≤ D from iD)
  obtain ⟨g, hg, J, fin, _, o, good, cover⟩ := JetChart.origins_on_centre
    U B P A.cart A.e A.Z (A.p₀.lift A.D₀.zero) A.hgen hinj A.L A.hL (pass₀)
    δ eq x facts.1 i₀ facts.2.2.2
  refine ⟨g, hg, J, fin, fun i => i.elim (marks₀ i₀) o, rfl, ?_,
    fun j => (good j).2, cover⟩
  rintro (_ | j)
  · change D.eval (marks₀ i₀) x ≠ 0
    rw [facts.2.2.1 i₀]
    exact (facts.1.map ((algebraMap k ℂ).comp i₀.toRingHom)).ne_zero
  · exact (good j).1

end

end
end SectionConjecture.LogBound.TorusSelection.Coverage
