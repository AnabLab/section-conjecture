import SectionConjecture.LogBound.LocalSplitting.CompactControl
import SectionConjecture.LogBound.SeedEstimates.HeldPolygon
import SectionConjecture.LogBound.TraceCharts.PolygonDeskTests

/-!
# A controlled arc through the physical and sampled points

Fix a slope bound for all the desk and torus tests together. The
terminal comparison uses the same Taylor lift and the same control
as the polygon. Every marked lift from the specified sheet then
records the held value and its short final displacement.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

open VolumeComparison Puiseux Arith HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates Specialize TraceCharts
open Real (exp)
open scoped Classical

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    (dim : h = n + (Vertical.model G).dim)
    {H : FlagData K h} {t : FrameData H d R} (c : JetChart t D₀)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : D₀.A →+* A)
    (entry_eq : ∀ j, ι (c.entry (.inl j)) =
      algebraMap (Localization.Away U.h) A ((U.atCentre a).y (finCongr dim j)).val)

include entry_eq

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable [Algebra.Etale (Localization.Away M.d) (M.Cover A)] {k₁ R₁ I Z X : Type}
    [Field k₁] [CommRing R₁] [Algebra (MvPolynomial I k₁) R₁]
    [Algebra.Etale (MvPolynomial I k₁) R₁] [Fintype I] [Fintype Z] [TopologicalSpace X]

set_option maxHeartbeats 400000 in
/-- The neighbourhood and family of centres are fixed before the lift,
the sample, or the choice of a target on the analytic graph. -/
theorem held_arc [iS : Algebra ℤ (Localization.Away M.d)]
    (incl : (M.Cover A) →+* R₁) (F : Finset (Localization.Away M.d))
    (family : X → R₁ →+* ℂ) {P : Set X} (compact : IsCompact P)
    (cont : ∀ a, ContinuousOn (fun p => family p a) P) (η : I → Option Z) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (q₀ : R₁ →+* qbar) (l : Receiver.Lift k₁ q₀ η) (τ : qbar →+* ℂ),
      (∃ p ∈ P, τ.comp q₀ = family p) →
    ∀ (ψ : k →+* ℂ) {b : (Localization.Away M.d) →+* ℂ} (o : Sol b (M.Cover A)), b = ψ.comp M.zeroPoint →
      (τ.comp q₀).comp incl = o.toRingHom →
    ∀ {W₀ : Set (Pt (Localization.Away M.d))} {tol : ℝ},
      (∀ z : Pt (Localization.Away M.d), (∀ a ∈ F, dist (z a) (ψ (M.zeroPoint a)) < tol) → z ∈ W₀) →
    ∀ {J : Type} [Fintype J] {axes : Axes J} {K₁ : IntermediateField ℚ qbar}
      (u : Axes.Inputs axes K₁ Z) {w : J → ℂ} {ε δ : ℝ},
      Within (Emb.ofCompleted none τ) w u (chartDepth Z B 1) →
      0 ≤ ε → ε ≤ δ → δ < exp (-chartDepth Z B 1) →
      (∀ j, ‖eval τ w (u.val j)‖ ≤ δ) →
    ∀ y : Z → ℂ, (∀ j, ‖eval τ w (u.val j) - y j‖ ≤ ε) →
    ∀ (V : Set D₀.Mark) {r x : ℝ}, 0 < r → inverseRate Z B * ε < r →
      inverseRate Z B * ε ≤ exp (-x) → 2 * inverseRate Z B * δ < tol →
    ∀ {rad : Fin h → ℝ}, (∀ i, 2 * inverseRate Z B * δ < rad i) →
    ∀ point : Fin h → ℂ,
      (∀ ctl : Receiver.Control l.map (polygonEntries incl F (fun i => ((M.values.reindex (finCongr dim)).coord i).val)),
        ctl.slope (Emb.ofCompleted none τ) ≤ B →
        ∀ β : (Localization.Away M.d) →+* ℂ,
          (∀ a, β a = eval τ y (l.series (incl (algebraMap (Localization.Away M.d) (M.Cover A) a)))) →
          ∀ i, β ((M.values.reindex (finCongr dim)).coord i).val = point i) →
    ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = ψ.comp M.zeroPoint ∧
      (∀ v, (fun i => (g v).val ((M.values.reindex (finCongr dim)).coord i).val -
        ψ ((M.values.reindex (finCongr dim)).atOrigin i)) ∈
        (World.inf (RingEquiv.refl ℂ)).disc rad) ∧
      (∀ i, (g 1).val ((M.values.reindex (finCongr dim)).coord i).val = point i) ∧
      ∀ (m : C(unitInterval, D₀.Mark)) (q : unitInterval → (M.Cover A) →+* ℂ),
        (∀ a, Continuous fun v => q v a) → q 0 = o.toRingHom →
        (∀ v, (q v).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = (g v).val.toRingHom) →
        (∀ v, D₀.eval (m v) = (q v).comp ((M.fromSpread A).comp ι)) →
        (∀ v, m v ∈ V) →
        c.Held V r x (fun a => eval τ w (l.read u (incl (M.fromSpread A (ι a))))) m := by
  obtain rfl : Ring.toIntAlgebra (Localization.Away M.d) = iS := Subsingleton.elim _ _
  letI : Algebra ℤ (Localization.Away M.d) := Ring.toIntAlgebra _
  let coord : Fin h → (Localization.Away M.d) := fun i => ((M.values.reindex (finCongr dim)).coord i).val
  obtain ⟨B, hB, control⟩ := Receiver.compact_control (k := k₁) family compact cont η
    (polygonEntries incl F coord)
  refine ⟨B, hB, ?_⟩
  intro q₀ l τ member ψ b o base origin W₀ tol near J _ axes K₁ u w ε δ hw he hed hd hx y hy
    V r x hr room paid inside rad small point terminal
  obtain ⟨ctl, slope⟩ := control q₀ l τ member
  obtain ⟨g, start, whole, last, held⟩ :=
    held_polygon a dim c M ι entry_eq l ctl τ u slope hw he hed hd hx y hy incl origin F
      (polygonEntries.hits incl F coord) (polygonEntries.slots incl F coord)
      (polygon_arc_near (x := ψ.comp M.zeroPoint) o near base inside) V hr room paid
  refine ⟨g, ?_, ?_, terminal ctl slope (g 1).val.toRingHom last, held⟩
  · have above : o.toRingHom.comp (algebraMap (Localization.Away M.d) (M.Cover A)) = b := RingHom.ext o.commutes
    exact start.trans (above.trans base)
  · exact polygon_arc_disc o base coord
      (centre := fun i => ψ ((M.values.reindex (finCongr dim)).atOrigin i))
      (fun _ => rfl) small (X := unitInterval) (V := W₀) g whole

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
