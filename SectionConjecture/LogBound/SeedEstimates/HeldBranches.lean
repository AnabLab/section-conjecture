import SectionConjecture.LogBound.SeedEstimates.HeldPolygon
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import SectionConjecture.LogBound.TorusExpansion.BranchSamples

/-!
# Both held branches at one paired lift

Use the same open set for the common loop and the arc. The initial
sheet of each branch is fixed by the pairing. The choice of marked
lifts can still be made afterwards by the tape construction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC
open JointPlan.Centres TorusSamples TorusExpansion.ComplexGraph

local notation "Pt" => Sol (algebraMap ℤ ℂ)

/-- Every marked lift from this particular sheet keeps the physical
reading and the bound on the final leg. -/
abbrev HeldOver {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    {H : FlagData K h} {t : FrameData H d R} (c : JetChart t D₀)
    {S E : Type} [CommRing S] [CommRing E] [Algebra S E] [Algebra ℤ S]
    (read : D₀.A →+* E) (V : Set D₀.Mark) (radius depth : ℝ)
    (ρ : D₀.A → ℂ) (start : E →+* ℂ) {W₀ : Set (Pt S)} (g : C(unitInterval, W₀)) : Prop :=
  ∀ (m : C(unitInterval, D₀.Mark)) (q : unitInterval → E →+* ℂ),
    (∀ y, Continuous fun v => q v y) → q 0 = start →
    (∀ v, (q v).comp (algebraMap S E) = (g v).val.toRingHom) →
    (∀ v, D₀.eval (m v) = (q v).comp read) → (∀ v, m v ∈ V) →
    c.Held V radius depth ρ m

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    (dim : h = n + (Vertical.model G).dim)
    {H : FlagData K h} {t : FrameData H d R} (c : JetChart t D₀)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : D₀.A →+* A)

variable [Module.Free (Localization.Away M.d) (M.Cover A)]
    [Module.Finite (Localization.Away M.d) (M.Cover A)]
    [Algebra.Etale (Localization.Away M.d) (M.Cover A)]

set_option maxHeartbeats 400000 in
/-- The pointwise polygon input to the held tape test. Supply the two
branches with their actual initial lifts. Only the common branch needs
the offset estimate obtained from the connector. -/
theorem held_branches (Q : LiftPairing (S := (Localization.Away M.d)) (M.Cover A) k)
    (i : ℕ) (ψ : k →+* ℂ) (x : Q.Γ i)
    (V : Set D₀.Mark) (radius depth : ℝ) (ρ : Bool → D₀.A → ℂ)
    (F : Finset (Localization.Away M.d)) (tol : ℝ) (rad : Fin h → ℝ)
    {J : Type} {slots : (Fin h ⊕ Fin h) ↪ J} (b : Reserved.Sample slots)
    (log : Fin h → MvPowerSeries (Fin h) ℂ) (δ : J → PowerSeries ℂ) (t₀ : Unit → ℂ)
    (logs : b.log = shiftedLog δ slots log t₀)
    (lie : ∀ j, b.point (slots (.inr j)) - 1 =
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inr j)))
    (displaced : ∀ j, b.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j)))
    (common : (∀ y ∈ F, dist (ψ (Q.common i y)) (ψ (M.zeroPoint y)) < tol / 2) →
      ∀ W₀ : Set (Pt (Localization.Away M.d)),
        (∀ z : Pt (Localization.Away M.d), (∀ y ∈ F, dist (z y) (ψ (M.zeroPoint y)) < tol) → z ∈ W₀) →
      ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = ψ.comp (Q.common i) ∧
        (g 1).val.toRingHom = ψ.comp (Q.common i) ∧
        c.HeldOver (S := (Localization.Away M.d)) ((M.fromSpread A).comp ι) V radius depth (ρ false)
          (Q.commonAt i ψ x).toRingHom g)
    (arc : ∀ {W₀ : Set (Pt (Localization.Away M.d))},
        (∀ z : Pt (Localization.Away M.d), (∀ y ∈ F, dist (z y) (ψ (M.zeroPoint y)) < tol) → z ∈ W₀) →
      ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = ψ.comp M.zeroPoint ∧
        (∀ v, (fun j => (g v).val ((M.values.reindex (finCongr dim)).coord j).val - ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
          (World.inf (RingEquiv.refl ℂ)).disc rad) ∧
        (∀ j, (g 1).val ((M.values.reindex (finCongr dim)).coord j).val = b.point (slots (.inl j))) ∧
        c.HeldOver (S := (Localization.Away M.d)) ((M.fromSpread A).comp ι) V radius depth (ρ true)
          (Q.arcAt i ψ x).toRingHom g) :
    ∃ (δ : J → PowerSeries ℂ) (t₀ : Unit → ℂ),
      b.log = shiftedLog δ slots log t₀ ∧
      (∀ j, b.point (slots (.inr j)) - 1 =
        TorusExpansion.ComplexGraph.value δ t₀ (slots (.inr j))) ∧
      ((∀ y ∈ F, dist (ψ (Q.common i y)) (ψ (M.zeroPoint y)) < tol / 2) →
      ∀ W₀ : Set (Pt (Localization.Away M.d)),
        (∀ z : Pt (Localization.Away M.d), (∀ y ∈ F, dist (z y) (ψ (M.zeroPoint y)) < tol) → z ∈ W₀) →
      ∃ g : Bool → C(unitInterval, W₀),
        (g false 0).val.toRingHom = ψ.comp (Q.common i) ∧
        (g false 1).val.toRingHom = ψ.comp (Q.common i) ∧
        (g true 0).val.toRingHom = ψ.comp M.zeroPoint ∧
        (∀ v, (fun j => (g true v).val ((M.values.reindex (finCongr dim)).coord j).val - ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
          (World.inf (RingEquiv.refl ℂ)).disc rad) ∧
        (∀ j, (g true 1).val ((M.values.reindex (finCongr dim)).coord j).val = b.point (slots (.inl j))) ∧
        (∀ j, b.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
          TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) ∧
        ∀ e : Bool, c.HeldOver (S := (Localization.Away M.d)) ((M.fromSpread A).comp ι) V radius depth (ρ e)
          (if e then (Q.arcAt i ψ x).toRingHom else (Q.commonAt i ψ x).toRingHom) (g e)) := by
  refine ⟨δ, t₀, logs, lie, ?_⟩
  intro offset W₀ near
  obtain ⟨gb, start, finish, heldb⟩ := common offset W₀ near
  obtain ⟨ga, origin, small, last, helda⟩ := arc near
  let g : Bool → C(unitInterval, W₀) := fun e => if e then ga else gb
  refine ⟨g, start, finish, origin, small, last, displaced, ?_⟩
  intro e
  cases e
  · exact heldb
  · exact helda

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
