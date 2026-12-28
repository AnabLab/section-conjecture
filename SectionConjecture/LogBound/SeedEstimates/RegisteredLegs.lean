import SectionConjecture.LogBound.SeedEstimates.ColdLiftedLegs

/-!
# Put the actual paired lifts and their frame bounds on one compact set

Use the registered desk element for both tests of the lifting theorem.
The same compact set can now be used in the issuance statement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags
open SAV AV Vertical TorusCharts

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} (P : U.Pullback sec)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable {s : LivePlan (admissible D₀ B.selection) D}

/-- All lifted paths, including their starting and terminal equations. -/
def JetChart.LegsOn (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    (ι₀ : D.1.A →+* A) (a b : s.root.n.α → ℤ) (W : Set D.1.Mark) : Prop :=
    ∃ (J : Type) (_ : Finite J) (y : J → D.1.Mark),
    ∃ (F : Finset (Localization.Away P.d)) (ε C : ℝ)
      (M M' : EmbeddingReturn D.1 → BlockFrame s.root.n.α),
      0 < ε ∧ 1 ≤ C ∧
      (∀ u, (M u).degree = a ∧ (M' u).degree = b) ∧
      (∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (M u).tape = s.activeAtMark u ∧ (M' u).tape = quiescent (s.root.shot u).H) ∧
      (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (M u).Bounded K₀ ∧ (M' u).Bounded K₀) ∧
      ∀ ψ : k →+* ℂ,
      (∀ u : Sol U.centre.toRingHom A, JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) →
      ∃ V₀ : Set (Pt (Localization.Away P.d)), IsOpen V₀ ∧
      (∀ z : Pt (Localization.Away P.d), (∀ a ∈ F, dist (z a) (ψ (P.zeroPoint a)) < ε) → z ∈ V₀) ∧
      ∀ (L : LiftPairing (S := Localization.Away P.d) (P.Cover A) k) (i : ℕ) (x₀ : L.Γ i)
        (f g : Bool → C(unitInterval, V₀)),
        (∀ e, (f e 0).val.toRingHom = ψ.comp P.zeroPoint) →
        (∀ e, (f e 1).val.toRingHom = ψ.comp (if e then L.arc i else L.common i)) →
        (∀ e, (g e 0).val = (f e 1).val) →
        let φ := (P.fromSpread A).comp ι₀
        ∃ (ρ : Bool → EmbeddingReturn D.1) (m l : Bool → C(unitInterval, D.1.Mark))
          (q : Bool → unitInterval → P.Cover A →+* ℂ),
          (∀ e b, Continuous fun t => q e t b) ∧
          q false 0 = (L.commonAt i ψ x₀).toRingHom ∧
          q true 0 = (L.arcAt i ψ x₀).toRingHom ∧
          (∀ e, (∃ j, m e 0 = y j) ∧ l e 0 = m e 1 ∧ (ρ e).y = l e 1) ∧
          (∀ e t, D.1.eval (l e t) = (q e t).comp φ ∧
            (q e t).comp (algebraMap (Localization.Away P.d) (P.Cover A)) = (g e t).val.toRingHom ∧
            m e t ∈ W ∧ l e t ∈ W) ∧
          (∀ e, (ρ e).y ∈ W) ∧
          (∀ e, c.LegCost (D := D) M C (l e) (ρ e) ∧ c.LegCost (D := D) M' C (l e) (ρ e)) ∧
          Nonempty ((s.table π onto).Branch (RingHom.id _) φ (L.commonAt i ψ x₀).toRingHom
            (fun t => (g false t).val.toRingHom) (ρ false)) ∧
          Nonempty ((s.table π onto).Branch (RingHom.id _) φ (L.arcAt i ψ x₀).toRingHom
            (fun t => (g true t).val.toRingHom) (ρ true))

set_option maxHeartbeats 400000 in
/-- After applying `ColdCoordinates.lifted_legs`, the same unit from
the spread suffices for both nonvanishing tests. -/
theorem JetChart.compact_legs (c : JetChart t D.1)
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Function.Surjective π}
    {ι₀ : D.1.A →+* A} {a b : s.root.n.α → ℤ} {x : D.1.A}
    (raw : JetChart.LiftedFrameBound (P := P) c s π onto ι₀ x a b)
    (unit : IsUnit (ι₀ x)) (place : ∃ (u : Sol U.centre.toRingHom A) (ψ : k →+* ℂ),
      JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) :
    ∃ W : Set D.1.Mark, W.Nonempty ∧ IsCompact W ∧ (∀ y ∈ W, D.1.eval y x ≠ 0) ∧
      JetChart.LegsOn (P := P) c s π onto ι₀ a b W := by
  have reg (u : Sol U.centre.toRingHom A) : u (ι₀ x) ≠ 0 := (unit.map u.toRingHom).ne_zero
  obtain ⟨J, fin, y, W, F, ε, C, M, M', ne, comp, good, rest⟩ := raw x reg reg place
  exact ⟨W, ne, comp, good, J, fin, y, F, ε, C, M, M', rest⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
