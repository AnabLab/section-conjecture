import SectionConjecture.LogBound.SeedEstimates.PairedLegControl
import SectionConjecture.LogBound.SeedEstimates.FiniteDeskMarks
import SectionConjecture.LogBound.TorusCharts.PairedShortLegs

/-!
# Uniform marked frame bounds on the geometric cover

First choose an open on the desk. Given the finite family of origin marks,
choose the compact window and tests on the base chart before specifying
either path. Both sets of moving frames use the same lifted paths.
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

/-- The two lifts and their uniform bounds on the given principal open. -/
abbrev JetChart.LiftedFrameBound (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    (ι₀ : D.1.A →+* A)
    (x : D.1.A) (a b : s.root.n.α → ℤ) : Prop :=
    ∀ r : D.1.A,
      (∀ u : Sol U.centre.toRingHom A, u (ι₀ x) ≠ 0) →
      (∀ u : Sol U.centre.toRingHom A, u (ι₀ r) ≠ 0) →
      (∃ (u : Sol U.centre.toRingHom A) (ψ : k →+* ℂ),
        JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) →
    ∃ (J : Type) (_ : Finite J) (y : J → D.1.Mark),
    ∃ (W : Set D.1.Mark) (F : Finset (Localization.Away P.d)) (ε C : ℝ)
      (M M' : EmbeddingReturn D.1 → BlockFrame s.root.n.α),
      W.Nonempty ∧ IsCompact W ∧ (∀ z ∈ W, D.1.eval z r ≠ 0) ∧ 0 < ε ∧ 1 ≤ C ∧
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
/-- The frame denominator and degree functions precede the torsion point,
the spread and its translated cover. -/
theorem JetChart.lifted_frame_open (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt] :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
    ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
      {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
      {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
      {sec : V.Normalized O} (P : U.Pullback sec)
      {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
      [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
      [Module.Free (Localization.Away P.d) (P.Cover A)]
      [Module.Finite (Localization.Away P.d) (P.Cover A)]
      [Algebra.Etale (Localization.Away P.d) (P.Cover A)]
      [Finite (Sol U.centre.toRingHom A)] (ι₀ : D.1.A →+* A),
      JetChart.LiftedFrameBound (P := P) c s π onto ι₀ x a b := by
  obtain ⟨x, hx, a, b, control⟩ := c.paired_leg_open s π onto
  refine ⟨x, hx, a, b, ?_⟩
  intro k _ _ _ _ G n V O T τ U sec P A _ _ _ _ _ _ _ _ ι₀
  intro r good openAt existsPlace
  obtain ⟨J, fj, nj, y, hx', hr, covers⟩ :=
    JetChart.finite_desk_marks (D := D.1) (fun u : Sol U.centre.toRingHom A =>
      u.toRingHom.comp ι₀) x r good openAt existsPlace
  letI : Finite J := fj
  letI : Nonempty J := nj
  obtain ⟨W, T₀, δ, C, M, M', hw, comp, reg, pos, hC, deg, tapes, bounded, lift⟩ :=
    control (S := Localization.Away P.d) (E := P.Cover A) (U := P.Cover A) (k := k) y r hx' hr
  obtain ⟨F, ε, hε, tests⟩ := P.paired_short_legs ι₀ T₀ pos
  refine ⟨J, fj, y, W, F, ε, C, M, M', hw, comp, reg, hε, hC, deg, tapes, bounded, fun ψ ground => ?_⟩
  obtain ⟨V₀, op, near, paths⟩ := tests ψ
  refine ⟨V₀, op, near, ?_⟩
  intro L i x₀ f g hf hj hg φ
  obtain ⟨u, p, q, cp, cq, start, mid, left, right, above, hp, hq⟩ :=
    paths L i x₀ f g hf hj hg
  choose idx read using fun e => covers ψ (u e) (ground (u e))
  obtain ⟨ρ, m, l, ends, inside, final, bound, first, second⟩ :=
    lift L i ψ x₀ (RingHom.id _) φ idx (fun e t => (g e t).val.toRingHom) p q cp cq
      (fun e => (start e).trans (read e).symm) mid
      ((RingHom.comp_id _).trans left) ((RingHom.comp_id _).trans right)
      (fun e t => by rw [RingHom.comp_id]; exact above e t)
      (fun e t v hv => by rw [read]; exact hp e t v hv)
      (fun e t v hv => by rw [read]; exact hq e t v hv)
  exact ⟨ρ, m, l, q, cq, left, right, fun e => ⟨⟨idx e, (ends e).1⟩, (ends e).2⟩,
    fun e t => ⟨(inside e t).2.1, above e t, (inside e t).2.2⟩, final, bound, first, second⟩

set_option maxHeartbeats 400000 in
theorem JetChart.lifted_frame_legs_bounded (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt]
    [Finite (Sol U.centre.toRingHom A)] (ι₀ : D.1.A →+* A) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
      JetChart.LiftedFrameBound (P := P) c s π onto ι₀ x a b := by
  obtain ⟨x, hx, a, b, work⟩ := c.lifted_frame_open s π onto
  exact ⟨x, hx, a, b, work P ι₀⟩

set_option maxHeartbeats 400000 in
theorem JetChart.lifted_frame_legs (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt]
    [Finite (Sol U.centre.toRingHom A)] (ι₀ : D.1.A →+* A) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
    ∀ r : D.1.A,
      (∀ u : Sol U.centre.toRingHom A, u (ι₀ x) ≠ 0) →
      (∀ u : Sol U.centre.toRingHom A, u (ι₀ r) ≠ 0) →
      (∃ (u : Sol U.centre.toRingHom A) (ψ : k →+* ℂ),
        JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) →
    ∃ (J : Type) (_ : Finite J) (y : J → D.1.Mark),
    ∃ (W : Set D.1.Mark) (F : Finset (Localization.Away P.d)) (ε C : ℝ)
      (M M' : EmbeddingReturn D.1 → BlockFrame s.root.n.α),
      W.Nonempty ∧ IsCompact W ∧ (∀ z ∈ W, D.1.eval z r ≠ 0) ∧ 0 < ε ∧ 1 ≤ C ∧
      (∀ u, (M u).degree = a ∧ (M' u).degree = b) ∧
      (∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (M u).tape = s.activeAtMark u ∧ (M' u).tape = quiescent (s.root.shot u).H) ∧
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
            (fun t => (g true t).val.toRingHom) (ρ true)) := by
  obtain ⟨x, hx, a, b, work⟩ := JetChart.lifted_frame_legs_bounded (P := P) c s π onto ι₀
  refine ⟨x, hx, a, b, ?_⟩
  intro r good openAt existsPlace
  obtain ⟨J, fj, y, W, F, ε, C, M, M', hw, comp, reg, pos, hC, deg, tapes, _, legs⟩ :=
    work r good openAt existsPlace
  exact ⟨J, fj, y, W, F, ε, C, M, M', hw, comp, reg, pos, hC, deg, tapes, legs⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
