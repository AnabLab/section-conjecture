import SectionConjecture.LogBound.SeedEstimates.PairedLegs
import SectionConjecture.LogBound.SeedEstimates.MarkedDisplacement

/-!
# One set of tests for the two marked paths and both frame estimates

Fix the compact window first. The radius for analytic continuation on
this window can now be used to shrink the tests and include the finitely
many ordinary coordinates. The resulting estimates charge only the
difference between the endpoints of the second leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags
open FlagInterpolation (Tape)
open scoped Classical

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {D : Subtype P}
    {n d R : ℕ} {H : FlagData K n} {t : FrameData H d R}

def JetChart.LegCost {I : Type} [Fintype I] [DecidableEq I] (c : JetChart t D.1)
    (M : EmbeddingReturn D.1 → BlockFrame I) (C : ℝ)
    (h : C(unitInterval, D.1.Mark)) (v : EmbeddingReturn D.1) : Prop :=
  ∀ u : EmbeddingReturn D.1, u.y = h 0 → ∀ i j,
    ‖(M v).mat i j - (M u).mat i j‖ ≤
      C * ‖c.ordinarySlots (h 1) - c.ordinarySlots (h 0)‖

variable [Tangent.Current] {D₀ : Subtype P} {N : Generators D₀} {B : Tests N}
    {ι : Type} [Finite ι] {S E U k : Type} [CommRing S] [CommRing E] [CommRing U]
    [Algebra S E] [Field k] [IsAlgClosed k] [Module.Free S E] [Module.Finite S E]
    [Algebra.Etale S E]

/-- The conclusion on the fixed principal open, specialized to a choice of cover. -/
abbrev JetChart.PairedLegBound (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π)
    (x : D.1.A) (a b : s.root.n.α → ℤ) : Prop :=
    ∀ {J : Type} [Finite J] [Nonempty J] (y : J → D.1.Mark) (r : D.1.A),
      (∀ j, D.1.eval (y j) x ≠ 0) → (∀ j, D.1.eval (y j) r ≠ 0) →
    ∃ (W : Set D.1.Mark) (F : Finset D.1.A) (δ C : ℝ)
      (A M : EmbeddingReturn D.1 → BlockFrame s.root.n.α),
      W.Nonempty ∧ IsCompact W ∧ (∀ z ∈ W, D.1.eval z r ≠ 0) ∧ 0 < δ ∧ 1 ≤ C ∧
      (∀ u, (A u).degree = a ∧ (M u).degree = b) ∧
      (∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (A u).tape = s.activeAtMark u ∧ (M u).tape = quiescent (s.root.shot u).H) ∧
      (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (A u).Bounded K₀ ∧ (M u).Bounded K₀) ∧
      ∀ (L : LiftPairing (S := S) E k) (i : ℕ) (v : k →+* ℂ) (x : L.Γ i)
        (fromE : E →+* U) (fromD : D.1.A →+* U)
        (idx : Bool → J) (base : Bool → unitInterval → S →+* ℂ)
        (p : Bool → unitInterval → D.1.A →+* ℂ) (q : Bool → unitInterval → U →+* ℂ),
        (∀ e b, Continuous fun t => p e t b) →
        (∀ e b, Continuous fun t => q e t b) →
        (∀ e, p e 0 = D.1.eval (y (idx e))) →
        (∀ e, p e 1 = (q e 0).comp fromD) →
        (q false 0).comp fromE = (L.commonAt i v x).toRingHom →
        (q true 0).comp fromE = (L.arcAt i v x).toRingHom →
        (∀ e t, ((q e t).comp fromE).comp (algebraMap S E) = base e t) →
        (∀ e t, ∀ b ∈ F, dist (p e t b) (D.1.eval (y (idx e)) b) < δ) →
        (∀ e t, ∀ b ∈ F, dist (q e t (fromD b)) (D.1.eval (y (idx e)) b) < δ) →
        ∃ (ρ : Bool → EmbeddingReturn D.1) (g h : Bool → C(unitInterval, D.1.Mark)),
          (∀ e, g e 0 = y (idx e) ∧ h e 0 = g e 1 ∧ (ρ e).y = h e 1) ∧
          (∀ e t, D.1.eval (g e t) = p e t ∧ D.1.eval (h e t) = (q e t).comp fromD ∧
            g e t ∈ W ∧ h e t ∈ W) ∧
          (∀ e, (ρ e).y ∈ W) ∧
          (∀ e, c.LegCost (D := D) A C (h e) (ρ e) ∧ c.LegCost (D := D) M C (h e) (ρ e)) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.commonAt i v x).toRingHom
            (base false) (ρ false)) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.arcAt i v x).toRingHom
            (base true) (ρ true))

set_option maxHeartbeats 400000 in
/-- Choose the frame test and the two degree functions before selecting a cover. -/
theorem JetChart.paired_leg_open (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
    ∀ {S E U k : Type} [CommRing S] [CommRing E] [CommRing U] [Algebra S E]
      [Field k] [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E],
      JetChart.PairedLegBound (S := S) (E := E) (U := U) (k := k) c s π onto x a b := by
  obtain ⟨x, hx, a, b, read⟩ := c.moving_on_paths_bounded (E := D) s
  refine ⟨x, hx, a, b, ?_⟩
  intro S E U k _ _ _ _ _ _ _ _ _
  intro J _ _ y r hg hr
  obtain ⟨W, F, δ, ne, hc, reg, pos, legs⟩ :=
    s.paired_legs (S := S) (E := E) (U := U) (k := k) π onto y (x * r)
      (fun j => by rw [map_mul]; exact mul_ne_zero (hg j) (hr j))
  have good (z) (hz : z ∈ W) : D.1.eval z x ≠ 0 ∧ D.1.eval z r ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using reg z hz
  obtain ⟨A, M, ε, C, he, hC, ha, hm, bounded⟩ := read W ne hc (fun z hz => (good z hz).1)
  let G := Finset.univ.image (fun j : Fin n => c.entry (.inl j))
  refine ⟨W, F ∪ G, min δ (ε / 2), C, A, M, ne, hc, fun z hz => (good z hz).2,
    lt_min pos (half_pos he), hC, fun u => ⟨ha.1 u, hm.1 u⟩,
    fun u hu => ⟨ha.2.1 u hu, hm.2.1 u hu⟩, bounded, ?_⟩
  intro L i v l fromE fromD idx base p q cp cq start mid first second above hp hq
  obtain ⟨ρ, g, h, join, ev, land, left, right⟩ := legs L i v l fromE fromD idx base p q
    cp cq start mid first second above
    (fun e t b hb => (hp e t b (Finset.mem_union_left _ hb)).trans_le (min_le_left ..))
    (fun e t b hb => (hq e t b (Finset.mem_union_left _ hb)).trans_le (min_le_left ..))
  refine ⟨ρ, g, h, join, ev, land, ?_, left, right⟩
  intro e
  have near (t) (j : Fin n) : dist (c.ordinarySlots (h e t) j)
      (D.1.eval (y (idx e)) (c.entry (.inl j))) < ε / 2 := by
    change dist (D.1.eval (h e t) (c.entry (.inl j))) _ < _
    rw [(ev e t).2.1, RingHom.comp_apply]
    exact (hq e t _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).trans_le
      (min_le_right ..)
  have small (t) : ‖c.ordinarySlots (h e t) - c.ordinarySlots (h e 0)‖ < ε := by
    refine (pi_norm_lt_iff he).mpr fun j => ?_
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (near t j) (near 0 j)).trans_eq (add_halves ε))
  have stay (t) := (ev e t).2.2.2
  exact ⟨fun u hu => ha.2.2 (h e) (h e).continuous 0 1 stay small u (ρ e) hu (join e).2.2,
    fun u hu => hm.2.2 (h e) (h e).continuous 0 1 stay small u (ρ e) hu (join e).2.2⟩

set_option maxHeartbeats 400000 in
theorem JetChart.paired_leg_control_bounded (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
      JetChart.PairedLegBound (S := S) (E := E) (U := U) (k := k) c s π onto x a b := by
  obtain ⟨x, hx, a, b, work⟩ := c.paired_leg_open s π onto
  exact ⟨x, hx, a, b, @work S E U k _ _ _ _ _ _ _ _ _⟩

set_option maxHeartbeats 400000 in
theorem JetChart.paired_leg_control (c : JetChart t D.1)
    (s : LivePlan (admissible D₀ B.selection) D)
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ,
    ∀ {J : Type} [Finite J] [Nonempty J] (y : J → D.1.Mark) (r : D.1.A),
      (∀ j, D.1.eval (y j) x ≠ 0) → (∀ j, D.1.eval (y j) r ≠ 0) →
    ∃ (W : Set D.1.Mark) (F : Finset D.1.A) (δ C : ℝ)
      (A M : EmbeddingReturn D.1 → BlockFrame s.root.n.α),
      W.Nonempty ∧ IsCompact W ∧ (∀ z ∈ W, D.1.eval z r ≠ 0) ∧ 0 < δ ∧ 1 ≤ C ∧
      (∀ u, (A u).degree = a ∧ (M u).degree = b) ∧
      (∀ u : EmbeddingReturn D.1, u.y ∈ W →
        (A u).tape = s.activeAtMark u ∧ (M u).tape = quiescent (s.root.shot u).H) ∧
      ∀ (L : LiftPairing (S := S) E k) (i : ℕ) (v : k →+* ℂ) (x : L.Γ i)
        (fromE : E →+* U) (fromD : D.1.A →+* U)
        (idx : Bool → J) (base : Bool → unitInterval → S →+* ℂ)
        (p : Bool → unitInterval → D.1.A →+* ℂ) (q : Bool → unitInterval → U →+* ℂ),
        (∀ e b, Continuous fun t => p e t b) →
        (∀ e b, Continuous fun t => q e t b) →
        (∀ e, p e 0 = D.1.eval (y (idx e))) →
        (∀ e, p e 1 = (q e 0).comp fromD) →
        (q false 0).comp fromE = (L.commonAt i v x).toRingHom →
        (q true 0).comp fromE = (L.arcAt i v x).toRingHom →
        (∀ e t, ((q e t).comp fromE).comp (algebraMap S E) = base e t) →
        (∀ e t, ∀ b ∈ F, dist (p e t b) (D.1.eval (y (idx e)) b) < δ) →
        (∀ e t, ∀ b ∈ F, dist (q e t (fromD b)) (D.1.eval (y (idx e)) b) < δ) →
        ∃ (ρ : Bool → EmbeddingReturn D.1) (g h : Bool → C(unitInterval, D.1.Mark)),
          (∀ e, g e 0 = y (idx e) ∧ h e 0 = g e 1 ∧ (ρ e).y = h e 1) ∧
          (∀ e t, D.1.eval (g e t) = p e t ∧ D.1.eval (h e t) = (q e t).comp fromD ∧
            g e t ∈ W ∧ h e t ∈ W) ∧
          (∀ e, (ρ e).y ∈ W) ∧
          (∀ e, c.LegCost (D := D) A C (h e) (ρ e) ∧ c.LegCost (D := D) M C (h e) (ρ e)) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.commonAt i v x).toRingHom
            (base false) (ρ false)) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.arcAt i v x).toRingHom
            (base true) (ρ true)) := by
  obtain ⟨x, hx, a, b, work⟩ :=
    c.paired_leg_control_bounded (S := S) (E := E) (U := U) (k := k) s π onto
  refine ⟨x, hx, a, b, ?_⟩
  intro J _ _ y r hg hr
  obtain ⟨W, F, δ, C, A, M, ne, hc, reg, pos, hC, deg, tapes, _, legs⟩ := work y r hg hr
  exact ⟨W, F, δ, C, A, M, ne, hc, reg, pos, hC, deg, tapes, legs⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
