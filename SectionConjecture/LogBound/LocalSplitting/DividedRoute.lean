import SectionConjecture.LogBound.LocalSplitting.CentreHeight
import SectionConjecture.LogBound.MovingGates.RouteBudget

/-!
# The route at a divided centre

Trchoice 34–60. Fix the vertex list and the regular functions before
the divided point. The last term includes both the frame and the root
order, even when other systems enlarge the root order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence Arith LocalSplitting.Receiver.Pullback

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

open OAI.NumberTheory.Transcendence.PeriodBounds MarkedCharts MovingGates

/-- One constant for the moving chart, independent of the label, level
and chosen sheet. -/
theorem route_height [Algebra.Etale (Localization.Away d) E] [Finite X]
    {S : Bottom} {Y : Type} (π : S.A →+* ringC) (r : Route S Y) (F : Finset S.A) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (χ : k →+* qbar) (v : T.R →ₐ[k] k) (q : ringC →+* qbar),
        q.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom →
        q.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom →
        ∀ M : MarkedChart S, M.q = q.comp π → Nat.card M.G ∣ M.e.val →
          routeCost r F M ≤ C * (1 + affineHeight (v ∘ s)) + 2 * Real.log (M.e : ℕ) := by
  classical
  let w : (↥F ⊕ (Fin (r.n + 1) × ↥S.C.holes)) → ringC :=
    Sum.elim (fun y => π y.val) (fun t => π (r.centre t.1 - t.2.val))
  obtain ⟨K, hK, cost⟩ := B.centre_height E w
  let overhead := 2 + HodgeBounds.CompositeHeights.arcCost r.arc
  let base := ∑ _y ∈ F, K
  let chords := ∑ _i : Fin (r.n + 1), ∑ _a ∈ S.C.holes, K
  have hf : 1 ≤ overhead := by
    unfold overhead
    linarith only [HodgeBounds.CompositeHeights.arcCost_nonneg r.arc]
  have hb : 0 ≤ base := Finset.sum_nonneg fun _ _ => zero_le_one.trans hK
  have hc : 0 ≤ chords := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => zero_le_one.trans hK
  refine ⟨overhead + base + chords, (hf.trans (le_add_of_nonneg_right hb)).trans
    (le_add_of_nonneg_right hc), ?_⟩
  intro χ v q left right M hm dvd
  have charge (j) : height (q (w j)) ≤ K * (1 + affineHeight (v ∘ s)) :=
    (height_le_affineHeight (Set.finite_range (q ∘ w)) j).trans
      ((le_add_of_nonneg_left zero_le_one).trans (cost χ v q left right))
  have values : ∑ y ∈ F, height (M.q y) ≤ base * (1 + affineHeight (v ∘ s)) := by
    unfold base
    rw [Finset.sum_mul, hm]
    exact Finset.sum_le_sum fun y hy => charge (.inl ⟨y, hy⟩)
  have holes : ∑ i, ∑ a ∈ S.C.holes, height (M.q (r.centre i - a)) ≤
      chords * (1 + affineHeight (v ∘ s)) := by
    unfold chords
    rw [Finset.sum_mul, hm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha => charge (.inr (i, ⟨a, ha⟩))
  have order : Real.log (Nat.card M.G) ≤ Real.log (M.e : ℕ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Nat.card M.G from Nat.card_pos))
      (by exact_mod_cast Nat.le_of_dvd M.e.pos dvd)
  have large : 1 ≤ 1 + affineHeight (v ∘ s) :=
    le_add_of_nonneg_right (affineHeight_nonneg _)
  have constant := le_mul_of_one_le_right (zero_le_one.trans hf) large
  rw [add_mul (overhead + base), add_mul overhead]
  unfold overhead at constant ⊢
  unfold routeCost
  linarith only [constant, values, holes, order]

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
