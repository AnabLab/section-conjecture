import SectionConjecture.LogBound.SeedEstimates.BeforeColdWindow

/-!
# A last constant isomorphism needs no more exclusions

Carry the root frame through the isomorphism. In these two frames the
selected minor is the identity, of order zero. The same minor works for
both realizations by the comparison square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push std push_mul)
open Transport Function NodeFrame
open scoped Matrix.Norms.Elementwise LaurentSeries

attribute [local instance] Clarity.holds

section
variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {n m : FI} {B : P → PointComparison n} {Z : P → PointComparison m}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

private theorem Plan.root_grading (a : Plan φ n B Y) (r : a.Orders) :
    ∃ g : Grading n, ∀ l u W, a.estimates l r u W → a.atVertex l g u W := by
  cases a with
  | fuel => exact ⟨r, fun _ _ _ h => h⟩
  | @plus i j _ _ _ _ a b =>
    change Grading (FI.of (i.α ⊕ j.α)) × a.Orders × b.Orders at r
    exact ⟨r.1, fun _ _ _ h => h.1⟩
  | @map i j _ _ _ a _ _ _ =>
    change Grading j × MinorData i j × a.Orders at r
    exact ⟨r.1, fun _ _ _ h => h.1⟩
  | @comap i j _ _ _ a _ _ _ =>
    change Grading i × MinorData j i × a.Orders at r
    exact ⟨r.1, fun _ _ _ h => h.1⟩

private theorem Plan.image_of_horizontal (a : Plan φ n B Y) (f : Arrow R n m)
    (ag : f.agrees φ B Z) (epi : Surjective f.betti.mulVec) (l : a.Charts)
    (t : MinorData n m) (u : a.Curves) (W : Set P)
    (h : t.Onto W (a.horizontal l u) ((a.map f ag epi).horizontal l u)
      (fun p => f.dr.map (φ p))) : a.atImage f ag epi l t u W := by
  refine ⟨h, fun ha hb => ?_⟩
  have h₁ := funext fun p => funext (a.read_eq l u p)
  have h₂ := funext fun p => funext ((a.map f ag epi).read_eq l u p)
  rw [h₁, h₂]
  exact h.period (fun p => (B p).P) (fun p => (Z p).P) ha hb (fun p _ => (ag p).P)
end

namespace Ordinary.ColdCoordinates

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {p : CentralPlan ok D X F s}
    {C : Matrix s.root.n J ℚ} (c : ColdCoordinates p C)

private theorem numbered_unit {m : ℕ} (i : Fin m ≃ s.root.n.α) (j : Fin m ≃ J) :
    IsUnit ((c.q.β.map (algebraMap ℚ ℂ)).submatrix j i) := by
  let T : Matrix J s.root.n.α ℂ := c.q.β.map (algebraMap ℚ ℂ)
  have ht : Bijective T.mulVecLin :=
    ⟨(injective_mulVec_map_iff ..).mpr (minj_of_leftInverse c.right),
      (surjective_mulVec_map_iff ..).mpr c.onto⟩
  have eq : T.submatrix j i = basisMap ℂ j.symm * (T * basisMap ℂ i) := by
    rw [mul_basisMap, basisMap_mul]
    ext a b
    simp
  rw [eq]
  exact mulVec_injective_iff_isUnit.mp
    (mbij_mul (mbij_basisMap j.symm) (mbij_mul ht (mbij_basisMap i))).1

set_option maxHeartbeats 400000 in
/-- Append the cold vertex to an already estimated plan. -/
theorem extend_orders (r : s.plan.Orders) :
    ∃ r' : c.live.plan.Orders, ∀ l u W, s.plan.estimates l r u W →
      c.live.plan.estimates l r' u W := by
  obtain ⟨g, atRoot⟩ := s.plan.root_grading r
  let j : Fin g.m ≃ J := g.i.trans c.numbering
  let g' : Grading (FI.of J) := ⟨g.m, j, g.d⟩
  let t : MinorData s.root.n J := ⟨g.m, g.m, g.i, j, g.d, g.d, id, fun _ => rfl, 0⟩
  let T : Matrix J s.root.n.α ℂ := c.q.β.map (algebraMap ℚ ℂ)
  let A : Matrix (Fin g.m) (Fin g.m) ℂ := T.submatrix j g.i
  have hA : IsUnit A := c.numbered_unit g.i j
  have dr (v : EmbeddingReturn D.1) : c.q.dR.map (D.1.eval v.y) = T := by
    rw [c.constant]
    exact Matrix.ext fun i k => RingHom.congr_fun (RingHom.ext_rat
      ((D.1.eval v.y).comp (algebraMap ℚ D.1.A)) (algebraMap ℚ ℂ)) (c.q.β i k)
  have change_frame (M : Matrix (Fin g.m) (Fin g.m) ℂ) :
      push T (push (basisMap ℂ g.i) (push M (std g.d))) =
        push (basisMap ℂ j) (push (A * M) (std g.d)) := by
    have eq : T * basisMap ℂ g.i = basisMap ℂ j * A := by
      rw [mul_basisMap, basisMap_mul]
      ext a b
      simp [A]
    rw [← push_mul, eq, push_mul, ← push_mul _ M]
  let r' : Grading (FI.of J) × MinorData s.root.n J × s.plan.Orders := ⟨g', t, r⟩
  refine ⟨r', ?_⟩
  intro l u W est
  obtain ⟨ρ, L, Φ, hρ, hL, bounds, source⟩ := atRoot l u W est
  obtain ⟨M, hM, target⟩ := bounds.left_mul (K := max ‖A‖ ‖A⁻¹‖) (fun _ => A)
    (fun _ _ => hA)
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A).trans (le_max_left _ _))
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A⁻¹).trans (le_max_right _ _))
  have showAt (v) (hv : v ∈ W) (z : ℂ) (hz : z ≠ 0) (hr : ‖z‖ < ρ) :
      c.live.plan.horizontal l u v z =
        push (basisMap ℂ j) (push (A * Φ v z) (std g.d)) := by
    change push (c.q.dR.map (D.1.eval v.y)) (s.plan.horizontal l u v z) = _
    rw [dr, (source v hv).1 z hz hr, change_frame]
  refine ⟨?_, Plan.image_of_horizontal s.plan c.arrow c.agrees c.onto l t u W ?_, est⟩
  · refine ⟨ρ, M, _, hρ, hM, target, ?_⟩
    intro v hv
    refine ⟨showAt v hv, ?_, ?_⟩
    · change Antitone (c.live.root.flag ℂ (D.1.eval v.y)).sp
      rw [c.sp]
      exact fun _ _ hij => Submodule.map_mono ((source v hv).2.1 hij)
    · change (c.live.root.flag ℂ (D.1.eval v.y)).sp =
        push (basisMap ℂ j) (push (A * Φ v 0) (std g.d))
      rw [c.sp, dr, (source v hv).2.2, change_frame]
  · refine ⟨ρ, L, M, 1, Φ, _, hρ, hL, hM, one_pos, bounds, target, ?_⟩
    intro v hv z hz hr
    refine ⟨(source v hv).1 z hz hr, showAt v hv z hz hr, ?_⟩
    change 1 * ‖z‖ ^ (0 : ℕ) ≤
      ‖((A * Φ v z)⁻¹ * (c.q.dR.map (D.1.eval v.y)).submatrix j g.i * Φ v z).det‖
    have unit := (target v hv z hr).2.1
    rw [dr, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp unit)]
    simp

end Ordinary.ColdCoordinates
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
