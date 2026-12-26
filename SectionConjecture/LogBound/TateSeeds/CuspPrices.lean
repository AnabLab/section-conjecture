import SectionConjecture.LogBound.TateSeeds.CuspPath
import SectionConjecture.LogBound.TateSeeds.CuspField

/-!
# Elementary prices in the scalar pool

Trchoice §23.1 and [S] 8502–8543. For fixed vertices, price every
oriented elementary step at once, before choosing labels or the
truncation length. The cusp is the false slot of the two-variable
mesh and carries all the poles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

noncomputable section

open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Fare totalCharge_nonneg)
open MarkedCharts MovingGates BoundaryCosts.Physical Transport.Adapter

private theorem pad_pin (e : ℕ+) (n : ℕ) :
    Puiseux.pad cuspSlot (pin (fun _ : Unit => e) () n) = CompositeHeights.pin e n := by
  funext i
  cases i
  · change Puiseux.pad cuspSlot _ (cuspSlot ()) = _
    rw [pad_apply, pin, Pi.single_eq_same]
    rfl
  · exact pad_off cuspSlot _ (j := true) (fun ⟨_, h⟩ => Bool.false_ne_true h)

/-- Insert a one-variable step in a pool whose cusp slope covers
its rate. The larger pool can have a larger per-mode allowance. -/
theorem insert_tag {e : ℕ+} {w : Ink Unit} {f : Fare} {W : CompositeHeights.Ink}
    {m n : ℕ} {Y : Type} [Fintype Y] {A : Matrix Y Y (Puiseux Unit qbar)}
    (ha : Tag w (fun _ => e) () (f + w.tick m) A) (hs : ∀ v, w.s v ≤ W.z v) (ht : m ≤ n) :
    CompositeHeights.Tag W e (f + W.tick n) (A.map (Puiseux.rename cuspSlot)) := by
  have hp : f + w.tick m ≤ f + W.tick n := by
    refine add_le_add le_rfl ⟨ht, fun v => ?_⟩
    exact mul_le_mul (Nat.cast_le.mpr ht) ((hs v).trans (W.zs v))
      (w.s.nonneg _) (Nat.cast_nonneg _)
  intro v
  have h : w.h v ≤ W.h v ∘ cuspSlot := fun i => (w.hs v i).trans (hs v)
  have nn : 0 ≤ W.h v ∘ cuspSlot := fun i => W.nn v (cuspSlot i)
  have q := (ha.mono hp v).mono h nn le_rfl le_rfl
  rw [← pad_pin]
  exact ⟨Pole.rename cuspSlot q.pole,
    Bulk.rename cuspSlot (e := CompositeHeights.mesh e) (h := W.h v) q.bulk⟩

local instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

variable {X : Type} (v : CuspRoute X)

/-- Uniform over label types, actions, mode counts and both orientations.
The price per mode depends only on the intermediate jet multiplier. -/
theorem prices {w : Ink v.U.Var} (lit : Lit w v.r v.γ) :
    ∃ (f : Fare) (t : Finset qbar), ∀ (P : Pool),
      P.e = v.M.e → 10 * (v.C + 1) ≤ P.tax → (∀ a, w.s a ≤ P.w.z a) →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : v.M.G → Equiv.Perm Y)
        (D : ℕ) (i j : Fin (v.r.n + 1)),
        let A := step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)
        CompositeHeights.Tag P.w P.e (f + P.w.tick (P.tax * D)) A ∧
        ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
          ↑t ⊆ Set.range φ → OnM φ A := by
  let w' := TateSeeds.seedInk v.U w
  have a : Lights w' (fun _ : Unit => v.M.e) () v.fibre :=
    lit.subst (TateSeeds.fibre_fits v.M w)
  obtain ⟨f, hf⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    tag_step (a i) (a j) v.M.frame.kit).exists
  obtain ⟨t, ht⟩ := TateSeeds.step_field v.M v.U v.r cuspSlot
  refine ⟨f, t, ?_⟩
  intro P he tax rate Y _ _ ρ D i j
  refine ⟨?_, fun φ cover => ht φ cover v.γ v.rooted ρ D (v.C * D) i j⟩
  have hD : D + v.C * D ≤ (v.C + 1) * D := by rw [add_mul, one_mul, add_comm]
  have hs : Tag w' (fun _ => v.M.e) () (f + w'.tick (10 * (v.C + 1) * D))
      (step HahnSeries.C ρ D (v.C * D) (v.fibre i) (v.fibre j)) := by
    rw [mul_assoc]
    exact hf i j ρ true _ D (v.C * D) hD
  have hc : (Puiseux.rename (K := qbar) cuspSlot).comp HahnSeries.C = HahnSeries.C :=
    RingHom.ext fun _ => Puiseux.rename_C ..
  have e := insert_tag hs (W := P.w) rate (Nat.mul_le_mul_right D tax)
  rw [step_map, hc, ← he] at e
  exact e

end
end SectionConjecture.LogBound.SeedEstimates.CuspRoute
