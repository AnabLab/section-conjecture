import SectionConjecture.LogBound.InitialMotions.WalkLogs
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions

/-!
# The limiting endpoints of the terminal steps

Pojunction 146–164. Before using the disk estimates, pass from the
two logarithms of the ramp to the endpoints of every pure step.
Each pure step has code zero. On a stationary coordinate the
logarithm itself is fixed throughout that step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.InitialMotions

open Filter Topology OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm

variable {S : Shape} {d : ℕ} (order : Fin d ≃ S.Q)
  {ι : Type} {f : Filter ι} {x y : ι → S.Q → ℂ} {u v : S.Q → ℂ}
  {c : S.Code} {a : S.Q} {H : ℝ} {C : ℕ}

/-- The two ends of a step in the physical order, with false at
the input and true at the output of the gate. -/
def side (j : Fin (d + 1)) (b : Bool) : Fin (d + 2) :=
  if b then j.castSucc else j.succ

theorem walk_tendsto (hx : Tendsto x f (𝓝 u)) (hy : Tendsto y f (𝓝 v))
    (j : Fin (d + 2)) :
    Tendsto (fun i => walkLog order (x i) (y i) j) f (𝓝 (walkLog order u v j)) := by
  cases j using Fin.cases with
  | zero => simpa only [walkLog, Fin.cons_zero] using hy
  | succ j =>
    apply tendsto_pi_nhds.mpr
    intro a
    simp only [walkLog, Fin.cons_succ]
    by_cases ha : a ∈ visited order j
    · simpa only [ite_eq_left ha] using (tendsto_pi_nhds.mp hx a)
    · simp only [ite_eq_right ha]
      exact tendsto_const_nhds

private theorem step_fixed (h : EqOutside a u v) (j : Fin (d + 1)) (b b' : Bool) :
    EqOutside (Fin.cons (α := fun _ => S.Q) a order j)
      (walkLog order u v (side j b)) (walkLog order u v (side j b')) := by
  have fixed := walk_fixed order u v a h j
  cases b <;> cases b'
  · exact EqOutside.rfl _ _
  · exact fixed
  · exact fun i hi => (fixed i hi).symm
  · exact EqOutside.rfl _ _

/-- The clipping of the pure coordinates preserves the size bound.
The letter conditions are needed only at the original two ramp ends. -/
theorem walk_ends (hH : 0 ≤ H) (code : S.CodeBounds c (H ^ C))
    (hu : S.AdmissibleEndpoint c H u) (hv : S.AdmissibleEndpoint c H v)
    (j : Fin (d + 1)) :
    let cj := Fin.cons (α := fun _ => S.Code) c (fun _ => 0) j
    S.CodeBounds cj (H ^ C) ∧
      ∀ b, S.AdmissibleEndpoint cj H (walkLog order u v (side j b)) := by
  cases j using Fin.cases with
  | zero =>
    refine ⟨code, ?_⟩
    intro b
    cases b
    · simpa [walkLog, side, visited_zero] using hu
    · exact hv
  | succ j =>
    have small (l : Fin (d + 1)) :
        S.AdmissibleEndpoint 0 H (walkLog order u v l.succ) := by
      refine ⟨fun i => ?_, by simp⟩
      simp only [walkLog, Fin.cons_succ]
      split
      · exact hu.size i
      · rw [norm_zero]
        positivity
    have pos : 0 ≤ H ^ C := pow_nonneg hH _
    refine ⟨⟨by simp [pos], by simp, by simp [pos]⟩, fun b => ?_⟩
    cases b
    · exact small j.succ
    · exact small j.castSucc

/-- The fixed logarithm and convergence inputs of the marked transport
on every leg. No additional centre or subsequence is chosen. -/
theorem walk_limits [f.NeBot] (hx : Tendsto x f (𝓝 u)) (hy : Tendsto y f (𝓝 v))
    (h : ∀ᶠ i in f, EqOutside a (x i) (y i)) (j : Fin (d + 1)) :
    let axis := Fin.cons (α := fun _ => S.Q) a order j
    let U := fun b => walkLog order u v (side j b)
    let X := fun b i => walkLog order (x i) (y i) (side j b)
    (∀ b b', EqOutside axis (U b) (U b')) ∧
      (∀ b, Tendsto (X b) f (𝓝 (U b))) ∧
      (∀ b b', ∀ᶠ i in f, EqOutside axis (X b i) (X b' i)) := by
  have fixed : EqOutside a u v := by
    intro i hi
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hx i)
      (tendsto_pi_nhds.mp hy i) (h.mono fun _ hl => hl i hi)
  exact ⟨step_fixed order fixed j, fun b => walk_tendsto order hx hy (side j b),
    fun b b' => h.mono fun _ hi => step_fixed order hi j b b'⟩

/-- Fix the four finite lists on every edge from the two limiting
logarithms. The field, the cast, the plays and the daily perturbations
can all be chosen afterwards. -/
theorem walk_menus {τ : ℝ} {K N : ℕ} [NeZero N]
    (hH : 0 ≤ H) (supply : DiskEstimates S C K τ H) (hN : H ^ K ≤ (N : ℝ))
    (code : S.CodeBounds c (H ^ C))
    (hu : S.AdmissibleEndpoint c H u) (hv : S.AdmissibleEndpoint c H v)
    (fixed : EqOutside a u v) :
    let axis := Fin.cons (α := fun _ => S.Q) a order
    let codes := Fin.cons (α := fun _ => S.Code) c (fun _ => 0)
    ∃ menu : ∀ j, Bool → Bool → Finset (S.Label (codes j) (axis j) N),
      ∀ j b b', Shape.ReturnLabels τ H K (menu j b b')
        (walkLog order u v (side j b)) (walkLog order u v (side j b')) := by
  intro axis codes
  have leg (j : Fin (d + 1)) (b b' : Bool) :=
    let h := walk_ends order hH code hu hv j
    supply.menu (axis j) N hN h.1 (h.2 b) (h.2 b') (step_fixed order fixed j b b')
  choose menu good using leg
  exact ⟨menu, good⟩

end SectionConjecture.LogBound.InitialMotions
