import SectionConjecture.LogBound.PlaneAnchor.PencilExterior
import SectionConjecture.LogBound.PlaneAnchor.BandRotation

/-!
# A sweep over the loop about the singular parameter

Apply the product formula in the nodal bidisk and the common exterior
motion on its complement. Both formulas hold on the closed overlap.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology Metric Smoothing
open scoped unitInterval

/-- The turn is based at the positive real parameter s. -/
def around (s : ℝ) : C(I, ℂ) :=
  ⟨fun t => (s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ), by fun_prop⟩

@[simp] theorem around_zero (s : ℝ) : around s 0 = (s : ℂ) := by simp [around]
@[simp] theorem around_one (s : ℝ) : around s 1 = (s : ℂ) := by simp [around]
@[simp] theorem norm_around {s : ℝ} (hs : 0 < s) (t : I) : ‖around s t‖ = s := by
  change ‖(s : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)‖ = s
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

variable {d : ℕ} {a : ℂ} {r s : ℝ} {Y : Type} [TopologicalSpace Y]

/-- The first coordinate at the end records the twist. Off the
middle bidisk the final map is the identity on the original points. -/
structure Sweep (e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ))
    (r s : ℝ) (j : C(Y, Pencil d a)) where
  ρ : C(ℝ, ℝ)
  large : ρ r = 0
  small : ρ (s / r) = 1
  F : C(I × Y, Pencil d a)
  project : ∀ t y, time (F (t, y)) = around s t
  initial : ∀ y, F (0, y) = j y
  fixed : ∀ y, j y ∈ exterior e (r / 2) → F (1, y) = j y
  turn : ∀ y, j y ∈ filled e r →
    F (1, y) ∈ filled e r ∧
    (e (F (1, y))).1 = (e (j y)).1 * (Circle.exp (2 * Real.pi * ρ ‖(e (j y)).1‖) : ℂ)

theorem Outside.sweep {e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ)}
    (H : Outside e r) (prod : ∀ x ∈ e.source, time x = (e x).1 * (e x).2)
    (hr : 0 < r) (hc : closedBall 0 r ⊆ e.target)
    (hs : 0 < s) (h : s < r ^ 2 / 16) (hε : s < H.radius)
    (j : C(Y, Pencil d a)) (hj : ∀ y, time (j y) = (s : ℂ)) :
    Nonempty (Sweep e r s j) := by
  classical
  obtain ⟨ρ, Q, hlarge, hsmall, hQ⟩ := band_rotation hr hs h
  let K := (j ∘ Prod.snd : I × Y → Pencil d a) ⁻¹' filled e r
  let L := (j ∘ Prod.snd : I × Y → Pencil d a) ⁻¹' exterior e (r / 2)
  let A := fun p : I × Y => e.symm (Q (e (j p.2), p.1))
  let B := fun p : I × Y => H.lift (j p.2, around s p.1)
  have hc' := j.continuous.comp (continuous_snd (X := I) (Y := Y))
  have hK (p : I × Y) (hp : p ∈ K) := (mem_filled e hc).mp
    (show j p.2 ∈ filled e r from hp)
  have hk (p : I × Y) (hp : p ∈ K) :=
    hQ (e (j p.2)) ((prod _ (hK p hp).1).symm.trans (hj p.2))
  have hq (p : I × Y) (hp : p ∈ K) : Q (e (j p.2), p.1) ∈ e.target := by
    apply hc
    rw [Metric.mem_closedBall, dist_zero_right, ((hk p hp).2.2 p.1).2.1]
    exact (hK p hp).2
  have he (p : I × Y) := H.near (j p.2) (around s p.1)
    (by rw [hj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hε)
    (by rw [norm_around hs]; exact hε)
  have hl (p : I × Y) (hp : p ∈ L) := (he p).1 ((mem_exterior e).mpr fun hx =>
    (show r / 4 ≤ r / 2 by linarith).trans ((mem_exterior e).mp hp hx))
  have overlap (p : I × Y) (hp : p ∈ K) (hp' : p ∈ L) : A p = B p := by
    have eq := ((hk p hp).2.2 p.1).2.2 ((mem_exterior e).mp hp' (hK p hp).1)
    exact (congrArg e.symm eq).trans ((he p).2.1 ⟨hp', hp⟩).symm
  let G := K.piecewise A B
  have ga (p : I × Y) (hp : p ∈ K) : G p = A p := Set.piecewise_eq_of_mem _ _ _ hp
  have gb (p : I × Y) (hp : p ∈ L) : G p = B p := by
    by_cases hk' : p ∈ K
    · exact (ga p hk').trans (overlap p hk' hp)
    exact Set.piecewise_eq_of_notMem _ _ _ hk'
  have cover : K ∪ L = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    by_cases hmem : p ∈ K
    · exact Or.inl hmem
    refine Or.inr ((mem_exterior e).mpr fun hsrc => ?_)
    by_contra! hlt
    exact hmem ((mem_filled e hc).mpr ⟨hsrc, by linarith⟩)
  have cont : Continuous G := by
    rw [← continuousOn_univ, ← cover]
    apply ContinuousOn.union_of_isClosed _ _ ((closed_filled e hc).preimage hc')
      ((closed_exterior e _).preimage hc')
    · apply ContinuousOn.congr (f := A) _ (fun p hp => ga p hp)
      intro p hp
      have he' : ContinuousAt (fun q : I × Y => e (j q.2)) p :=
        (e.continuousAt (hK p hp).1).comp (f := fun q : I × Y => j q.2) hc'.continuousAt
      exact ((e.symm.continuousAt (hq p hp)).comp
        (f := fun q : I × Y => Q (e (j q.2), q.1))
        (Q.continuous.continuousAt.comp (f := fun q : I × Y => (e (j q.2), q.1))
          (he'.prodMk continuousAt_fst))).continuousWithinAt
    · apply ContinuousOn.congr (f := B) _ (fun p hp => gb p hp)
      intro p hp
      exact ((hl p hp).1.comp (f := fun q : I × Y => (j q.2, around s q.1))
        (hc'.continuousAt.prodMk ((around s).continuous.continuousAt.comp
          (f := Prod.fst) continuousAt_fst))).continuousWithinAt
  refine ⟨⟨ρ, hlarge, hsmall, ⟨G, cont⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro t y
    change time (G (t, y)) = _
    rcases (show (t,y) ∈ K ∪ L by rw [cover]; trivial) with hp | hp
    · rw [ga _ hp, prod _ (e.map_target (hq _ hp))]
      rw [e.right_inv (hq _ hp)]
      exact ((hk _ hp).2.2 t).1
    · rw [gb _ hp]
      exact (hl _ hp).2
  · intro y
    change G (0, y) = _
    rcases (show ((0 : I),y) ∈ K ∪ L by rw [cover]; trivial) with hp | hp
    · rw [ga _ hp]
      exact (congrArg e.symm (hk _ hp).1).trans (e.left_inv (hK _ hp).1)
    · rw [gb _ hp]
      change H.lift (j y, around s 0) = _
      rw [around_zero, ← hj y, H.fixed]
  · intro y hy
    change G (1, y) = _
    rw [gb _ hy]
    change H.lift (j y, around s 1) = _
    rw [around_one, ← hj y, H.fixed]
  · intro y hy
    have hp : ((1 : I), y) ∈ K := hy
    change G (1, y) ∈ filled e r ∧ (e (G (1, y))).1 = _
    rw [ga _ hp, mem_filled e hc]
    have inv : e (A (1, y)) = Q (e (j y), 1) := e.right_inv (hq _ hp)
    refine ⟨⟨e.map_target (hq _ hp), ?_⟩, ?_⟩
    · rw [inv, ((hk _ hp).2.2 1).2.1]
      exact (hK _ hp).2
    · rw [inv]
      exact (hk _ hp).2.1

end SectionConjecture.LogBound.PlaneAnchor.Fermat
