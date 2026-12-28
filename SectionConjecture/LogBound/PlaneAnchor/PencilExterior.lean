import SectionConjecture.LogBound.PlaneAnchor.EndBands
import SectionConjecture.LogBound.PlaneAnchor.PencilChart

/-!
# Exterior return on the nearby projective fibre

Both the return path and the turn use the same motion. Record the
endpoints in product coordinates to match the crossing in the annulus.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology Metric Smoothing
open scoped unitInterval

variable {d : ℕ} {a : ℂ} {r : ℝ}

/-- Motion in the complement of the innermost bidisk, in one common disk of times. -/
structure Outside (e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ)) (r : ℝ) where
  radius : ℝ
  pos : 0 < radius
  lift : Pencil d a × ℂ → Pencil d a
  fixed : ∀ x, lift (x, time x) = x
  near : ∀ x t, ‖time x‖ < radius → ‖t‖ < radius →
    (x ∈ exterior e (r / 4) → ContinuousAt lift (x, t) ∧ time (lift (x, t)) = t) ∧
    (x ∈ exterior e (r / 2) ∩ filled e r → lift (x, t) = keepOuter e (x, t)) ∧
    (x ∈ exterior e r → lift (x, t) ∉ filled e (r / 2))

theorem pencil_outside (hd : 3 ≤ d) (ha : a ^ d = -1) (u : OpenPartialHomeomorph ℂ ℂ)
    (hu : a ∈ u.source) (hz : u a = 0) (hs : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x)
    (hr : 0 < r) (hc : closedBall 0 r ⊆ (productChart hd a u).target) :
    Nonempty (Outside (productChart hd a u) r) := by
  let _ := pencil_t4 hd a
  have move : ∀ x : Pencil d a, time x = 0 →
      (x ∈ (productChart hd a u).source → productChart hd a u x ≠ 0) →
      OAI.NumberTheory.Transcendence.Betti.CanMove time ∅ x := by
    intro x h hne
    apply pencil_move hd ha x h
    intro hv
    exact (vertex_zero hd u hu hz hv).elim hne
  obtain ⟨H, hfixed, hnear⟩ := exterior_bands (productChart hd a u) time (time_proper hd a)
    (fun _ hx => productChart_time hd u hs hx) move hr hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨⟨ε, hε, H, hfixed, ?_⟩⟩
  intro x t hx ht
  have hm : (time x, t) ∈ ball ((0 : ℂ), (0 : ℂ)) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq] using And.intro hx ht
  exact hball hm x rfl

/-- Parametrize the exterior arc on the zero fibre of the projective family. -/
def ExteriorReturn.central {u : OpenPartialHomeomorph ℂ ℂ}
    (P : ExteriorReturn d a u r) (hd : 3 ≤ d) : C(I, Pencil d a) :=
  ⟨fun t => inPencil hd a (P.path t), (continuous_inPencil hd a).comp P.path.continuous⟩

variable {u : OpenPartialHomeomorph ℂ ℂ}

theorem at_affine (hd : 3 ≤ d) (a : ℂ) (q : ℂ × ℂ) :
    affinePair (inPencil hd a q) = q :=
  (planeChart hd a).right_inv (show q ∈ Set.univ from trivial)

theorem exterior_at_affine (hd : 3 ≤ d) {q : ℂ × ℂ}
    (h : q ∈ (neck u).source → r ≤ ‖neck u q‖) :
    inPencil hd a q ∈ exterior (productChart hd a u) r := by
  rw [mem_exterior]
  intro x
  have hx := x.2
  change affinePair (inPencil hd a q) ∈ (neck u).source at hx
  change r ≤ ‖neck u (affinePair (inPencil hd a q))‖
  rw [at_affine] at hx ⊢
  exact h hx

theorem ExteriorReturn.nearby (P : ExteriorReturn d a u r) (hd : 3 ≤ d)
    (hr : 0 < r) (hc : closedBall 0 r ⊆ (productChart hd a u).target)
    (H : Outside (productChart hd a u) r) {t : ℂ} (ht : ‖t‖ < H.radius) :
    ∃ γ : C(I, Pencil d a),
      (∀ b, time (γ b) = t ∧ γ b ∉ filled (productChart hd a u) (r / 2)) ∧
      γ 0 = (productChart hd a u).symm (t / (neck u P.left).2, (neck u P.left).2) ∧
      γ 1 = (productChart hd a u).symm ((neck u P.right).1, t / (neck u P.right).1) := by
  let c := P.central hd
  have hc₀ (b : I) : time (c b) = 0 := P.fibre b
  have he (b : I) := H.near (c b) t (by rw [hc₀, norm_zero]; exact H.pos) ht
  have hext (b : I) : c b ∈ exterior (productChart hd a u) r :=
    exterior_at_affine hd (P.outside b)
  have hv (b : I) := (he b).1 ((mem_exterior _).mpr fun hx =>
    (show r / 4 ≤ r by linarith).trans ((mem_exterior _).mp (hext b) hx))
  have hcont : Continuous fun b => H.lift (c b, t) :=
    continuous_iff_continuousAt.mpr fun b =>
      (hv b).1.comp (f := fun i => (c i, t)) (c.continuous.continuousAt.prodMk continuousAt_const)
  have fix (b : I) (hq : P.path b ∈ (neck u).source) (h : ‖neck u (P.path b)‖ = r) :
      H.lift (c b, t) = keepOuter (productChart hd a u) (c b, t) := by
    apply (he b).2.1
    refine ⟨(mem_exterior _).mpr fun hx =>
      (show r / 2 ≤ r by linarith).trans ((mem_exterior _).mp (hext b) hx), ?_⟩
    rw [mem_filled _ hc]
    refine ⟨⟨affine_in _, ?_⟩, ?_⟩
    · change affinePair (inPencil hd a (P.path b)) ∈ (neck u).source
      rwa [at_affine]
    · change ‖neck u (affinePair (inPencil hd a (P.path b)))‖ ≤ r
      rw [at_affine, h]
  refine ⟨⟨_, hcont⟩, fun b => ⟨(hv b).2, (he b).2.2 (hext b)⟩, ?_, ?_⟩
  · change H.lift (c 0, t) = _
    rw [fix 0 (P.path.source.symm ▸ P.initial.1)
      (by rw [P.path.source, Prod.norm_def, P.initial.2.1, norm_zero, P.initial.2.2,
        max_eq_right hr.le])]
    have eq : productChart hd a u (c 0) = neck u P.left := by
      change neck u (affinePair (inPencil hd a (P.path 0))) = _
      rw [at_affine, P.path.source]
    simp only [keepOuter, eq, P.initial.2.1, norm_zero, P.initial.2.2, ite_eq_left hr]
  · change H.lift (c 1, t) = _
    rw [fix 1 (P.path.target.symm ▸ P.final.1)
      (by rw [P.path.target, Prod.norm_def, P.final.2.1, norm_zero, P.final.2.2,
        max_eq_left hr.le])]
    have eq : productChart hd a u (c 1) = neck u P.right := by
      change neck u (affinePair (inPencil hd a (P.path 1))) = _
      rw [at_affine, P.path.target]
    simp only [keepOuter, eq, P.final.2.1, norm_zero, P.final.2.2, ite_eq_right (not_lt.mpr hr.le)]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
