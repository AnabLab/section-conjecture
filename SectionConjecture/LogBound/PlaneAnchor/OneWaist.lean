import SectionConjecture.LogBound.PlaneAnchor.TopologicalTurn
import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist

/-!
# Detecting a class on one annulus

Prefix III of the log bound. A loop of winding one detects a class on the
annulus. If there is a return path outside the twisting collar, any class
fixed by the turn must therefore restrict to zero on the collar.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {A : Type} [AddCommGroup A]

/-- The radial coordinate is arbitrary. The angle makes one turn, with
no monotonicity requirement on its lift. -/
theorem annulus_detect {x : I × Circle} (p : Path x x)
    (a : C(I, ℝ)) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (hp : ∀ t, (p t).2 = x.2 * Circle.exp (2 * Real.pi * a t))
    (w : cohom A (I × Circle) 1) :
    loopValue p w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ map_zero _⟩
  have : ContractibleSpace I := contractible_interval
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨u, hu, hpow⟩ := Node.waist_powers x
  have h1 : loopValue (u 1) w = 0 := by
    have hp1 : p.Homotopic ((u 1).trans (Path.refl x)) :=
      (Node.homotopic_waist_iff _ p 1 (u 1) (hu 1)).2 ⟨a, h₀, by simp [h₁], hp⟩
    rw [← hw, loopValue_homotopic hp1, loopValue_trans, loopValue_refl, add_zero]
  refine loopValue_ext_based (x := x) fun q ↦ ?_
  obtain ⟨b, hb⟩ := Circle.exp_surjective x.2
  obtain ⟨Q, Q₀, hQ⟩ := Node.TopologicalTurn.exists_lift q b hb.symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (by rw [← hQ 1, q.target, hb] : Circle.exp (Q 1) = Circle.exp b)
  have hq : q.Homotopic ((u k).trans (Path.refl x)) := by
    refine (Node.homotopic_waist_iff _ q k (u k) (hu k)).2
      ⟨⟨fun t ↦ (Q t - b) / (2 * Real.pi), by fun_prop⟩, ?_, ?_, fun t ↦ ?_⟩
    · simp [Q₀]
    · change (Q 1 - b) / (2 * Real.pi) = k
      rw [hk, add_sub_cancel_left, mul_div_cancel_right₀ _ hpi]
    · change _ = x.2 * Circle.exp (2 * Real.pi * ((Q t - b) / (2 * Real.pi)))
      rw [mul_div_cancel₀ _ hpi, hQ, ← hb, ← Circle.exp_add, add_sub_cancel]
  have hk' : loopClass (u k) = k • loopClass (u 1) :=
    (congrArg Additive.ofMul (hpow k)).trans (ofMul_zpow k _)
  rw [map_zero, loopValue_homotopic hq, loopValue_trans, loopValue_refl, add_zero,
    ← character_class, hk', map_zsmul, character_class, h1, smul_zero]

/-- A closed loop crosses the annulus once and returns along a path
fixed pointwise by T. The two angular endpoints can be different. -/
theorem crossing_detect {X : Type} [TopologicalSpace X]
    (T : C(X, X)) (f : C(I × Circle, X))
    (ρ : C(I, ℝ)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (twist : ∀ (u : I) (z : Circle),
      T (f (u, z)) = f (u, z * Circle.exp (2 * Real.pi * ρ u)))
    (z : C(I, Circle)) (r : Path (f (1, z 1)) (f (0, z 0)))
    (hr : ∀ t, T (r t) = r t)
    (w : cohom A X 1) (fixed : (pull A T).H 1 w = w) :
    (pull A f).H 1 w = 0 := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj w
  let p : Path (f (0, z 0)) (f (1, z 1)) :=
    { toFun := fun u ↦ f (u, z u)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let q : Path (f (0, z 0)) (f (1, z 1)) :=
    { toFun := fun u ↦ f (u, z u * Circle.exp (2 * Real.pi * ρ u))
      continuous_toFun := by fun_prop
      source' := by simp [h₀]
      target' := by simp [h₁] }
  have e : pathEval p c = pathEval q c := by
    have h := DFunLike.congr_arg (loopValue (p.trans r)) fixed
    rw [loopValue_pull, loopValue_cl _ hc, loopValue_cl _ hc, Path.map_trans,
      pathEval_trans hc, pathEval_trans hc,
      pathEval_congr (p := p.map T.continuous) (q := q) fun u ↦ twist u (z u),
      pathEval_congr (p := r.map T.continuous) (q := r) hr] at h
    exact (add_right_cancel h).symm
  let g : C(I × Circle, X) := ⟨fun y ↦ f (y.1, z y.1 * y.2), by fun_prop⟩
  have tw := Node.twist_value hc g ρ h₀ h₁ p q
    ((Node.TopologicalTurn.waist (1, z 1) 1).map f.continuous)
    (fun u ↦ by simp [p, g]) (fun _ ↦ rfl)
    (fun t ↦ by simp [g, Node.TopologicalTurn.waist])
  rw [← e, left_eq_add] at tw
  refine (annulus_detect (Node.TopologicalTurn.waist (1, z 1) 1)
    ⟨fun t ↦ t, by fun_prop⟩ rfl rfl (fun t ↦ ?_) _).1 ?_
  · simp [Node.TopologicalTurn.waist]
  · rw [loopValue_pull, loopValue_cl _ hc, tw]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
