import SectionConjecture.LogBound.PlaneAnchor.SheetCharts
import SectionConjecture.LogBound.PlaneAnchor.SegmentGerm
import SectionConjecture.LogBound.PlaneAnchor.LiftedGerm
import SectionConjecture.LogBound.PlaneAnchor.PaidNumerator

/-!
# Integrals on the chosen sheets

Use a single cochain on each chart. The differential and the numerator
are both divided by the leading coefficient of the projected equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical.SheetCharts

open AlgebraicGeometry PlaneTest Filter Topology
open OAI.NumberTheory.Transcendence Analytic Geo Betti PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] {m d : ℕ} {c : ℝ} {H : Hall} {n : Type}
    [DecidableEq n] [Fintype n] {P : MarkedPlane H n} {x : T → H.Mark} {V : Vertical T m d}
    {s : ℂ} (A : SheetCharts P x V s)

private theorem on_lift
    (ha : ∀ t z, AnalyticAt ℂ (fun p : ℂ × ℂ => V.equation (t, p)) z)
    (aff : ∀ t, IsAffine (P.loops (x t)).Y.X)
    (gen : ∀ t, let b := (P.cart (x t)).hom.appTop.hom
      Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj (P.loops (x t)).Y.π)
        ![b P.x, b P.y]))
    {i : Fin m} {j : Fin 7} (l : Lift V c i j) :
    let t := l.q.val.1
    let a := testLeg l.q.val i j
    let r := P.atFibre (x t)
    ∃ f : ℝ → (P.loops (x t)).Y.ratPt, SmoothOn f (Set.Icc 0 1) ∧
      (∀ u : I, f u = A.affine l.q (l.p u)) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (r P.x ∘ f) u ∧ DifferentiableAt ℝ (r P.y ∘ f) u ∧
        HasDerivAt (fun v => r P.x (f v) + s * r P.y (f v)) (testSpeed l.q.val i j) u ∧
        (V.P (t, a u)).derivative.eval (ordinate l.p u) ≠ 0 ∧
        r P.x (f u) = a u - s * ordinate l.p u ∧ r P.y (f u) = ordinate l.p u := by
  let t := l.q.val.1
  let a := testLeg l.q.val i j
  let r := P.atFibre (x t)
  let b := (P.cart (x t)).hom.appTop.hom
  have := aff t
  obtain ⟨w, e, live⟩ := l.germ ha
  obtain ⟨f, smooth, path, coords⟩ := Clock.lifted_germ (b P.x) (b P.y) (gen t)
    (fun u => A.affine l.q (l.p u)) (fun u => a u - s * w u) w (by
      intro u
      rw [e u.property, show a u = _ from (l.projects u).symm, ordinate,
        Set.projIcc_of_mem _ u.property]
      exact A.read t _) (by
        intro u h
        exact ⟨(live u h).2.1.sub (analyticAt_const.mul (live u h).1), (live u h).1⟩) (by
          intro u h
          filter_upwards [(live u h).2.2.1] with v hv
          exact ⟨A.place t ⟨(a v, w v), hv⟩, A.read _ _⟩)
  refine ⟨f, smooth, path, fun u h => ?_⟩
  have hx : (r P.x ∘ f) =ᶠ[𝓝 u] fun v => a v - s * w v := (coords u h).mono fun _ hc => hc.1
  have hy : (r P.y ∘ f) =ᶠ[𝓝 u] w := (coords u h).mono fun _ hc => hc.2
  have dx := ((live u h).2.1.sub (analyticAt_const (v := s) |>.mul (live u h).1)).differentiableAt
  refine ⟨dx.congr_of_eventuallyEq hx, (live u h).1.differentiableAt.congr_of_eventuallyEq hy,
    (speed_at _ _ _ _).congr_of_eventuallyEq ?_, ?_, ?_, ?_⟩
  · filter_upwards [coords u h] with v hv
    change r P.x (f v) + s * r P.y (f v) = a v
    rw [show r P.x (f v) = _ from hv.1, show r P.y (f v) = _ from hv.2, sub_add_cancel]
  · rw [← e h]; exact (live u h).2.2.2
  · exact hx.eq_of_nhds.trans (by rw [e h])
  · exact hy.eq_of_nhds.trans (e h)

/-- Read the k-th column of the original marked matrix in every test. -/
theorem column [Comparison] {g : Growth T}
    (ha : ∀ t z, AnalyticAt ℂ (fun p : ℂ × ℂ => V.equation (t, p)) z)
    (aff : ∀ t, IsAffine (P.loops (x t)).Y.X)
    (gen : ∀ t, let b := (P.cart (x t)).hom.appTop.hom
      Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj (P.loops (x t)).Y.π)
        ![b P.x, b P.y]))
    (k : n) (d₀ : T → ℂ) (nz : ∀ t, d₀ t ≠ 0)
    (polar : ∀ t u, let r := P.atFibre (x t)
      (V.P (t, r P.x u + s * r P.y u)).derivative.eval (r P.y u) =
        d₀ t * (r P.p u + s * r P.q u))
    {J : Type} [Fintype J] (a : J → T → ℂ) (r b : J → ℕ) (cost : ∀ j, g.Bound (a j))
    (num : ∀ t u, let f := P.atFibre (x t)
      ∑ j, a j t * (f P.x u + s * f P.y u) ^ r j * f P.y u ^ b j =
        d₀ t * f (P.A k) u) :
    ∃ B : V.Column c g, ∀ q, (cochain ℂ q.Curve).cl (B.z q) =
      ∑ i, (P.matrix (x q.val.1)) i k • A.classes q i := by
  choose z cycle cl read using fun t => P.measured_paths (x t) k
  refine ⟨{ J := J, a := a, r := r, s := b, cost := cost
            z := fun q => (pull ℂ (A.affine q)).f 1 (z q.val.1)
            cycle := fun q => (cycle q.val.1).map _
            leg := ?_ }, ?_⟩
  · intro i j l
    let t := l.q.val.1
    let h := P.atFibre (x t)
    obtain ⟨f, smooth, path, good⟩ := A.on_lift ha aff gen l
    have eq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        h P.x (f u) + s * h P.y (f u) = testLeg l.q.val i j u := by
      unfold h t
      rw [(good u hu).2.2.2.2.1, (good u hu).2.2.2.2.2, sub_add_cancel]
    have der (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        (V.P (t, testLeg l.q.val i j u)).derivative.eval (ordinate l.p u) =
          d₀ t * (h P.p (f u) + s * h P.q (f u)) := by
      rw [← eq u hu, ← (good u hu).2.2.2.2.2]
      exact polar t (f u)
    rw [pathEval_pull]
    refine (read t (l.p.map (A.affine l.q).continuous) f smooth path s
      (testSpeed l.q.val i j) ?_).trans ?_
    · intro u hu
      obtain ⟨dx, dy, speed, reg, -⟩ := good u hu
      exact ⟨dx, dy, speed, (mul_ne_zero_iff.mp ((der u hu).symm.trans_ne reg)).2⟩
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have atnum : ∑ z, a z t * testLeg l.q.val i j u ^ r z * ordinate l.p u ^ b z =
        d₀ t * h (P.A k) (f u) := by
      rw [← eq u hu, ← (good u hu).2.2.2.2.2]
      exact num t (f u)
    change h (P.A k) (f u) * testSpeed l.q.val i j / (h P.p (f u) + s * h P.q (f u)) =
      (∑ z, a z t * testLeg l.q.val i j u ^ r z * ordinate l.p u ^ b z) *
        testSpeed l.q.val i j / (V.P (t, testLeg l.q.val i j u)).derivative.eval (ordinate l.p u)
    rw [atnum, der u hu, mul_assoc (d₀ t), mul_div_mul_left _ _ (nz t)]
  · intro q
    change (cochain ℂ q.Curve).cl ((pull ℂ (A.affine q)).f 1 (z q.val.1)) = _
    rw [← Cx.Hom.H_cl _ (cycle _), ← pullH_apply, cl, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (_ • ·) (pullH_comp_apply ℂ (P.toFull _) (A.affine q) _).symm

end SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical.SheetCharts
