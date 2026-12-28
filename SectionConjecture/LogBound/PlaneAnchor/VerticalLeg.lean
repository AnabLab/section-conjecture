import SectionConjecture.LogBound.PlaneAnchor.TestLeg
import SectionConjecture.LogBound.PlaneAnchor.SheetLeg
import SectionConjecture.LogBound.PlaneAnchor.VerticalSheets

/-!
# Growth of an adjoint integral on a leg of a labelled meridian

The polynomial in the base coordinate need not be monic. Its leading
coefficient enters both the root bound and the ordered difference product.
The polynomial in the vertical coordinate is monic, so its ordered product
is exactly the branch value estimated along the leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical

open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {m d : ℕ} {c : ℝ}
  {V : Vertical X m d} {g : Growth X}

/-- Fixed chart estimates independent of the tests, sheets and word. -/
structure Paid (V : Vertical X m d) (g : Growth X) : Prop where
  coeff : ∀ j ≤ m, g.Bound (fun x => (V.D x).coeff j)
  inv : g.Bound (fun x => (V.D x).leadingCoeff⁻¹)
  diff : g.Bound (fun x => ((V.D x).resultant (V.D x).derivative m (m - 1))⁻¹)
  vertical : ∀ j ≤ d, ∃ (s : Finset ℕ) (f : ℕ → X → ℂ),
    (∀ i ∈ s, g.Bound (f i)) ∧
      ∀ x z, (V.P (x, z)).coeff j = ∑ i ∈ s, f i x * z ^ i
  fy : Continuous fun u : X × ℂ × ℂ => (V.P (u.1, u.2.1)).derivative.eval u.2.2

variable {T : Type} (q : T → V.Tests c)

private lemma power {f : T → ℂ} {l : Growth T} (h : l.Bound f) (r : ℕ) :
    l.Bound (fun t => f t ^ r) := by
  induction r with
  | zero => simpa using (Growth.const (g := l) (1 : ℂ))
  | succ r ih => simpa only [pow_succ] using ih.mul h

omit [TopologicalSpace X] in
private lemma pullBound {f : X → ℂ} (r : T → X) (h : g.Bound f) :
    (alongMap g r).Bound (fun t => f (r t)) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun t => hN (r t)⟩

theorem Paid.differences (h : V.Paid g) (q : T → V.Tests c) :
    (alongMap g (fun t => (q t).val.1)).Bound (fun t =>
      (∏ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2},
        ((q t).val.2.1 ij.val.1 - (q t).val.2.1 ij.val.2))⁻¹) := by
  let r := fun t => (q t).val.1
  have top : g.Bound (fun x => (V.D x).leadingCoeff) :=
    (h.coeff m le_rfl).congr (fun x => by rw [← Polynomial.coeff_natDegree, V.order])
  refine ((power (pullBound r top) (m - 1 + m)).mul (pullBound r h.diff)).congr ?_
  intro t
  have hp := V.simple (r t)
  have e := (branch_resultant _ (V.order _) (V.ne _) hp).2 (q t).val.2.1
    (q t).property.1 (fun i => ((q t).property.2.1 _).mpr ⟨i, rfl⟩)
  change (V.D (r t)).leadingCoeff ^ _ * _ = _
  rw [e, mul_inv, mul_inv_cancel_left₀]
  exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (V.ne _))

/-- All lifts of one of the seven legs, over any subset of the tests. -/
theorem Paid.integral {J : Type} [Fintype J] (h : V.Paid g)
    (q : T → V.Tests c) (hc : 0 < c) (i : Fin m) (k : Fin 7)
    (a : J → X → ℂ) (p e : J → ℕ) (ha : ∀ j, g.Bound (a j))
    (y : T → ℝ → ℂ) (cy : ∀ t, ContinuousOn (y t) (Set.Icc 0 1))
    (hy : ∀ t (u : I), V.equation ((q t).val.1, testLeg (q t).val i k u, y t u) = 0) :
    let x := fun t => testLeg (q t).val i k
    let r := fun t => (q t).val.1
    (alongMap g r).Bound (fun t => ∫ u in (0 : ℝ)..1,
      (∑ j, a j (r t) * x t u ^ p j * y t u ^ e j) * testSpeed (q t).val i k /
        (V.P (r t, x t u)).derivative.eval (y t u)) := by
  intro x r
  obtain ⟨speed, pos, ne, cost⟩ := test_leg_growth (alongMap g r)
    (fun t => (q t).val) (fun t => (q t).property) hc (fun t => V.D (r t))
    (fun _ _ => rfl) (fun _ => V.order _) (fun _ => Polynomial.leadingCoeff_ne_zero.mpr (V.ne _))
    (fun j hj => pullBound r (h.coeff j hj)) (pullBound r h.inv) (h.differences q) i k
  let f (z : T × I) := (r z.1, x z.1 z.2)
  choose roots inj spec using fun z : T × I => V.sheets _ _ (ne z)
  refine sheet_leg (alongMap g r) (fun j t => a j (r t)) p e x y _
    (fun t u => V.P (r t, x t u)) roots (fun j => pullBound r (ha j)) speed pos
    (fun z => V.deg _) (fun z => V.monic _) ?_ (fun z j => (spec z _).mpr ⟨j, rfl⟩)
    inj ?_ (fun z => hy _ _) ?_
  · intro j hj
    obtain ⟨s, b, hb, eq⟩ := h.vertical j hj
    refine (Growth.sum (s := s)
      (f := fun m z => b m (r z.1) * x z.1 z.2 ^ m) (fun m hm =>
        (pullBound (fun z : T × I => r z.1) (hb m hm)).mul (power pos m))).congr ?_
    exact fun z => (eq _ _).symm
  · refine cost.congr ?_
    intro z
    have e := (branch_resultant _ (V.deg (f z)) (V.monic _).ne_zero
      ((V.eval _).symm.trans_ne (ne z))).2 (roots z) (inj z)
      (fun j => (spec z _).mpr ⟨j, rfl⟩)
    change ((V.D (f z).1).eval (f z).2)⁻¹ = _
    rw [V.eval, e, (V.monic _).leadingCoeff, one_pow, one_mul]
  · intro t
    have cx : Continuous (x t) := by
      change Continuous (testLeg (q t).val i k)
      generalize (q t).val = z
      rcases z with ⟨z, a, b, c, d, e⟩
      unfold testLeg
      unfold leg
      fun_prop
    exact ⟨cx.continuousOn, cy t, h.fy.comp_continuousOn
      (continuousOn_const.prodMk (cx.continuousOn.prodMk (cy t)))⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical
