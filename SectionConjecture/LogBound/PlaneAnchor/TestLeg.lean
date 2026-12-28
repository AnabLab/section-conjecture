import SectionConjecture.LogBound.PlaneAnchor.CombTests
import SectionConjecture.LogBound.PlaneAnchor.Comb
import SectionConjecture.LogBound.PlaneAnchor.DiscriminantGrowth
import SectionConjecture.LogBound.PlaneAnchor.PlaneModerate

/-!
# Estimates on the marked polygon in the original coordinates

The polynomial defining the branch locus uses the original coordinate.
Rotate a selected tooth back to that coordinate before applying the
discriminant estimate. The test may depend on an arbitrary parameter,
including restriction to the closing set of one word.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open scoped unitInterval

variable {X T : Type} {m d : ℕ} {c : ℝ} {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}

/-- One of the seven segments, in the original coordinate. -/
def testLeg (q : Data X m d) (i : Fin m) (k : Fin 7) (t : ℝ) : ℂ :=
  let (_, z, u, R, r, _) := q
  star u * leg R r (u * z i) k t

/-- The velocity on this segment. The return legs use its negative. -/
def testSpeed (q : Data X m d) (i : Fin m) (k : Fin 7) : ℂ :=
  let (_, z, u, R, r, _) := q
  star u * (vertex R r (u * z i) k.succ - vertex R r (u * z i) k.castSucc)

theorem test_leg_bounds (q : Data X m d) (h : tests m d c Δ F q)
    (i : Fin m) (k : Fin 7) :
    ‖testSpeed q i k‖ ≤ 4 * (q.2.2.2.1 + 2) ∧
    ∀ t : I, ‖testLeg q i k t‖ ≤ 2 * (q.2.2.2.1 + 2) ∧
      ∀ j, q.2.2.2.2.1 ≤ ‖testLeg q i k t - q.2.1 j‖ := by
  rcases q with ⟨x, z, u, R, r, y⟩
  obtain ⟨-, -, hu, -, hR, hz, -, hr, hr', sep, -⟩ := h
  obtain ⟨speed, bounds⟩ := legs hR hr hr' (fun j => u * z j)
    (fun j => by simpa [norm_mul, hu] using hz j) sep i k
  dsimp only [testSpeed, testLeg]
  refine ⟨by simpa [norm_mul, norm_star, hu] using speed, fun t => ?_⟩
  obtain ⟨size, dist⟩ := bounds t t.property
  refine ⟨by simpa [norm_mul, norm_star, hu] using size, fun j => ?_⟩
  have he : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu]
    norm_num
  simpa only [mul_sub, ← mul_assoc, he, one_mul, norm_mul, norm_star, hu]
    using (show r ≤ ‖star u * (leg R r (u * z i) k t - u * z j)‖ by
      simpa [norm_mul, norm_star, hu] using dist j)

/-- All bounds have one exponent over the entire family of labelled
tests, including every point of the closed segment. -/
theorem test_leg_growth (g : Growth T) (q : T → Data X m d)
    (test : ∀ t, tests m d c Δ F (q t)) (hc : 0 < c)
    (P : T → Polynomial ℂ)
    (eval : ∀ t a, (P t).eval a = Δ ((q t).1, a))
    (hd : ∀ t, (P t).natDegree = m) (hl : ∀ t, (P t).leadingCoeff ≠ 0)
    (coeff : ∀ j ≤ m, g.Bound (fun t => (P t).coeff j))
    (inv : g.Bound (fun t => (P t).leadingCoeff⁻¹))
    (diff : g.Bound (fun t =>
      (∏ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2},
        ((q t).2.1 ij.val.1 - (q t).2.1 ij.val.2))⁻¹))
    (i : Fin m) (k : Fin 7) :
    let l := alongMap g (Prod.fst : T × I → T)
    let x := fun t : T × I => testLeg (q t.1) i k t.2
    g.Bound (fun t => testSpeed (q t) i k) ∧ l.Bound x ∧
      (∀ t : T × I, Δ ((q t.1).1, x t) ≠ 0) ∧
      l.Bound (fun t : T × I => (Δ ((q t.1).1, x t))⁻¹) := by
  intro l x
  have pull (f : T → ℂ) (h : g.Bound f) : l.Bound (fun t => f t.1) := by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun t => hN t.1⟩
  let R (t : T × I) := (q t.1).2.2.2.1
  let r (t : T × I) := (q t.1).2.2.2.2.1
  let z (t : T × I) := (q t.1).2.1
  have zroot (t : T × I) (j) : (P t.1).IsRoot (z t j) := by
    rw [Polynomial.IsRoot, eval]
    exact ((test _).2.1 _).mpr ⟨j, rfl⟩
  have radius (t : T × I) : r t = 1 ∨
      ∃ i j, i ≠ j ∧ c * ‖z t i - z t j‖ ≤ 4 * r t := by
    obtain ⟨-, -, -, sep, -, -, -, -, -, -, h, -⟩ := test t.1
    rcases h with h | ⟨i, j, ne, e⟩
    · exact .inl h
    · exact .inr ⟨i, j, ne, (sep i j).trans e.ge⟩
  have bounds (t : T × I) := (test_leg_bounds _ (test t.1) i k).2 t.2
  obtain ⟨extent, -, pos, ne, cost⟩ := discriminant_growth l (fun t => P t.1) z
    (fun t => hd _) (fun t => hl _) (fun j hj => pull _ (coeff j hj)) (pull _ inv)
    zroot (fun t => (test t.1).1) (pull _ diff) hc R r
    (fun t => (test t.1).2.2.2.2.2.2.1) radius x (fun t => (bounds t).1)
    (fun t => (bounds t).2)
  refine ⟨?_, pos, fun t => (eval _ _).symm.trans_ne (ne t),
    cost.congr (fun t => congrArg Inv.inv (eval _ _))⟩
  have hR : g.Bound (fun t => R (t, 0)) := by
    obtain ⟨N, hN⟩ := extent
    exact ⟨N, fun t => hN (t, 0)⟩
  obtain ⟨N, hN⟩ := (Growth.const (g := g) (4 : ℝ)).mul (hR.add (Growth.const 2))
  exact ⟨N, fun t => (test_leg_bounds _ (test t) i k).1.trans
    ((Real.le_norm_self _).trans (hN t))⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb
