import SectionConjecture.LogBound.PlaneAnchor.AdjointAnalytic
import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.PencilFaceAdjoints

/-!
# The same adjoints on two logarithmic charts

In C2.12–15 of trperiod, Lemma `lem:gen`, all charts use the free
coefficients at order two. Hence at time zero even the values of the
numerators away from the curve agree. At positive time read the original
columns over the star, using the given location.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

attribute [local instance] pencilNoetherian

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
  (u : L.Adjoints hd m)
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]

local notation "par" => (S × (Terms d → ℂ) × ℂ)

omit [Fintype n] in
/-- Use one function for all lifts, with the prescribed values on the
entire central fibre and on every marked punctured fibre. -/
theorem read_numerators (e : S → J.A →+* ℂ) (x : S)
    (he : ∀ r, AnalyticAt ℂ (fun y => e y r) x) :
    ∃ N : n → par × ℂ × ℂ → ℂ,
      (∀ i g w, AnalyticAt ℂ (N i) ((x, g, 0), w)) ∧
      (∀ i y g w, N i ((y, g, 0), w) =
        eval ![w.1, w.2] (L.centralColumn hd m u (e y) i)) ∧
      ∀ (t : par) (s : L.P.star.U.H.Mark),
        L.P.coords (L.P.star.U.H.loc s) = eval₂Hom (e t.1) (splice t.2.1 t.2.2) →
        ∀ i (w : ℂ × ℂ), N i (t, w) =
          eval₂ (L.P.star.U.H.eval s) ![w.1, w.2]
            (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u i)) := by
  choose f hf using fun i => analytic_column hd (u.e i)
  let c := localForm e (p ∘ a) b
  have unit (y : S) : IsUnit (infinityTest (e y ∘ p ∘ a)) := by
    rw [← map_infinityTest]
    exact L.face_infinity.map (e y)
  refine ⟨fun i t => f i (c t.1, t.2), ?_, ?_, ?_⟩
  · intro i g w
    have hc : AnalyticAt ℂ c (x, g, 0) :=
      (analyticAt_pi_iff (f := fun j t => c t j)).mpr fun j => localForm_analytic he j
    have ha : AnalyticAt ℂ (fun t : par × ℂ × ℂ => c t.1) ((x, g, 0), w) :=
      hc.comp_of_eq (f := Prod.fst) analyticAt_fst rfl
    refine (hf i _ (unit x) w).1.comp_of_eq (ha.prod analyticAt_snd) ?_
    exact Prod.ext localForm_face rfl
  · intro i y g w
    change f i (localForm e (p ∘ a) b (y, g, 0), w) = _
    rw [localForm_face, L.centralColumn_eq hd m u _ _ (unit y)]
    exact (hf i _ (unit y) w).2
  · intro t s hs i w
    let φ := L.P.star.U.H.eval s
    have eq : φ ∘ L.coeffsAt = c t := localForm_star L.P (p ∘ a) b _ hs
    have h := L.infinity_star.map φ
    rw [map_infinityTest, eq] at h
    rw [L.on_star, eval₂_eq_eval_map, frameColumn_natural hd _ L.infinity_star _ h φ
      (fun j => congrFun eq j)]
    exact (hf i _ h w).2

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
