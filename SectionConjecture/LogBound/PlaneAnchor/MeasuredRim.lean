import SectionConjecture.LogBound.PlaneAnchor.PencilTrials
import SectionConjecture.LogBound.PlaneAnchor.RimProjective
import SectionConjecture.LogBound.PlaneAnchor.RimSheet

/-!
# Measured periods of a loop in the neck

For trperiod, Lemma `lem:gen`, C2.13 of #2721, project the rim of the
sheet used for integration to the complete plane curve. Its winding
comparison with the given loop works simultaneously on all the marked
Betti classes, and hence on every measured adjoint column.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable [Current] {J : Hall} {d : ℕ} {ι K : Type} [Finite ι] [CommRing K]
    {Z : SchFT J.A} {p : K →+* J.A} {a : Terms d → K}
    {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
    (lat : m.Lattice) (u : L.Adjoints hd m) (t : L.P.star.U.H.Mark)
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Node.Chart S G} {F : Node.Pencil S G} {y : S × G × ℂ} {r : ℝ}
    {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ} {p₀ : S} {g : G} {u₀ v c τ : ℂ}
    {R : Node.Reading C p₀ g B u₀ v c}

set_option maxHeartbeats 400000 in
/-- C2.13 of #2721, trperiod, Lemma `lem:gen`. All adjoint periods of
a loop in the projective tube use the same integer winding. If the
winding vanishes then every entry of the rational row vanishes. -/
theorem measured_rim [Comparison] (D : R.Realization F y τ) (W : C.Window F y r)
    (hu : ‖u₀‖ ≤ r) (hv : ‖v‖ ≤ r)
    (he : ∀ z : ℂ × ℂ, F.equation (y, z) =
      eval₂ (L.P.star.U.H.eval t) ![z.1, z.2] (affineEquation L.coeffsAt))
    (hb : ∀ j (z : ℂ × ℂ), B j (y, z) =
      eval₂ (L.P.star.U.H.eval t) ![z.1, z.2]
        (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j)))
    (hdiff : ∀ z : F.fibre y, DifferentiableAt ℂ F.equation (y, z.val))
    (hu₀ : u₀ ≠ 0) {O : Set ((PSpace (Fin 3)).pt ℂ)}
    (aff : ∀ w ∈ O, PSpace.InChart w 1)
    (patches : ∀ w ∈ O, ∀ z : F.fibre y, PSpace.Rep w ![z.val.2, 1, z.val.1] →
      z.val ∈ C.patch F y u₀ v)
    {x : (model L.coeffsAt).sft.pt (Sp.pt (L.P.star.U.H.eval t))} (γ : Path x x)
    (inside : ∀ i, (model L.coeffsAt).incl (γ i) ∈ O) :
    ∃ k : ℤ, (k = 0 → ∀ l,
      loopValue γ (Cell.singleB _ ℚ 1 (model L.coeffsAt).sft (m.b t l)) = 0) ∧
      ∀ j, (∑ l, algebraMap ℚ ℂ
        (loopValue γ (Cell.singleB _ ℚ 1 (model L.coeffsAt).sft (m.b t l))) *
          (L.measured hd m lat u).matrix t l j) = (k : ℂ) * R.slope j y := by
  let P := L.measured hd m lat u
  obtain ⟨e, coords, slope⟩ := P.rim_sheet t (L.presentation hd m lat u)
    (fun j => MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j))
    (L.measured_A hd m lat u) D W hu hv he hb hdiff
  let k : C(F.fibre y, (model L.coeffsAt).sft.pt (Sp.pt (L.P.star.U.H.eval t))) :=
    (P.toFull t).comp ⟨e, e.continuous⟩
  have rep (w : F.fibre y) :
      PSpace.Rep ((model L.coeffsAt).incl (k w)) ![w.val.2, 1, w.val.1] := by
    let h : (patch L.coeffsAt 1).pt (Sp.pt (L.P.star.U.H.eval t)) :=
      (P.cart t).an (P.loops t).h (e w)
    have hx : h.val.evalΓ (ratio L.coeffsAt 1 2) = w.val.1 := congrArg Prod.fst (coords w)
    have hy : h.val.evalΓ (ratio L.coeffsAt 1 0) = w.val.2 := congrArg Prod.snd (coords w)
    have hr := patch_rep (a := L.coeffsAt) (σ := L.P.star.U.H.eval t) h
    rw [hx, hy] at hr
    exact hr
  obtain ⟨d', wind⟩ := rim_multiple k rep D.cylinder hu₀ D.negative he aff patches γ inside
  refine ⟨d', ?_, fun j => ?_⟩
  · intro h l
    rw [wind, h, zero_smul]
  have value : (∑ l, algebraMap ℚ ℂ (loopValue (D.cylinder.rimLoop.map k.continuous)
      (Cell.singleB _ ℚ 1 (model L.coeffsAt).sft (m.b t l))) *
        (L.measured hd m lat u).matrix t l j) = R.slope j y := slope j
  rw [← value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [wind, map_zsmul, zsmul_eq_mul, mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
