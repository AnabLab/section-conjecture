import SectionConjecture.LogBound.PlaneAnchor.JoinedPlane
import SectionConjecture.LogBound.PlaneAnchor.NodeImage
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

/-!
# The joined plane curve as the plane model of one form

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721). The chart
equation `X * H` of the joined curve (`JoinedPlane`, curve and joining line) is homogenized to a
form of degree `m + 1` in the coordinates `![y, z, x]` of `PlaneEquation`, with `z = 1` on the
chart of `H`. Its plane model `PlaneEquation.model` is the plane image of the curve and the line:
* on complex points it is the image of `Nodes.image` (`joinedForm_eval_eq_zero_iff`);
* the plane map of the curve and the line inclusion factor through it, over every extension of the
  ground field inside `ℂ` (`joinedForm_lift`).

Worker-4's smoothing (piece II) starts from the same model, with the line factor included.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory Polynomial PlaneEquation

variable {K : Type} [Field K]

/-- The coefficients of the homogenized joined equation: the coefficient of `y ^ t 0 z ^ t 1 x ^ t 2`
is the coefficient of `y ^ t 0 x ^ t 2` in `X * H`, where the outer variable of `H` is the ordinate
`y` and the inner one the abscissa `x`. -/
def joinedForm (H : K[X][X]) (d : ℕ) : Terms d → K :=
  fun t => ((X * H).coeff (t.val 0)).coeff (t.val 2)

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

local instance joinedModelFintype {F : Type} [Field F] {f : K →+* F} {C' : SchFT F}
    {b : SFT.Cart (Sp.map f) C' V} : Fintype (J.baseChange b).ι :=
  inferInstanceAs (Fintype J.ι)

/-- **The complex points of the joined model.** With the chart equations `H`, `G` of a projection
of degree `m` (`HasChartEquations`), a complex point of the plane lies on the plane model of the
homogenized joined equation if and only if it is the image of a point of the curve or of the
joining line.

Proof: on the chart `z = 1` the form dehomogenizes to `X * H`; at infinity (`z = 0`, `x = 1`)
`ChartDegrees.attach` identifies it with `X * G` at `z = 0`; the point `[1 : 0 : 0]` is not on
it since `X * H` is monic of degree `m + 1` in `y`. Then `Nodes.onPlane_iff`, with the curve
points of the chart `z = 1` (`image_chart`, `chart_iff`) for the overlap. C2.1–C2.4 of #2721. -/
theorem joinedForm_eval_eq_zero_iff [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V) (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n) {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (z : Nodes.Plane) {v : Fin 3 → ℂ} (hv : PSpace.Rep (PSpace.relPt z) v) :
    MvPolynomial.eval₂ σ v (form (joinedForm H (m + 1))) = 0 ↔
      z ∈ Set.range (Nodes.image (J.baseChange_plane_generates c d b hP)) := by
  sorry

/-- **The curve and the line factor through the joined model.** Over every extension `E ⊆ ℂ` of
the ground field, the plane map of the base-changed curve and the inclusion of the joining line
`y = 0` factor through the plane model of the homogenized joined equation.

Proof: the plane model is a closed subscheme of the plane and the curve and the line are reduced,
so it suffices that their points land in it (`SFT.exists_lift_of_reduced`); closed points are read
on complex points extending `E ⊆ ℂ`, where `joinedForm_eval_eq_zero_iff` applies, and the line
lies on it because the form has the factor `y`. C2.1–C2.4 of #2721. -/
theorem joinedForm_lift [Algebra K ℂ] [Smooth V.π] [IsProjective V.π]
    [IrreducibleSpace V.X] (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n) {m : ℕ} {H G : K[X][X]}
    (hc : ChartDegrees m H G)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (E : IntermediateField K ℂ) {C' : SchFT E}
    (a : SFT.Cart (Sp.map (algebraMap K E)) C' V) :
    ∃ (φ : C' ⟶ (model (algebraMap K E ∘ joinedForm H (m + 1))).sft)
      (ℓ : PSpace.rel (Fin 2) (Sp E) ⟶ (model (algebraMap K E ∘ joinedForm H (m + 1))).sft),
      φ ≫ PSpace.relLift _ (model (algebraMap K E ∘ joinedForm H (m + 1))).j =
          planeMap (J.baseChange_plane_generates c d a hP) ∧
        ℓ ≫ PSpace.relLift _ (model (algebraMap K E ∘ joinedForm H (m + 1))).j =
          PSpace.relEmb (Sp E) (Fin.succEmb 2) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
