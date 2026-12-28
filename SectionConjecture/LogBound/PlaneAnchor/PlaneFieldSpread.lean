import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PointedModel

/-!
# The plane configuration over the node field

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721), field level.
Over the finite extension `E` of the function field `K` in which every node splits, the joined
plane curve of the pointed model is a `PlaneSpread E ε`, with `ε` the inclusion of `E` in `ℂ`:
* its plane image is the plane model of one homogeneous form, the equation of the curve times
  the equation `y` of the joining line, in the coordinates `![y, z, x]` of `PlaneEquation`;
* the nodes have the coordinates `![ordinate, 1, abscissa]` of `Nodes.coords_rep`;
* the curve is the base change of the model curve, compatibly with the two marked points and with
  the map into the abelian variety.

`PlaneSpread.descend` (`PlaneDescent`) then spreads it out to a chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence PlaneEquation

/-- **The configuration over the node field** (step I.2, field level). Let `X` over the field `K`
be the base change of `Y` over the subfield `E₀`, smooth, projective and connected over `ℂ`,
with two distinct rational points `p`, `q`. Then there are the pointed model `M`, a finite
extension `E` of `K` inside `ℂ`, and the joined plane configuration `S` of `M` over `E`, with:
* the curve of `S` the base change of `M.C`, compatibly with `M.P`, `M.Q` and with `M.f` (through
  the base change of `Y`);
* the plane image of `S` the plane model of a form `a₀` of degree `d`, the equation of the plane
  curve times the line equation `y`;
* the node `e` represented by `ν₀ e`, whose middle coordinate is `1`.

Proof: `field_configuration` (#4873) gives `M`, the plane projection and the ordered lifts over `E`
(`NodeField.ordered_lifts`). The fibre tests are `PlaneNodes.over`, `PlaneNodes.off` and
`node_injective` read on `E`-points, and the coordinates come from `Nodes.coords_rep`. The plane
equation is the homogenization of the joined chart equation `X * H` of `JoinedPlane` (with
`X * G` on the reverse chart), and its complex points are those of `Nodes.onPlane_iff`. Trperiod
1098–1102, trmark 95–107; C2.1–C2.16 of #2721. -/
theorem PlaneSpread.of_field {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {E₀ : Type} [Field E₀] [Algebra E₀ K] (Y : SchFT E₀) (X : SchFT K)
    (bX : SFT.Cart (Sp.map (algebraMap E₀ K)) X Y) [Smooth X.π] [IsProjective X.π]
    (m : ℕ) (hm : ∀ x, X.π.rdim x = m) (hpos : 1 ≤ m) {p q : X.ratPt} (hne : p ≠ q)
    [PathConnectedSpace (X.pt (Sp.pt (algebraMap K ℂ)))] {n : ℕ} (hn : 7 ≤ n) :
    ∃ (M : PointedModel X p q n) (E : IntermediateField K ℂ) (_ : FiniteDimensional K E),
      letI : Algebra E₀ E := ((algebraMap K E).comp (algebraMap E₀ K)).toAlgebra
      ∃ (S : PlaneSpread E E.val.toRingHom)
        (cM : SFT.Cart (Sp.map (algebraMap K E)) S.C M.C)
        (cX : SFT.Cart (Sp.map (algebraMap K E)) (Y.baseChange (Sp.map (algebraMap E₀ E))) X)
        (j : S.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ E)))
        (d : ℕ) (a₀ : Terms d → E) (m₀ : S.Z ≅ (model a₀).sft)
        (ν₀ : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → Fin 3 → E),
        cM.Comm cX j M.f ∧
        (SFT.Cart.base _).Comm cM S.P (M.C.sectionEquiv M.P) ∧
        (SFT.Cart.base _).Comm cM S.Q (M.C.sectionEquiv M.Q) ∧
        (∀ e w, PSpace.Rep ((model a₀).incl ((m₀.hom.an (Sp.pt E.val.toRingHom))
          (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w)))
          (E.val.toRingHom ∘ ν₀ e)) ∧
        ∀ e, ν₀ e 1 = 1 := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative
