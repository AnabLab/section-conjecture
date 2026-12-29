import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.OpenLifts

/-!
# An open at infinity on the normalization

In the chart [y,1,x] the central plane has nodes. Use the chart
[r,t,1] only where the partial derivative in r is a unit. The
overlap therefore avoids all nodes. The signed incidences themselves
remain on the original affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo LogFam
open IncidenceSpread

namespace IncidenceSpread.AffinePart

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype o] [Fintype a] [Fintype B]
  {Y : I.Face o a B} (U : AffinePart Y)

/-- The representative used by `Represents`, in the original coordinates. -/
def differential (P Q : MvPolynomial (Fin 2) H.A) : (rd (Sp.adj U.V.π)).cdga.Piece 1 :=
  planeEval U.V U.x U.y P • (rd (Sp.adj U.V.π)).dx₁ U.x +
    planeEval U.V U.x U.y Q • (rd (Sp.adj U.V.π)).dx₁ U.y

/-- A second open of the same curve and its intersection with U.
No generator on the entire singular plane is required. -/
structure Infinity {d : ℕ} (c : Terms d → H.A) where
  V : SchFT H.A
  W : SchFT H.A
  j : V ⟶ I.C
  a : W ⟶ U.V
  b : W ⟶ V
  exc : IsOpenExcision U.j.hom j.hom
  pb : IsPullback a.hom b.hom U.j.hom j.hom
  [smooth : Smooth V.π]
  [smoothW : Smooth W.π]
  dim : ∀ x, V.π.rdim x = 1
  dimW : ∀ x, W.π.rdim x = 1
  t : Γ(V.X, ⊤)
  r : Γ(V.X, ⊤)
  first : planeEval U.V U.x U.y (dehom (form c)) = 0
  second : eval₂Hom (Sp.adj V.π) ![r, t, 1] (form c) = 0
  unit : IsUnit (eval₂Hom (Sp.adj V.π) ![r, t, 1] (pderiv 0 (form c)))
  xt : a.hom.appTop U.x * b.hom.appTop t = 1
  ty : b.hom.appTop t * a.hom.appTop U.y = b.hom.appTop r

attribute [instance] Infinity.smooth Infinity.smoothW

end IncidenceSpread.AffinePart

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (U : AffinePart (r.face e))

/-- Pull the second plane chart back through the given projection
and invert the r-partial there. The infinity clause of r.nodal
and monicity cover the complement of U by U.cover. Use U.chart
for the two ratio identities and the first equation. Test these
equalities at complex points of the smooth opens. The relative
dimension on the proper curve is constant since each nonempty
dimension locus is open and closed and surjects onto the connected
base by smoothness and properness. The distinguished fibre is
connected and U contains P. -/
theorem infinity_chart :
    Nonempty (U.Infinity (r.p.ψ ∘ W.a)) := by
  sorry

/-- On the overlap t is a unit. By homogeneity the y-partial is
therefore a unit there too. Use the plane relation to write P dx + Q dy
as its numerator times dx/F_y. The coefficient identity Z.eqn holds
over J.A by hall_ext applied to each coefficient. Apply low_transition
and high_transition to each summand using the same chosenSplits as
r.face. Sum their other-chart forms and primitives with weights Z.W.
For a low column, Z.adapted on the corresponding basis vector kills
all high weights at every mark, so their sum vanishes over J.A. -/
theorem infinity_forms {κ : Type} [Fintype κ] (Z : Numerators (r.face e) κ)
    (D : U.Infinity (r.p.ψ ∘ W.a)) :
    ∃ (v : κ → (rd (Sp.adj D.V.π)).cdga.Piece 1) (f : κ → Γ(D.W.X, ⊤)),
      (∀ k, Column.restrictForm D.a (U.differential (Z.P k) (Z.Q k)) -
        Column.restrictForm D.b (v k) = (rd (Sp.adj D.W.π)).dx₁ (f k)) ∧
      ∀ k ∈ Z.low, f k = 0 := by
  sorry

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
