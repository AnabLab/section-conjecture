import SectionConjecture.LogBound.PlaneAnchor.FibrePatch
import SectionConjecture.LogBound.PlaneAnchor.JoinedPrimitive
import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.SignedPull

/-!
# Specializing a relation in the incidence cone

The affine primitive is a regular function on the indicated complex fibre.
Its boundary values are retained on the original signed source. The
joining line then has one prescribed value, including at the tree edge.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Module PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo
open PeriodBounds.FlagInterpolation LimitWeight Adjoint

variable {J : Hall} {I : IncidenceSpread J}
  {o a B : Type} [Fintype o] [Fintype a] [Fintype B]
  [DecidableEq o] [DecidableEq a] [DecidableEq B]
  {Y : I.Face o a B} (U : AffinePart Y) (s : J.Mark)

namespace AffinePart

/-- Work on the entire inverse image of the finite plane at s. -/
abbrev patch : SchFT ℂ := U.V.baseChange (Sp.map (J.eval s))

abbrev sections := Γ((U.patch s).X, ⊤)

abbrev ring : Algebra ℂ (U.sections s) := (Sp.adj (U.patch s).π).toAlgebra

/-- The polynomial map on the normalized component only. -/
def coords : letI := U.ring s
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] U.sections s :=
  letI := U.ring s
  let τ := (SFT.cart U.V (Sp.map (J.eval s))).hom.appTop.hom
  aeval ![τ U.x, τ U.y]

/-- Read a section at an original point of the affine open. -/
def value (u : U.sections s) (x : U.V.pt (J.seat (J.loc s))) : ℂ :=
  let τ := SFT.cart U.V (Sp.map (J.eval s))
  let e := τ.ptEquiv' (s := Sp.pt (RingHom.id ℂ)) (t := J.seat (J.loc s))
    (by change _ = Sp.pt (J.eval s); rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  (e.symm x).val.evalΓ u

/-- The zero boundary in the affine cone. The value on the joining line
is fixed by P, even when there are no other attachments. -/
def Boundary (u : U.sections s) (c : ℂ) : Prop :=
  let read := U.value s u
  (∀ w, read ((U.r true).an _ w) = read ((U.r false).an _ w)) ∧
  (∀ w, read (U.b.an _ w) = c) ∧
  (∀ w, read (U.Q.an _ w) = c) ∧
  (∀ w, read (U.P.an _ w) = c)

end AffinePart

variable {κ : Type} [Fintype κ] (Z : Numerators Y κ)

/-- Specialize a linear combination of affine representatives in the column order. -/
def combineAt (v : κ → ℂ) (P : κ → MvPolynomial (Fin 2) J.A) :=
  ∑ k, v k • MvPolynomial.map (J.eval s) (P k)

variable {U s Z} {M : I.Marked} {T : Matrix M.c κ J.A}

/-- On every signed row, equality of functions gives equality at the
specified points. Precompose with the base changes of the two left
inclusions and the last right inclusion of the source. Use U.signed
and naturality of pull on degree-zero forms. Read at the point
specified by the cartesian equivalence in AffinePart.value. Set c
to the value at P. Every map to the base point has the same point
value, in particular k followed by t. -/
theorem AffinePart.boundary_of_rows (U : AffinePart Y) (s : J.Mark)
    (u : U.sections s) (h : SignedForms.ZeroRows (U.fibreRows s) u) :
    ∃ c, U.Boundary s u c := by
  sorry

open LogFam

omit [DecidableEq o] [DecidableEq a] [DecidableEq B] in
/-- Keep the pull on the signed cone on the left of the representing equality. -/
private lemma AffinePart.has_value {P Q : MvPolynomial (Fin 2) J.A}
    {z : (Cell.cone I.cone).HN 1} (hz : U.Represents P Q z) :
    SignedForms.HasValue U.g (SignedForms.oneForm U.V U.x U.y P Q)
      (pullN 1 (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq) z) :=
  hz

omit [DecidableEq o] [DecidableEq a] [DecidableEq B] in
private lemma AffinePart.vanishes_at {P Q : MvPolynomial (Fin 2) ℂ}
    (hz : SignedForms.HasValue (U.fibreRows s)
      (SignedForms.oneForm (U.patch s)
        ((U.V.cart (Sp.map (J.eval s))).hom.appTop.hom U.x)
        ((U.V.cart (Sp.map (J.eval s))).hom.appTop.hom U.y) P Q) 0) :
    letI := U.ring s
    let π := U.coords s
    let D := rd (Sp.adj (U.patch s).π)
    SignedForms.Vanishes (U.fibreRows s) (π P • D.dx₁ (π (X 0)) + π Q • D.dx₁ (π (X 1))) := by
  let := U.ring s
  let τ := (U.V.cart (Sp.map (J.eval s))).hom.appTop.hom
  dsimp only
  have hx : U.coords s (X 0) = τ U.x := by rw [AffinePart.coords, aeval_X]; rfl
  have hy : U.coords s (X 1) = τ U.y := by rw [AffinePart.coords, aeval_X]; rfl
  have ev (p : MvPolynomial (Fin 2) ℂ) :
      U.coords s p = planeEval (U.patch s) (τ U.x) (τ U.y) p := rfl
  rw [hx, hy, ev, ev]
  exact ⟨hz.1, hz.2.symm⟩

/-- The specialized relation on the original cone, before exactness.
Use along the cone the base change of the signed source and the
cartesian square for V. The pullback of each column has the indicated
form and zero source component by pull_cone and NΓbase_toNΓ. Sum in
the complex of cycles. The semilinear map from the proper cone
sends the basis combination to zero by hv. No independence of the
specialized basis is needed. -/
theorem Realizes.zero_rows [Geo.Comparison] (h : Realizes M U Z T)
    (v : κ → ℂ) (hv : (T.map (J.eval s)) *ᵥ v = 0) :
    letI := U.ring s
    let π := U.coords s
    let D := rd (Sp.adj (U.patch s).π)
    SignedForms.Vanishes (U.fibreRows s)
      (π (combineAt s v Z.P) • D.dx₁ (π (X 0)) +
        π (combineAt s v Z.Q) • D.dx₁ (π (X 1))) := by
  let c := U.V.cart (Sp.map (J.eval s))
  let l := (labels I).bc (Sp.map (J.eval s))
  have comm : l.Comm (Along.singleCart c) (U.fibreRows s) U.g :=
    (Along.isCart_singleCart c).lcomp_vertLift _
  let ρ := pullN 1 (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq)
  exact AffinePart.vanishes_at (U := U) (s := s)
    (P := combineAt s v Z.P) (Q := combineAt s v Z.Q)
    (SignedForms.relation U.g (J.eval s) comm M.D ρ (x := U.x) (y := U.y)
      (P := Z.P) (Q := Z.Q) (fun k => AffinePart.has_value (h.rep k)) hv)


/-- Specialize at s, retaining the boundary cochain. Pull each affine
representative into the same fibre of the cone, using pull_square for Ninto.
The source is affine there by the discrete labels. Injectivity of the affine
comparison makes the sum a coboundary already in the complex of sections.
In degree zero its preimage is a single regular function. Read the two
components with eCone, then the three signed rows with U.signed. Convert the
ring differential to the ordinary Kähler differential via the trivial log
structure. -/
theorem Realizes.primitive [Geo.Comparison] (h : Realizes M U Z T)
    (v : κ → ℂ) (hv : (T.map (J.eval s)) *ᵥ v = 0) :
    letI := U.ring s
    let π := U.coords s
    ∃ (u : U.sections s) (c : ℂ), U.Boundary s u c ∧
      KaehlerDifferential.D ℂ (U.sections s) u =
        π (combineAt s v Z.P) • KaehlerDifferential.D ℂ _ (π (X 0)) +
        π (combineAt s v Z.Q) • KaehlerDifferential.D ℂ _ (π (X 1)) := by
  let := U.ring s
  let π := U.coords s
  have := U.aff
  have : IsAffine (U.patch s).X := IsAffine.of_isPullback (U.V.cart (Sp.map (J.eval s))).pb
  have deg : ∀ i, ((labels I).bch (Sp.map (J.eval s))).deg i = 0 := by
    rintro ((i | i) | i) <;> rfl
  obtain ⟨u, rows, du⟩ := SignedForms.exact_on_cone (U.fibreRows s) deg
    (labels_affine I s) _ (h.zero_rows v hv)
  obtain ⟨c, hc⟩ := U.boundary_of_rows s u rows
  exact ⟨u, c, hc, SignedForms.kaehler (Sp.adj (U.patch s).π) u
    (π (combineAt s v Z.P)) (π (combineAt s v Z.Q)) (π (X 0)) (π (X 1)) du⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Module PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo
open IncidenceSpread PeriodBounds.FlagInterpolation LimitWeight Adjoint

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (U : AffinePart (r.face e)) (s : J.Mark)

/-- The image of the joining component is the prescribed line on every
complex fibre. Use the two cartesian squares in r.links. Over the original
base the image is closed by properness and contains the generic line, so
it contains its closure. Conversely the equation of the line vanishes
on the generic fibre by onLine, hence everywhere by smoothness and flatness. -/
theorem joining_image (z : Fin 2 → ℂ) :
    (∃ w, PSpace.Rep ((r.face e).view s ((r.I.l ≫ r.I.π).an _ w)) ![z 1, 1, z 0]) ↔
      z 1 = 0 := by
  sorry

set_option maxHeartbeats 400000 in
/-- The affine restriction of the projective map
to the plane is proper. Identify it with the affine fibre using chart and
cover on complex points, then use that an affine proper morphism is finite. -/
theorem finite_coords :
    letI := U.ring s
    (U.coords s).Finite := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  let := U.aff
  let := U.smooth
  let := U.opn
  let t := (r.z.comp (SFT.Cart.ofIso W.m)).cast (Category.comp_id _)
  have hα : (Sp.map (J.eval s)).pt (Sp.pt (RingHom.id ℂ)) = J.seat (J.loc s) := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
    rfl
  have eq (w : r.I.Z.pt (J.seat (J.loc s))) :
      (model W.a).j.pt (t.hom.pt w.val) = (r.face e).view s w := by
    dsimp only [t, SFT.Cart.cast_hom, SFT.Cart.comp_hom]
    rw [Scheme.pt.pt_comp]
    rfl
  exact finite_fibre_chart W.a t (r.I.c ≫ r.I.π) U.j U.x U.y hα
    ((r.face e).view s) eq (U.chart s) (U.cover s)

/-- Pass from labelled points to all points of the affine chart. Apply
hN, offNodes and onNodes, using hE to distinguish the two kinds of nodes,
Q and P. Image and branch comparisons follow via chart, cover and the
given description of the joining component. Dehomogenize r.nodal at s
for the two jet tests. -/
theorem joined_chart (fin : letI := U.ring s
      (U.coords s).Finite)
    (im : ∀ z : Fin 2 → ℂ,
      (∃ w, PSpace.Rep ((r.face e).view s ((r.I.l ≫ r.I.π).an _ w)) ![z 1, 1, z 0]) ↔
        z 1 = 0)
    (u : U.sections s) (c : ℂ) (hu : U.Boundary s u c) :
    letI := U.ring s
    let π := U.coords s
    _root_.IsReduced (U.sections s) ∧ JoinedChart ((r.face e).f s) π ∧
      (∀ v w : U.sections s →ₐ[ℂ] ℂ, (∀ i, v (π (X i)) = w (π (X i))) → v u = w u) ∧
      (∀ v : U.sections s →ₐ[ℂ] ℂ, v (π (X 1)) = 0 → v u = c) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
