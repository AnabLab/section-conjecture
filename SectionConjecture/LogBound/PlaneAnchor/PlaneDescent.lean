import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PointedModel

/-!
# The plane configuration over the node field and its descent to a chart

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721): the spread.
This is the half of I.2 that produces the `PlaneSpread` consumed by `PlaneSpread.incidence`.

* `PlaneSpread.of_field` (field level). Over the finite extension `E` of the function field `K` in
  which every node splits, the joined plane curve of the pointed model is a `PlaneSpread E ε`
  with `ε` the inclusion of `E` in `ℂ`. Its plane image is the plane model of one homogeneous
  form, the equation of the curve times the equation `y` of the joining line, in the coordinates
  `![y, z, x]` of `PlaneEquation`. The nodes have the coordinates `![ordinate, 1, abscissa]` of
  `Nodes.coords_rep`. The curve is the base change of the model curve, compatibly with the two
  marked points and with the map into the abelian variety.
* `PlaneSpread.descend` (spreading out). A configuration over a field with an injective complex
  point is defined over every ring `R'` that reads a finite set of its elements through an
  injective complex point, after inverting one function. It has the same complex fibre, the same
  marked points and the same map into the abelian variety, the plane model of the descended form,
  and node coordinates over `R` with the inverted function as common denominator.

In the application `K` is the function field of the scalar open (route (c) of piece IV). `R` is
the ring of IV's cover chart, read at its generic mark. `R'` is its localization at the descended
denominator, a Hall given by `Pass.inlet_mark`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence PlaneEquation

/-- The labels of a configuration moved along equivalences of the self-node and attachment
labels. -/
def labelMap {o a o' a' : Type} (eo : o ≃ o') (ea : a ≃ a') :
    ((o ⊕ a) ⊕ Unit) ⊕ Unit → ((o' ⊕ a') ⊕ Unit) ⊕ Unit :=
  Sum.map (Sum.map (Sum.map eo ea) id) id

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
equation is the homogenization of the chart equations (`ModelImage`) times `y`. Trperiod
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

/-- **Descent of the plane configuration** (step I.2, spreading out). Let `S` be a configuration
over a field `E` with an injective complex point `ε`, with:
* a map `j` of its curve into the base change of `Y` over the subfield `E₀`;
* its plane image the plane model of the form `a₀`;
* node coordinates `ν₀`.

Then there is a finite set `F ⊆ E` with the following property. Let `R` be a domain over `E₀` with
an injective complex point `x` that agrees with `ε` on `E₀` and reads every element of `F` as a
fraction. Then there is `δ` with `x δ ≠ 0` such that every `R'` under `R` that inverts `δ`, with an
injective complex point `x'` extending `x`, carries a configuration `S'` with:
* the same labels;
* the descended map `j'`;
* the plane model of the descended form `a'`;
* node coordinates `ν` over `R` with common denominator `δ`;
* one complex curve `D` (and `DY` for `Y`) that is the fibre of both `S'.C` at `x'` and `S.C` at
  `ε`, compatibly with `P`, `Q` and the two maps into `Y`.

Proof: the configuration is of finite presentation over `E`. It descends with all its maps and
sections to a finitely generated `E₀`-subalgebra `B` of `E` (the tower `RingTower.fg`,
`spread_obj_from`, `Unif.spread_hom`, as in `spread_pointed_curve`), together with smoothness,
projectivity and the equalities. `F` generates `B`, and `x⁻¹ ∘ ε` maps `B` into `R[1/δ]`, which
is well defined since `x` is injective. The fibres of the base changes at `x'` and `ε` are both
the fibre of the configuration over `B` at `ε|_B`, so the fibre tests and the connectedness
carry over. Trperiod 1098–1102 and 1145–1155 (generically, then a shrink), trmark 95–107. -/
theorem PlaneSpread.descend {E₀ E : Type} [Field E₀] [Field E] [Algebra E₀ E] {ε : E →+* ℂ}
    (S : PlaneSpread E ε) (Y : SchFT E₀) (j : S.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ E)))
    {d : ℕ} (a₀ : Terms d → E) (m₀ : S.Z ≅ (model a₀).sft)
    (ν₀ : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → Fin 3 → E)
    (hν₀ : ∀ e w, PSpace.Rep ((model a₀).incl ((m₀.hom.an (Sp.pt ε))
      (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w))) (ε ∘ ν₀ e)) :
    ∃ F : Finset E, ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra E₀ R] (x : R →+* ℂ),
      Function.Injective x → (∀ c : E₀, x (algebraMap E₀ R c) = ε (algebraMap E₀ E c)) →
      (∀ f ∈ F, ∃ u δ : R, x δ ≠ 0 ∧ x u = ε f * x δ) →
      ∃ δ : R, x δ ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra E₀ R'] (g : R →ₐ[E₀] R')
        (x' : R' →+* ℂ), x'.comp g.toRingHom = x → IsUnit (g δ) → Function.Injective x' →
        ∃ (S' : PlaneSpread R' x') (eo : S'.o ≃ S.o) (ea : S'.a ≃ S.a)
          (j' : S'.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ R')))
          (a' : Terms d → R') (m' : S'.Z ≅ (model a').sft)
          (ν : ((S'.o ⊕ S'.a) ⊕ Unit) ⊕ Unit → Fin 3 → R)
          (D DY : SchFT ℂ) (cD : SFT.Cart (Sp.map x') D S'.C) (bD : SFT.Cart (Sp.map ε) D S.C)
          (cY : SFT.Cart (Sp.map x') DY (Y.baseChange (Sp.map (algebraMap E₀ R'))))
          (bY : SFT.Cart (Sp.map ε) DY (Y.baseChange (Sp.map (algebraMap E₀ E))))
          (k : D ⟶ DY) (PD QD : SFT.base (Sp ℂ) ⟶ D),
          cD.Comm cY k j' ∧ bD.Comm bY k j ∧
          (SFT.Cart.base _).Comm cD PD S'.P ∧ (SFT.Cart.base _).Comm bD PD S.P ∧
          (SFT.Cart.base _).Comm cD QD S'.Q ∧ (SFT.Cart.base _).Comm bD QD S.Q ∧
          (∀ i, x' (a' i) = ε (a₀ i)) ∧
          (∀ e i, x (ν e i) = ε (ν₀ (labelMap eo ea e) i) * x δ) ∧
          ∀ (t : (Sp R').pt ℂ) e w, PSpace.Rep ((model a').incl ((m'.hom.an t)
            (planeNode S'.φ S'.ℓ S'.r S'.b S'.k S'.Q S'.P S'.jQ S'.jP e w)))
            (fun i => t.toRingHom (g (ν e i))) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative
