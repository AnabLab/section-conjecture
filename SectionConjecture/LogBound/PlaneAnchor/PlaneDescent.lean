import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

/-!
# The descent of the plane configuration to a chart

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721): the spread.
With `PlaneSpread.of_field` (`PlaneFieldSpread`), this is the half of I.2 that produces the
`PlaneSpread` consumed by `PlaneSpread.incidence`.

`PlaneSpread.descend`: a configuration over a field with an injective complex point is defined
over every ring `R'` that reads a finite set of its elements through an injective complex point,
after inverting one function. It has the same complex fibre, the same marked points and the same
map into the abelian variety, the plane model of the descended form, and node coordinates over
`R` with the inverted function as common denominator.

In the application the field is the node field over the function field of the scalar open
(route (c) of piece IV). `R` is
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
