import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import SectionConjecture.LogBound.AbelianPanel.RebaseBasis
import SectionConjecture.LogBound.AbelianPanel.Descent
import SectionConjecture.LogBound.AbelianPanel

/-!
# The section of the universal extension on the scalar open

For #2719 and #2721. The section consists of the point over the abelian
chart and the free vector coordinates. Its evaluation in the ambient
field is exactly the generic point used to define the logarithmic jets.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence MvPolynomial
open CategoryTheory AlgebraicGeometry

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open AV Vertical AbelianPanel AGp

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Universal G n}
    (U : ScalarOpen V.family)

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h

/-- The chart point before evaluating it in a field. -/
def openSection : V.family.B B₀ :=
  V.family.map ((IsScalarTower.toAlgHom k R₀ B₀).comp
    (IsScalarTower.toAlgHom k U.C.R R₀)) U.t.val +
    V.family.ι B₀ fun j => algebraMap R₀ B₀ (X j)

variable {E : Type} [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
  [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]

/-- Reading the section in the ambient field gives the very point used in the jets. -/
theorem openSection_generic (hh : U.h ≠ 0) (hf : Function.Injective (algebraMap R₀ E)) :
    ∃ h : (Vertical.base k B₀).map (U.toField hh hf) = Vertical.base k E,
      V.E.total.map (U.toField hh hf) h U.openSection = U.generic E := by
  let f : B₀ →ₐ[k] E := ⟨U.toField hh hf, fun a => by
    change U.toField hh hf (algebraMap k B₀ a) = algebraMap k E a
    rw [IsScalarTower.algebraMap_apply k R₀ B₀, U.toField_algebraMap,
      ← IsScalarTower.algebraMap_apply k R₀ E]⟩
  have h : f.comp (IsScalarTower.toAlgHom k R₀ B₀) = IsScalarTower.toAlgHom k R₀ E :=
    AlgHom.ext (U.toField_algebraMap hh hf)
  refine ⟨base_map f, ?_⟩
  change V.family.map f U.openSection = U.generic E
  rw [openSection, map_add, V.family.comp, ← AlgHom.comp_assoc, h, V.family.vector]
  unfold generic chartHom
  congr 2
  funext j
  exact U.toField_algebraMap hh hf _

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] [Algebra k ℂ]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
private theorem factor_model {K L : IntermediateField ℚ ℂ} (h : K ≤ L)
    (u : Sp k ⟶ Sp K) (hu : u.pt (Vertical.base k ℂ) = Vertical.base K ℂ)
    (j : L →+* k) (hj : (algebraMap k ℂ).comp j = algebraMap L ℂ) :
    u = Sp.map j ≫ Sp.map (IntermediateField.inclusion h).toRingHom := by
  rw [← Sp.map_comp, ← Sp.map_pre u]
  rw [← Sp.map_pre u, Sp.map_pt, Vertical.base, Sp.toRingHom_pt] at hu
  have he := congrArg Scheme.pt.toRingHom hu
  rw [Sp.toRingHom_pt, Vertical.base, Sp.toRingHom_pt] at he
  apply congrArg Sp.map
  ext a
  apply (algebraMap k ℂ).injective
  exact (RingHom.congr_fun he a).trans (RingHom.congr_fun hj (IntermediateField.inclusion h a)).symm

/-- A field bound and a list of chart functions chosen together before
the ordinary model is fixed. On every model retaining these data the
section has the prescribed lift to the original vector extension.

The model over a larger field `L` is the base change of one model `Y₂` over the field bound,
fixed before the list (trperiod 1145–1155, trmark 95–107): its cart from the model of `G`
factors through the base change cart to `Y₂`, and likewise for the vector extension. -/
theorem open_model :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
    ∃ (u₂ : Sp k ⟶ Sp K) (Y₂ : AGp (Sp K)) (E₂ : Y₂.VecExt) (a₂ : Cart u₂ (model G) Y₂)
      (b₂ : Cart u₂ V.E.total E₂.total),
      u₂.pt (Vertical.base k ℂ) = Vertical.base K ℂ ∧ Y₂.AbVar ∧ ∃ l : Finset B₀,
      ∀ (L : IntermediateField ℚ ℂ) (h : K ≤ L),
      ∀ {A : Type} [CommRing A] [Algebra L A] (j : L →+* k)
        (_hj : (algebraMap k ℂ).comp j = algebraMap L ℂ) (f : A →+* B₀),
        Function.Injective f → (∀ r ∈ l, r ∈ Set.range f) →
        ∀ hf : f.comp (algebraMap L A) = (algebraMap k B₀).comp j,
        ∃ (Y : AGp (Sp L)) (E : Y.VecExt)
          (a : Cart (Sp.map j) (model G) Y) (b : Cart (Sp.map j) V.E.total E.total)
          (z : E.total.pt (Vertical.base L A)),
          Y.AbVar ∧ E.Universal ∧ b.Comm a V.E.p E.p ∧
          E.total.map f (by rw [Vertical.base, Sp.pt_map, hf, Sp.map_pt,
            Vertical.base, Sp.toRingHom_pt]) z =
            b.pt rfl U.openSection ∧
          ∃ (c : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) Y Y₂)
            (cE : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) E.total E₂.total),
            a.alg.hom ≫ c.alg.hom = a₂.alg.hom ∧ b.alg.hom ≫ cE.alg.hom = b₂.alg.hom := by
  let := ExpTheory.assembled
  let := UVETheory.assembled
  obtain ⟨K, hK, modelK⟩ := extension_model V
  obtain ⟨u, Y, E, a, b, hu, hY, hE, comm⟩ := modelK K le_rfl
  obtain ⟨l, hl⟩ := rebase_retained b (s := Vertical.base k B₀) U.openSection
  refine ⟨K, hK, u, Y, E, a, b, hu, hY, l, ?_⟩
  intro L h A _ _ j hj f inj hit hf
  let i := Sp.map (IntermediateField.inclusion h).toRingHom
  have eq : u = Sp.map j ≫ i := factor_model h u hu j hj
  have ht : (Vertical.base L A).map f = (Sp.map j).pt (Vertical.base k B₀) := by
    rw [Vertical.base, Sp.pt_map, hf, Sp.map_pt, Vertical.base, Sp.toRingHom_pt]
  obtain ⟨z, hz⟩ := hl eq _ f inj ht hit
  refine ⟨Y.baseChange i, E.baseChange i, viaBase (a.cast eq), viaBase (b.cast eq), z,
    hY.baseChange i, hE.baseChange hY.semi i (Vertical.base L ℂ), ?_, hz, Y.cart i,
    E.total.cart i, congrArg (fun q => q.alg.hom) (viaBase_comp (a.cast eq)),
    congrArg (fun q => q.alg.hom) (viaBase_comp (b.cast eq))⟩
  apply viaBase_comm
  subst u
  exact comm

set_option maxHeartbeats 400000 in
/-- Retain the sampled Lie basis and the section on the same model.
Only finitely many extra constants are needed for the basis. -/
theorem open_model_basis {ι : Type} [Fintype ι] (D : Module.Basis ι k V.E.total.ratLie) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ l : Finset (Localization.Away U.h),
      ∀ (L : IntermediateField ℚ ℂ), K ≤ L →
      ∀ {A : Type} [CommRing A] [Algebra L A] (j : L →+* k)
        (_hj : (algebraMap k ℂ).comp j = algebraMap L ℂ) (f : A →+* (Localization.Away U.h)),
        Function.Injective f → (∀ r ∈ l, r ∈ Set.range f) →
        ∀ hf : f.comp (algebraMap L A) = (algebraMap k (Localization.Away U.h)).comp j,
        ∃ (Y : AGp (Sp L)) (E : Y.VecExt)
          (a : Cart (Sp.map j) (model G) Y) (b : Cart (Sp.map j) V.E.total E.total)
          (z : E.total.pt (Vertical.base L A)) (d : Module.Basis ι L E.total.ratLie),
          Y.AbVar ∧ E.Universal ∧ b.Comm a V.E.p E.p ∧ b.liftBasis d = D ∧
          E.total.map f (by rw [Vertical.base, Sp.pt_map, hf, Sp.map_pt,
            Vertical.base, Sp.toRingHom_pt]) z =
            b.pt rfl U.openSection := by
  let := ExpTheory.assembled
  let := UVETheory.assembled
  obtain ⟨K, hK, modelK⟩ := extension_model V
  obtain ⟨u, Y, E, a, b, hu, hY, hE, comm⟩ := modelK K le_rfl
  obtain ⟨l, hl⟩ := rebase_retained b (s := Vertical.base k (Localization.Away U.h)) U.openSection
  obtain ⟨K₁, hK₁, hsub, lift⟩ := rebase_basis_retained b D
  refine ⟨K₁, hK₁, l, ?_⟩
  intro L h A _ _ j hj f inj hit hf
  let i := Sp.map (IntermediateField.inclusion (hsub.trans h)).toRingHom
  have eq : u = Sp.map j ≫ i := factor_model (hsub.trans h) u hu j hj
  have ht : (Vertical.base L A).map f = (Sp.map j).pt (Vertical.base k (Localization.Away U.h)) := by
    rw [Vertical.base, Sp.pt_map, hf, Sp.map_pt, Vertical.base, Sp.toRingHom_pt]
  obtain ⟨z, hz⟩ := hl eq _ f inj ht hit
  obtain ⟨d, hd⟩ := lift L h j hj eq
  refine ⟨Y.baseChange i, E.baseChange i, viaBase (a.cast eq), viaBase (b.cast eq), z, d,
    hY.baseChange i, hE.baseChange hY.semi i (Vertical.base L ℂ), ?_, hd, hz⟩
  apply viaBase_comm
  subst u
  exact comm

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
end

/-!
# Evaluation of the chosen section on the abelian panel

For #2719 and #2721. The equality at the generic mark is the one
required by the comparison with the boundary row on the joint desk.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence MvPolynomial
open CategoryTheory AlgebraicGeometry AGp PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

open Vertical TorusCharts

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Universal G n}
    (U : ScalarOpen V.family)
    {E : Type} [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]
    [Algebra E ℂ] [Algebra k ℂ] [IsScalarTower k E ℂ]

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h

/-- Evaluate the descended section in the frame prescribed by the
Cartesian arrow. Only the evaluation of the mark on functions is needed. -/
theorem openSection_atMark {H : Hall} {Y : AGp (Sp H.E)}
    {u : Sp k ⟶ Sp H.E} (b : Cart u V.E.total Y)
    (e : u.pt (Vertical.base k ℂ) = base H)
    (f : H.A →+* B₀)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k B₀))
    (Z : Y.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : Y.map f h Z = b.pt rfl U.openSection)
    (hh : U.h ≠ 0) (hf : Function.Injective (algebraMap R₀ E))
    (s : H.Mark) (hs : H.eval s = ((algebraMap E ℂ).comp (U.toField hh hf)).comp f) :
    atMark Y Z s = b.pt e (V.E.total.map (algebraMap E ℂ)
      (by simp [Vertical.base, IsScalarTower.algebraMap_eq k E ℂ]) (U.generic E)) := by
  obtain ⟨he, hx⟩ := U.openSection_generic hh hf
  rw [← hx]
  erw [AGp.map_map, Cart.pt_map b rfl e _ _ (by
    rw [← h, Scheme.pt.map_map, ← hs, map_eval]), ← hz, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (G := Y) (h := map_eval s) hs) Z

end SectionConjecture.LogBound.AbelianPanel
