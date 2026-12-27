import Mathlib.RingTheory.Etale.Basic
import OAI.NumberTheory.Transcendence.AffineSol
import SectionConjecture.LogBound.TorusCharts.FullFibre

/-!
# The full affine cover after translation

Trmark 95–119. Pull back along the map from the principal origin
chart. Restriction on the fibre at zero is a bijection to the
original lifts. We keep every component of the tensor product.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

noncomputable section

open AV Vertical Vertical.Family Division TensorProduct

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
  {s : V.Normalized O} (P : U.Pullback s)
  (E : Type) [CommRing E] [Algebra (Localization.Away U.h) E]

/-- The coordinate ring of the whole pullback of the spread. -/
abbrev Cover :=
  letI := P.ψ.toRingHom.toAlgebra
  Localization.Away P.d ⊗[Localization.Away U.h] E

/-- Pull a regular function back from the spread. -/
def fromSpread : E →+* P.Cover E :=
  letI := P.ψ.toRingHom.toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- Commutation of the two maps on the target chart. -/
theorem fromSpread_apply (y : Localization.Away U.h) :
    P.fromSpread E (algebraMap (Localization.Away U.h) E y) =
      algebraMap (Localization.Away P.d) (P.Cover E) (P.ψ y) := by
  let := P.ψ.toRingHom.toAlgebra
  exact (Algebra.TensorProduct.algebraMap_apply' (A := Localization.Away P.d) (B := E) y).symm

/-- The pullback stays finite over the principal origin chart. -/
theorem finite [Module.Finite (Localization.Away U.h) E] :
    Module.Finite (Localization.Away P.d) (P.Cover E) := by
  let := P.ψ.toRingHom.toAlgebra
  infer_instance

/-- No extra condition on the translated section is needed for étaleness. -/
theorem etale [Algebra.Etale (Localization.Away U.h) E] :
    Algebra.Etale (Localization.Away P.d) (P.Cover E) := by
  let := P.ψ.toRingHom.toAlgebra
  infer_instance

/-- Evaluation at the original origin in the principal chart. -/
def zeroPoint : Localization.Away P.d →+* k :=
  (Fractions.lift P.d O.origin (isUnit_iff_ne_zero.mpr P.regular)).toRingHom

/-- The fibre is unchanged, with a canonical correspondence of
points that does not use a numbering of the sheets. -/
def fibreEquiv : Sol P.zeroPoint (P.Cover E) ≃ Sol U.centre.toRingHom E := by
  letI := P.ψ.toRingHom.toAlgebra
  have h : P.zeroPoint.comp (algebraMap (Localization.Away U.h) (Localization.Away P.d)) =
      U.centre.toRingHom := congrArg AlgHom.toRingHom P.centre
  exact Sol.tensorEquiv.trans ⟨fun x => x.ofEq h, fun x => x.ofEq h.symm,
    fun _ => rfl, fun _ => rfl⟩

/-- The correspondence preserves the value of each regular function. -/
theorem fibreEquiv_apply (x : Sol P.zeroPoint (P.Cover E)) (a : E) :
    P.fibreEquiv E x a = x (P.fromSpread E a) := rfl

/-- To turn a test at all compatible lifts into an actual unit on the
pullback, use its universal point over the tensor product itself. -/
theorem isUnit_fromSpread (a : E)
    (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : O.R →ₐ[k] A) (hx : IsUnit (x P.d))
      (b : E →+* A), (∀ y, b (algebraMap (Localization.Away U.h) E y) =
        Fractions.lift P.d x hx (P.ψ y)) → IsUnit (b a)) :
    IsUnit (P.fromSpread E a) := by
  let i := algebraMap (Localization.Away P.d) (P.Cover E)
  let := (i.comp (algebraMap k (Localization.Away P.d))).toAlgebra
  let f : Localization.Away P.d →ₐ[k] P.Cover E := ⟨i, fun _ => rfl⟩
  let x := f.comp (IsScalarTower.toAlgHom k O.R (Localization.Away P.d))
  have hx : IsUnit (x P.d) := (IsLocalization.Away.algebraMap_isUnit P.d).map f
  have hf : Fractions.lift P.d x hx = f :=
    IsLocalization.algHom_ext (Submonoid.powers P.d) (Fractions.lift_comp P.d x hx)
  refine h x hx (P.fromSpread E) fun y => ?_
  rw [hf]
  exact P.fromSpread_apply E y

end
end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
