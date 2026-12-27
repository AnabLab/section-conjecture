import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import SectionConjecture.LogBound.TorusCharts.TranslatedCover

/-!
# The two full fibres of the translated cover

Trmark 119–160, trsync 112–131 and 179–186. The same indices must
read both the functions on the original spread and the markings on
the entire pullback. Keep the correspondence at each receiver separate
from the chosen pairing of the geometric representatives.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

noncomputable section

open AV Vertical Vertical.Family Division JointPlan.Centres

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
  {s : V.Normalized O} (P : U.Pullback s)
  (E : Type) [CommRing E] [Algebra (Localization.Away U.h) E]

/-- Pullback preserves freeness over the principal origin chart. -/
theorem free [Module.Free (Localization.Away U.h) E] :
    Module.Free (Localization.Away P.d) (P.Cover E) := by
  let := P.ψ.toRingHom.toAlgebra
  infer_instance

/-- All lifts at an arbitrary point of the principal chart, before and
after translation. No component of the tensor product is selected. -/
def fibreAt {L : Type} [Field L] (x : Localization.Away P.d →+* L) :
    Sol x (P.Cover E) ≃ Sol (x.comp P.ψ.toRingHom) E := by
  let := P.ψ.toRingHom.toAlgebra
  exact Sol.tensorEquiv

/-- Restricting a lift is evaluation of the pulled-back regular functions. -/
@[simp] theorem fibreAt_apply {L : Type} [Field L] (x : Localization.Away P.d →+* L)
    (q : Sol x (P.Cover E)) (a : E) :
    P.fibreAt E x q a = q (P.fromSpread E a) := rfl

/-- The nonempty fibre at the origin rules out the zero ring, even if the
translated cover splits. -/
theorem nontrivial_cover [IsAlgClosed k] [Nontrivial E]
    [Module.Free (Localization.Away U.h) E] [Module.Finite (Localization.Away U.h) E]
    [Algebra.Etale (Localization.Away U.h) E] : Nontrivial (P.Cover E) := by
  obtain ⟨x⟩ := LiftPairing.fibreNonempty (E := E) U.centre.toRingHom
  exact ((P.fibreEquiv E).symm x).toRingHom.domain_nontrivial

variable (b : ℕ → Localization.Away P.d →+* k)
  (e : ∀ i, Sol ((b i).comp P.ψ.toRingHom) E ≃ Sol U.centre.toRingHom E)

/-- On the pullback the common point varies, while the arc is centred at
the origin. Pair their full fibres using the specified pairing on the spread. -/
def pairAtOrigin : LiftPairing (S := Localization.Away P.d) (P.Cover E) k where
  common := b
  arc _ := P.zeroPoint
  pair i := ((P.fibreAt E (b i)).trans (e i)).trans (P.fibreEquiv E).symm

/-- The pairing commutes with the two restrictions to the original spread. -/
@[simp] theorem pairAtOrigin_restrict (i : ℕ) (x : Sol (b i) (P.Cover E)) :
    P.fibreEquiv E ((P.pairAtOrigin E b e).pair i x) = e i (P.fibreAt E (b i) x) :=
  (P.fibreEquiv E).apply_symm_apply _

/-- Both evaluations at the original place use the very same common
lift, even when the receiver permutes the sheets. -/
theorem pairAtOrigin_values {L : Type} [Field L] (v : k →+* L)
    (i : ℕ) (x : Sol (b i) (P.Cover E)) (a : E) :
    let y := P.fibreAt E (b i) x
    x.map v (P.fromSpread E a) = v (y a) ∧
      ((P.pairAtOrigin E b e).pair i x).map v (P.fromSpread E a) = v (e i y a) := by
  exact ⟨rfl, congrArg (fun z : Sol U.centre.toRingHom E => v (z a))
    (P.pairAtOrigin_restrict E b e i x)⟩

end
end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
