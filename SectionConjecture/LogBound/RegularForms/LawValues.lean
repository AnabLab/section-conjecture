import SectionConjecture.LogBound.RegularForms.FirstOrder
import SectionConjecture.LogBound.FormalExtension.Centre

/-!
# Regularity through the addition formula

Trperiod 779–815. If each of two formal points has regular value
and derivative after restriction, the same holds for their sum and
for the vertical correction. Use the single principal open on
which both are defined.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open SAV AV Vertical Vertical.Family FormalExtension Division MvPowerSeries
open scoped TensorProduct

variable {k J T : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {f : O.R →ₐ[k] MvPowerSeries J k} {φ : MvPowerSeries T k →ₐ[k] MvPowerSeries J k} {i : T}
  {x y : O.R →ₐ[k] MvPowerSeries T k}

theorem both_mem (hx : ∀ a, x a ∈ firstOrder O.origin f φ i)
    (hy : ∀ a, y a ∈ firstOrder O.origin f φ i) (a : O.R ⊗[k] O.R) :
    both (O := O) x y a ∈ firstOrder O.origin f φ i := by
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
    rw [both, Algebra.TensorProduct.lift_tmul]
    exact mul_mem (hx a) (hy b)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem localized (hf : ∀ a, constantCoeff (f a) = O.origin a)
    (hx : ∀ a, x a ∈ firstOrder O.origin f φ i)
    (hy : ∀ a, y a ∈ firstOrder O.origin f φ i)
    {d : O.R ⊗[k] O.R} (h : IsUnit (both (O := O) x y d)) (a : Localization.Away d) :
    Fractions.lift d (both (O := O) x y) h a ∈ firstOrder O.origin f φ i := by
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj d a
  refine divide_firstOrder hf (pow_mem (both_mem hx hy d) n) (h.pow n) ?_
  have he := congrArg (Fractions.lift d (both (O := O) x y) h) hc
  rw [map_mul, map_pow, Fractions.lift_apply, Fractions.lift_apply, mul_comm] at he
  rw [he]
  exact both_mem hx hy c

end SectionConjecture.LogBound.RegularForms
