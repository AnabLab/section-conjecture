import SectionConjecture.LogBound.MarkedCharts.Coords
import Mathlib.RingTheory.Etale.Field

/-!
# Points of the chart over algebraic coordinates are algebraic

trmark l.122–125: the centres `q_a`, `q_b` of the two calculations at a receiver "are algebraic".
The common centre is the nearby lift of the arc centre: the evaluation of the Taylor expansion at
`q_a` at a small `p`-adic displacement, a ring map `S.A →+* ℂ_[p]`. Its étale coordinates are
algebraic. This file shows that every ring map from the chart to a field `W ⊇ qbar` whose
étale coordinates are algebraic takes only algebraic values. So it comes from a point
`S.A →+* qbar` (`exists_algebraic`).

Proof: base-change the chart along the algebraic point of the coordinates. The result is étale
of finite type over `qbar`, hence finite-dimensional (`FormallyUnramified.finite_of_free`), so its
elements are integral over `qbar`. Their images in `W` are roots of split polynomials.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

noncomputable section

open OAI.NumberTheory.Transcendence
open MarkedCharts Polynomial
open scoped TensorProduct

variable {S : Bottom} (U : Coords S) {W : Type*} [Field W]

/-- Base change to an algebraic point of an étale algebra gives a finite
algebra over the algebraic closure. In particular all values lie in that closure. -/
theorem mem_range_of_etale {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra.Etale R T] (σ : qbar →+* W) (x : T →+* W) (pt : R →+* qbar)
    (hxp : x.comp (algebraMap R T) = σ.comp pt) (a : T) : x a ∈ σ.range := by
  let _ : Algebra R qbar := pt.toAlgebra
  let _ : Algebra R W := (σ.comp pt).toAlgebra
  let f : qbar →ₐ[R] W := { σ with commutes' := fun _ => rfl }
  let g : T →ₐ[R] W := { x with commutes' := fun r => RingHom.congr_fun hxp r }
  let φ : qbar ⊗[R] T →ₐ[R] W := Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _
  have hφ : ∀ l : qbar, φ (algebraMap qbar (qbar ⊗[R] T) l) = σ l := fun l => by
    change φ (l ⊗ₜ 1) = σ l
    simp [φ, f]
  have : Module.Finite qbar (qbar ⊗[R] T) :=
    Algebra.FormallyUnramified.finite_of_free qbar (qbar ⊗[R] T)
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := qbar) ((1 : qbar) ⊗ₜ[R] a)
  have hroot : eval₂ σ (x a) p = 0 := by
    have h := congrArg φ hp
    rw [map_zero] at h
    have h' := Polynomial.hom_eval₂ p (algebraMap qbar (qbar ⊗[R] T))
      (φ : qbar ⊗[R] T →+* W) ((1 : qbar) ⊗ₜ[R] a)
    have hc : (φ : qbar ⊗[R] T →+* W).comp (algebraMap qbar (qbar ⊗[R] T)) = σ :=
      RingHom.ext hφ
    have ha : φ ((1 : qbar) ⊗ₜ[R] a) = x a := by simp [φ, f, g]
    rw [hc, RingHom.coe_coe, ha] at h'
    rw [← h']
    exact h
  exact (IsAlgClosed.splits p).mem_range_of_isRoot hpm.ne_zero
    (by rw [IsRoot, eval_map]; exact hroot)

/-- Descend the entire point through the embedding. -/
theorem exists_of_mem_range {T : Type} [CommRing T]
    (σ : qbar →+* W) (x : T →+* W) (h : ∀ a, x a ∈ σ.range) :
    ∃ q : T →+* qbar, σ.comp q = x := by
  choose q hq using h
  refine ⟨{ toFun := q
            map_one' := σ.injective (by rw [hq, map_one, map_one])
            map_mul' := fun a b => σ.injective (by rw [hq, map_mul, map_mul, hq, hq])
            map_zero' := σ.injective (by rw [hq, map_zero, map_zero])
            map_add' := fun a b => σ.injective (by rw [hq, map_add, map_add, hq, hq]) }, ?_⟩
  exact RingHom.ext hq

/-- **A point of the chart over algebraic coordinates takes algebraic values.** -/
theorem mem_range_of_coords (σ : qbar →+* W) (x : S.A →+* W) (c : U.V → qbar)
    (hx : ∀ i, x (U.u i) = σ (c i)) (a : S.A) : x a ∈ σ.range := by
  let R := MvPolynomial U.V ℚ
  let _ : Algebra R S.A := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale R S.A := U.etale
  let pt : R →+* qbar := (MvPolynomial.aeval (R := ℚ) c).toRingHom
  have hxp : x.comp (algebraMap R S.A) = σ.comp pt := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_rat ((x.comp (algebraMap R S.A)).comp
        MvPolynomial.C) ((σ.comp pt).comp MvPolynomial.C)) r
    · change x (MvPolynomial.aeval U.u (MvPolynomial.X i)) =
        σ (MvPolynomial.aeval c (MvPolynomial.X i))
      simp [hx i]
  exact mem_range_of_etale σ x pt hxp a

/-- **A point of the chart over algebraic coordinates is algebraic**: it is the image of a point
`S.A →+* qbar`. -/
theorem exists_algebraic (σ : qbar →+* W) (x : S.A →+* W) (c : U.V → qbar)
    (hx : ∀ i, x (U.u i) = σ (c i)) : ∃ q : S.A →+* qbar, σ.comp q = x := by
  exact exists_of_mem_range σ x (mem_range_of_coords U σ x c hx)

end

end SectionConjecture.LogBound.PadicMatch
