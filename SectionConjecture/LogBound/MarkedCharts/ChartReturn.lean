import SectionConjecture.LogBound.MarkedCharts.ChartHall
import SectionConjecture.LogBound.MarkedCharts.ReturnLift

/-!
# Extension from the rational chart through a prescribed point

For #2098 and #3672, doubt 1. The parameter space will be the
closed ball of an ordered pair. Scalars are fixed by the starting
point even when other values at the endpoint are transcendental.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.RationalChart

open OAI.NumberTheory.Transcendence
open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {k E T : Type} [Field k] [CharZero k] [CommRing E]
  [TopologicalSpace T] [PreconnectedSpace T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E}

/-- `trmark.tex` lines 95–109 and 155–220, `trwindow.tex` lines 92–116.
Extend continuous chart evaluations through the given point, keeping its
embedding of the ground field. The endpoint is determined by these two
restrictions even when it cannot be obtained by conjugating the start. -/
theorem extend_family (A : RationalChart f) (q : T → A.R →+* ℂ)
    (cont : ∀ a, Continuous fun t => q t a) (t₀ : T) (x₀ : E →+* ℂ)
    (start : x₀.comp A.incl = q t₀) :
    ∃ x : T → E →+* ℂ, x t₀ = x₀ ∧
      (∀ t, (x t).comp A.incl = q t) ∧
      (∀ t a, x t (f (MvPolynomial.C a)) = x₀ (f (MvPolynomial.C a))) ∧
      (∀ b, Continuous fun t => x t b) ∧
      ∀ t (y : E →+* ℂ), y.comp A.incl = q t →
        (∀ a, y (f (MvPolynomial.C a)) = x₀ (f (MvPolynomial.C a))) → y = x t := by
  let := A.param
  let : Algebra A.F A.R :=
    ((algebraMap (MvPolynomial (Fin g) A.F) A.R).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower A.F (MvPolynomial (Fin g) A.F) A.R := .of_algebraMap_eq fun _ => rfl
  let : Algebra (MvPolynomial (Fin g) k) E := f.toAlgebra
  obtain ⟨e, he⟩ := A.baseChange
  -- Cancel the polynomial base change to extend just the scalar field.
  let p := Algebra.IsPushout.cancelBaseChangeAlg A.F k (MvPolynomial (Fin g) A.F)
    (MvPolynomial (Fin g) k) A.R
  let φ : k ⊗[A.F] A.R ≃+* E := p.symm.toRingEquiv.trans e.toRingEquiv
  have hφ (s : k) (a : A.R) : φ (s ⊗ₜ a) = f (MvPolynomial.C s) * A.incl a := by
    change e (p.symm (s ⊗ₜ a)) = _
    rw [Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul, he]
    rfl
  let σ := x₀.comp (f.comp MvPolynomial.C)
  have := A.finite
  have field (t : T) (b : A.F) : q t (algebraMap A.F A.R b) = σ b := by
    have h := constant_field (fun u => (q u).comp (algebraMap A.F A.R))
      (fun a => cont _) t t₀
    have hb := A.incl_algebraMap (MvPolynomial.C b)
    rw [MvPolynomial.map_C] at hb
    exact (RingHom.congr_fun h b).trans
      ((RingHom.congr_fun start.symm _).trans (congrArg x₀ hb))
  let u : T → Sol (σ.comp (algebraMap A.F k)) A.R := fun t => ⟨q t, field t⟩
  let v : T → Sol σ (k ⊗[A.F] A.R) := fun t => Sol.tensorHomeomorph.symm (u t)
  have cv : Continuous v :=
    Sol.tensorHomeomorph.symm.continuous.comp ((Sol.continuous_iff u).mpr cont)
  let x := fun t => (v t).toRingHom.comp φ.symm.toRingHom
  have vals (t : T) (s : k) (a : A.R) :
      x t (f (MvPolynomial.C s) * A.incl a) = σ s * q t a := by
    rw [← hφ]
    change v t (φ.symm (φ (s ⊗ₜ a))) = _
    rw [φ.symm_apply_apply]
    exact Sol.extendTensor_tmul (u t) s a
  have uniq (t : T) (y : E →+* ℂ) (hy : y.comp A.incl = q t)
      (hs : ∀ s, y (f (MvPolynomial.C s)) = σ s) : y = x t := by
    apply RingHom.ext
    intro b
    obtain ⟨w, rfl⟩ := φ.surjective b
    induction w with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul s a =>
      rw [hφ, vals, map_mul, hs, ← hy]
      rfl
  refine ⟨x, (uniq t₀ x₀ start (fun _ => rfl)).symm, ?_, ?_, ?_, uniq⟩
  · intro t
    exact RingHom.ext fun a => by simpa using vals t 1 a
  · intro t a
    simpa [σ] using vals t a 1
  · intro b
    exact (Sol.continuous_iff v).mp cv (φ.symm b)

end SectionConjecture.LogBound.MarkedCharts.RationalChart
