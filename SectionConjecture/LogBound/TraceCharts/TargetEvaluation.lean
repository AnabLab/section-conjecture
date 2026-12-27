import SectionConjecture.LogBound.TraceCharts.ChartEvaluation
import SectionConjecture.LogBound.Extension.Geometric

/-!
# The evaluation on the geometric target

The instance of `ChartEvaluation` for the TorusCharts variety of the
H setup, `Projection.Geometry.target P`: the base change of the
arithmetic abelian variety `P.A` over `P.F` along `P.incl : P.F →+* k`
(`TorusSelection.Setup.centred_spread`).

* `targetCart`: its cartesian square over `P.A`, the pullback square
  of `Over.pullback`.
* `exists_extend`: a complex embedding of `k` extending the ground
  embedding of `P.F` (`IsAlgClosed.lift`, `k` is algebraic over `ℚ`).
* `targetEvaluation`: the `Evaluation` of a translated open on an
  origin chart of `target P` at the absolute point
  `(model P.A).exp (base P.F ℂ) (ℓ z)`, for the period basis of a box,
  at any extension `algebraMap k ℂ` of the ground embedding, whatever
  the embedding along which the open was translated.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open SAV CategoryTheory AlgebraicGeometry Limits OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G₀ : AbVar k} (P : Projector G₀ p)

/-- The cartesian square of the base change of `P.A` to `k`. -/
def targetCart : SFT.Cart (Sp.map P.incl) (model (target P)).alg (model P.A).alg where
  hom := pullback.fst P.A.sch.hom (ground P)
  pb := IsPullback.of_hasPullback P.A.sch.hom (ground P)

/-- A complex embedding of `k` extending a complex embedding of the
number field. -/
theorem exists_extend [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra P.F ℂ] :
    ∃ σ : k →+* ℂ, σ.comp P.incl = algebraMap P.F ℂ := by
  let : Algebra P.F k := P.incl.toAlgebra
  have : IsScalarTower ℚ P.F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) P.F
  let e := IsAlgClosed.lift (R := P.F) (S := k) (M := ℂ)
  exact ⟨e.toRingHom, RingHom.ext fun x => e.commutes x⟩

variable [Algebra P.F ℂ] [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model P.A).Lie (Vertical.base P.F ℂ))
  {n N : ℕ} {V : Vertical.Universal (target P) n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart (target P)} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  {σ : k →+* ℂ} (C : D.OnCover s z σ)

/-- **The evaluation (I2) on the geometric target**, at the absolute
point, for the period basis `Λ` of a box `c`. The two inputs on the
open `S` are that the point stays on the chart and that `C.P.d` does
not vanish there. -/
def targetEvaluation {c : PeriodBoxes.Coordinates P.A (2 * g)} {Λ : Trace.Basis g}
    (hΛ : ∀ x, c.point (project Λ x) = (model P.A).exp (Vertical.base P.F ℂ) (ℓ x))
    {S : Set (Space g)} (hS : IsOpen S)
    (hin : ∀ x ∈ S,
      (schemePt (pointAt hincl (targetCart P) ℓ x)).support ∈ O.emb.opensRange)
    (hd : ∀ x ∈ S, chartValue O (pointAt hincl (targetCart P) ℓ x) C.P.d ≠ 0) :
    Evaluation C Λ S :=
  evaluation hincl (targetCart P) ℓ C (exp_periodic ℓ hΛ) hS hin hd

end

end SectionConjecture.LogBound.TraceCharts
