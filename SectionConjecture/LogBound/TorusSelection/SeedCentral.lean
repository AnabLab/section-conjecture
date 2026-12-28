import SectionConjecture.LogBound.TorusSelection.SeedProducer
import SectionConjecture.LogBound.GeneratingLine.OrderModel
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift

/-!
# The central comparison of the seed data

Doubt 13 (#3672), step 5 of `ordinary_seed_algebraic` (#3672 comment 8138153287), [M]
4880–4888: the comparison `SeedBase.Central` of the two bases of the carriers with the rays
and the constant arms of the requests, in the formal horizontal variable.

The expansion of each lift ring is its formal Taylor expansion along the étale lift
`S.lift t` at `S.spec t` (`SeedBase.expand`: `Curves.Taylor.lift` with
`base := Polynomial.coeToPowerSeries.ringHom` and `init := S.spec t`). It uses only the seed
data. On the face of a request both sides of each comparison are ring maps out of the localized
polynomial ring of the face. They agree when they agree on the constants and on the face
coordinates (`Plain.ext_ring`). The hypotheses of `SeedBase.central_of_faces` say that the
base maps `ψ` send these generators to the lifts of the matching polynomials, after
restricting `δ` along the refinement chain. On the left these are the coordinates of the
ray (`Detector.Ray.along`, `Detector.Ray.fixed`); on the right, constants. By
`GeneratingLine.Projections.baseLeft_eq` and `baseRight_eq`, the face coordinates of the
two bases are the values `b (.inl (some i))` and `b (.inr (some i))` of the carrier.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Spread.Model

variable {R K Ω₀ Ω : Type} [CommRing R] [Field K] [Field Ω₀] [Field Ω] [Algebra R K]
  [Algebra K Ω₀] [Algebra K Ω] {L₀ : IntermediateField K Ω₀} {L : IntermediateField K Ω}
  {h₀ h : R}

/-- **The desk field of the first spread goes into that of the second**, for the δ part of
step 5 of `ordinary_seed_algebraic` (#3672 comment 8138153287), [M] 4880–4888. Given a
comparison `incl` of two spread models over the generic points (as `OrderMaps.point`, so for
`TupleOrigin.Comparisons` with `incl := m.incl`), the map `τ` sends `L₀` into `L`. The
resulting field map `j` is compatible with the two generic embeddings `e`. So for a desk
evaluation `δ` into the first spread, `M.e ∘ (incl ∘ δ) = j ∘ (M₀.e ∘ δ)`, and `incl` keeps
units. -/
theorem exists_fieldMap (M₀ : Model h₀ K L₀) (M : Model h K L) (τ : Ω₀ →+* Ω)
    (incl : M₀.ring →+* M.ring) (point : M.genericPoint.comp incl = τ.comp M₀.genericPoint) :
    ∃ j : L₀ →+* L, L.val.toRingHom.comp j = τ.comp L₀.val.toRingHom ∧
      j.comp M₀.e = M.e.comp incl := by
  have hg (u : M₀.ring) : τ (M₀.e u : Ω₀) = (M.e (incl u) : Ω) :=
    (RingHom.congr_fun point u).symm
  have hmem (y : L₀) : τ y ∈ L := by
    obtain ⟨u, v, rfl⟩ := M₀.fractions y
    rw [IntermediateField.coe_div, map_div₀, hg, hg]
    exact div_mem (M.e (incl u)).2 (M.e (incl v)).2
  let j : L₀ →+* L :=
    { toFun := fun y => ⟨τ y, hmem y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  exact ⟨j, RingHom.ext fun _ => rfl, RingHom.ext fun u => Subtype.ext (hg u)⟩

/-- A field map `j` over `τ` is a `K`-map when `τ` is. -/
theorem fieldMap_algebraMap (τ : Ω₀ →+* Ω) (hτ : τ.comp (algebraMap K Ω₀) = algebraMap K Ω)
    (j : L₀ →+* L) (hj : L.val.toRingHom.comp j = τ.comp L₀.val.toRingHom) :
    j.comp (algebraMap K L₀) = algebraMap K L :=
  RingHom.ext fun a => Subtype.ext ((RingHom.congr_fun hj _).trans (RingHom.congr_fun hτ a))

end SectionConjecture.LogBound.TorusCharts.Spread.Model

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedBase

variable (S : SeedBase B σ)

/-- The constant coefficient of a polynomial is the value at `S.spec t` of its lift. -/
theorem constantCoeff_coe (t : S.Seed) (P : Polynomial B.ring) :
    PowerSeries.constantCoeff (P : PowerSeries B.ring) = S.spec t (S.lift t P) := by
  rw [← RingHom.comp_apply, S.spec_lift, Polynomial.constantCoeff_coe, Polynomial.coe_evalRingHom,
    Polynomial.coeff_zero_eq_eval_zero]

/-- **The formal expansion of a lift ring**, [M] 4880–4888: the formal Taylor expansion along
the étale lift `S.lift t` at `S.spec t` (`Curves.Taylor.lift`, with
`base := Polynomial.coeToPowerSeries.ringHom` and `init := S.spec t`). -/
def expand (t : S.Seed) : S.T t →+* PowerSeries B.ring :=
  letI := (S.lift t).toAlgebra
  haveI : Algebra.Etale (Polynomial B.ring) (S.T t) := S.etale t
  Curves.Taylor.lift Polynomial.coeToPowerSeries.ringHom (S.spec t) (S.constantCoeff_coe t)

/-- The constant coefficient of the expansion is `S.spec t`. -/
theorem constantCoeff_expand (t : S.Seed) :
    PowerSeries.constantCoeff.comp (S.expand t) = S.spec t :=
  letI := (S.lift t).toAlgebra
  haveI : Algebra.Etale (Polynomial B.ring) (S.T t) := S.etale t
  RingHom.ext (Curves.Taylor.constantCoeff_lift _ _ _)

/-- The expansion of the lift of a polynomial is the polynomial. -/
@[simp]
theorem expand_lift (t : S.Seed) (P : Polynomial B.ring) :
    S.expand t (S.lift t P) = (P : PowerSeries B.ring) :=
  letI := (S.lift t).toAlgebra
  haveI : Algebra.Etale (Polynomial B.ring) (S.T t) := S.etale t
  Curves.Taylor.lift_algebraMap _ _ _ P

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The central comparison from the face generators**, step 5 of `ordinary_seed_algebraic`
(#3672 comment 8138153287), [M] 4880–4888. Suppose that, for each occurrence `x`, the base map
`ψ` of its seed sends:
* the constants of the face, through the left base, to the lifts of the constants of the
  ray (`hconst`);
* the face coordinate on the axis of the request, through the left base, to the lift of the
  line of the ray, with the slope of the request as its velocity (`haxis`;
  `Detector.Ray.along`);
* the other face coordinates, through the left base, to the lifts of their constant values
  (`hfixed`; `Detector.Ray.fixed`);
* every face coordinate, through the right base, to the lift of its constant value
  (`hright`).
All values are read through `δ`, restricted along the refinement chain of the request. Then the
expansions `SeedBase.expand` satisfy `SeedBase.Central`. -/
theorem central_of_faces (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
    (hconst : ∀ x (e : (req x).Y.B.D.E),
      S.ψ (S.kind x) ((carr x).proj.baseLeft.ψ (algebraMap _ (req x).Y.B.D.A e)) =
        S.lift (S.kind x) (Polynomial.C ((req x).chain.restrict δ
          ((req x).f.ψ ((req x).w.j.ψ (algebraMap _ (req x).Y.B.D.A e))))))
    (haxis : ∀ x,
      S.ψ (S.kind x) ((carr x).proj.baseLeft.ψ ((req x).Y.B.face.X (req x).axis)) =
        S.lift (S.kind x) (Polynomial.C ((req x).chain.restrict δ
            ((req x).f.ψ ((req x).w.j.ψ ((req x).Y.B.face.X (req x).axis)))) +
          Polynomial.X * Polynomial.C ((req x).chain.restrict δ (req x).slope)))
    (hfixed : ∀ x i, i ≠ (req x).axis →
      S.ψ (S.kind x) ((carr x).proj.baseLeft.ψ ((req x).Y.B.face.X i)) =
        S.lift (S.kind x) (Polynomial.C ((req x).chain.restrict δ
          ((req x).f.ψ ((req x).w.j.ψ ((req x).Y.B.face.X i))))))
    (hright : ∀ x i,
      S.ψ (S.kind x) ((carr x).proj.baseRight.ψ ((req x).Y.B.face.X i)) =
        S.lift (S.kind x) (Polynomial.C ((req x).chain.restrict δ
          ((req x).f.ψ ((req x).w.j.ψ ((req x).Y.B.face.X i)))))) :
    S.Central req carr δ := by
  refine ⟨S.expand, S.constantCoeff_expand, fun t => RingHom.ext (S.expand_lift t),
    fun x => ⟨?_, ?_⟩⟩
  · refine Plain.ext_ring (P := (req x).Y.B.face) (fun e => ?_) (fun i => ?_)
    · refine (congrArg (S.expand _) (hconst x e)).trans ?_
      rw [expand_lift, Polynomial.coe_C]
      exact ((congrArg (PowerSeries.map _) ((req x).ray.constants e)).trans
        (PowerSeries.map_C _ _)).symm
    · rcases eq_or_ne i (req x).axis with rfl | hi
      · refine (congrArg (S.expand _) (haxis x)).trans ?_
        rw [expand_lift, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X, Polynomial.coe_C]
        refine ((congrArg (PowerSeries.map _) (req x).ray.along).trans ?_).symm
        rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, PowerSeries.map_C]
      · refine (congrArg (S.expand _) (hfixed x i hi)).trans ?_
        rw [expand_lift, Polynomial.coe_C]
        exact ((congrArg (PowerSeries.map _) ((req x).ray.fixed i hi)).trans
          (PowerSeries.map_C _ _)).symm
  · refine Plain.ext_ring (P := (req x).Y.B.face) (fun e => ?_) (fun i => ?_)
    · have h : (carr x).proj.baseRight.ψ (algebraMap _ (req x).Y.B.D.A e) =
          (carr x).proj.baseLeft.ψ (algebraMap _ (req x).Y.B.D.A e) :=
        ((carr x).proj.baseRight.comm e).trans ((carr x).proj.baseLeft.comm e).symm
      refine (congrArg (fun a => S.expand _ (S.ψ _ a)) h).trans
        ((congrArg (S.expand _) (hconst x e)).trans ?_)
      rw [expand_lift, Polynomial.coe_C]
      rfl
    · refine (congrArg (S.expand _) (hright x i)).trans ?_
      rw [expand_lift, Polynomial.coe_C]
      rfl

end SeedBase

end

end SectionConjecture.LogBound.TorusSelection.Coverage
