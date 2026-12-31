import SectionConjecture.LogBound.TorusSelection.PolygonPrefix
import SectionConjecture.LogBound.TorusCharts.ScalarJets
import SectionConjecture.LogBound.TorusCharts.FixedCentre

/-!
# The ordinary polygon source from its initial scalar open

Trperiod 387–412 and 1129–1157, trmark 95–151 and 163–209. Choose
the scalar open and extend the prescribed constant embedding to its
generic field before choosing the desk and its actual seed data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

local instance : Tangent.Current := Tangent.Edge.current

set_option maxHeartbeats 400000 in
/-- The complete ordinary polygon source on this generic embedding.
This is the full conclusion of `ordinary_polygon_prefix`, including
its desk, actual occurrences, markings, comparisons and covers. -/
def OrdinaryPolygonSource {U : ScalarOpen l.φ.W.family} {K : Type}
    [Field K] [CharZero K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]
    (e : Setup l) (σ₀ : k →+* ℂ) (a : U.At 0)
    (he : (algebraMap K ℂ).comp
      ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
        (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ₀) : Prop :=
  type_of% (ordinary_polygon_prefix (e := e) (K := K) (σ := σ₀) a he)

set_option maxHeartbeats 400000 in
private theorem source_at_open (e : Setup l) {U : ScalarOpen l.φ.W.family}
    (a : U.At 0) (hd : IsDomain (MvPolynomial (Fin f.π.a) U.C.R)) (σ₀ : k →+* ℂ) :
    let R := MvPolynomial (Fin f.π.a) U.C.R
    letI : IsDomain R := hd
    let K := FractionRing R
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    ∃ τ : K →+* ℂ,
      letI : Algebra K ℂ := τ.toAlgebra
      ∃ he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ₀,
        OrdinaryPolygonSource e σ₀ a he := by
  let R := MvPolynomial (Fin f.π.a) U.C.R
  let : IsDomain R := hd
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨τ, hτ⟩ := U.extend_scalars (E := K) σ₀
  let : Algebra K ℂ := τ.toAlgebra
  have he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ₀ := by
    rw [← IsScalarTower.algebraMap_eq k R K]
    exact RingHom.ext hτ
  exact ⟨τ, he, ordinary_polygon_prefix (e := e) a he⟩

set_option maxHeartbeats 400000 in
/-- Choose one initial scalar open and generic field from the fixed
tower. For every prescribed embedding of the constants, extend it to
that field and construct the ordinary source of `ordinary_polygon_prefix`.
The final factor is exactly that theorem's conclusion, including the
original occurrences, markings, desk evaluation and translated prefix.
No generic field embedding or unrelated seed family is an input. -/
theorem initial_polygon_prefix (e : Setup l) :
    ∃ (U : ScalarOpen l.φ.W.family) (a : U.At 0),
      let R := MvPolynomial (Fin f.π.a) U.C.R
      ∃ hd : IsDomain R,
      letI : IsDomain R := hd
      let K := FractionRing R
      letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
      (∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1) ∧
      ∀ σ₀ : k →+* ℂ,
      ∃ τ : K →+* ℂ,
      letI : Algebra K ℂ := τ.toAlgebra
      ∃ he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ₀,
        OrdinaryPolygonSource e σ₀ a he := by
  obtain ⟨U, a, hd, one⟩ := scalar_open l
  refine ⟨U, a, hd, one, ?_⟩
  intro σ₀
  exact source_at_open e a hd σ₀

end

end SectionConjecture.LogBound.TorusSelection.Coverage
