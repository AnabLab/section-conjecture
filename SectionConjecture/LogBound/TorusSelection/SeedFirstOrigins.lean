import SectionConjecture.LogBound.TorusSelection.SeedFirstCentre
import SectionConjecture.LogBound.TorusSelection.SeedGenericPair

/-!
# From the first centre to the input of the final centre

Doubt 13 (#3672), the link between steps 1–2 and step 3 of `Coverage.ordinary_seed_algebraic`
(#4501), following the recipe of #3672 comment 8141900779. Step 1
(`Centre.exists_generic_eval`) gives a centre over a bare field `K₁`. Step 3
(`TupleOrigin.common_centre_lifts`, `common_centre_separated`) needs a centre over an
intermediate field `L₀` of some `Ω`, an embedding `τ : Ω →+* ℂ` extending `K`, and the origins of
the pairs at the point `τ ∘ B₀.M.genericPoint`.

* `Centre.exists_generic_eval_top`: step 1 over the intermediate field `⊤` of `K₁`, with
  `B₀.M.genericPoint ∘ δ = δ₀` (so `Ω := K₁`).
* `Coverage.first_origins`: for such `B₀` and `δ`, with `τ := e` and the `K`-algebra structure
  `e ∘ algebraMap K K₁` on `ℂ` (so `extendsK` holds by `rfl`), every request has a formula and
  an origin `o x : TupleOrigin B₀.spreadChart id (evalRingHom 0) (e ∘ B₀.M.genericPoint)`, the
  exact input `o` of `common_centre_lifts`, and over every lift `L` of `o x` the pairs
  `PairsOver … (o x) L` of `generic_pair` (#4552). These are the predicates `Good x L` of
  `common_centre_lifts`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Centre

open SAV OAI.NumberTheory.Transcendence Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family}

/-- **Step 1 over the intermediate field `⊤`.** The same centre and lift as
`exists_generic_eval`, for the field `⊤ ≤ K₁`, read in the ambient field `K₁`: the generic point
of `B₀` sends `δ` to the desk evaluation `δ₀`. -/
theorem exists_generic_eval_top [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {P : V.family.B k} (a : U.At P) (hN : 0 < N)
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (δ₀ : A →+* K₁) (ts : Finset A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    ∃ (B₀ : Centre U N K (⊤ : IntermediateField K K₁)) (δ : A →+* B₀.ring),
      B₀.M.genericPoint.comp δ = δ₀ ∧ ∀ h ∈ ts, IsUnit (δ h) := by
  let iso := (IntermediateField.topEquiv (F := K) (E := K₁)).symm.toRingEquiv
  obtain ⟨B₀, δ, hB, hu⟩ := exists_generic_eval a hN K (iso.toRingHom.comp δ₀) ts
    (fun h hh => (map_ne_zero_iff _ iso.injective).mpr (hts h hh))
  refine ⟨B₀, δ, RingHom.ext fun h => ?_, hu⟩
  change ((B₀.M.e.comp δ) h : K₁) = δ₀ h
  rw [hB]
  exact IntermediateField.topEquiv_symm_apply_coe (δ₀ h)

end SectionConjecture.LogBound.TorusCharts.Centre

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts MvPolynomial Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.GeneratingLine

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
  {σ : k →+* ℂ}
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

set_option maxHeartbeats 400000 in
/-- **The pairs of one request over a lift of its origin**: the conclusion of `generic_pair`
over the replacement lift `L` of the origin `e`, for all further finite requests. -/
def PairsOver {K L₀ : Type} [Field K] [Field L₀] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K L₀] (B₀ : Centre U N K L₀) (τ : L₀ →+* ℂ)
    (hτ : τ.comp ((algebraMap K L₀).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (δ : Ed.1.A →+* B₀.ring) (r : Ordinary.PairRequest Bt Ed) {F : IntermediateField ℚ ℂ}
    {le : r.Y.E ≤ F} (P : Formula (pairedCentre r.Y.G le) (pairedNormal F r.Y.ι))
    (e : TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X]) (evalRingHom 0) (τ.comp B₀.M.e))
    (L : e.Lift) : Prop :=
  ∀ {J : Type} [Finite J] (w : J → B₀.ring) (s : Set B₀.ring), s.Finite →
    ∀ (t : Set B₀.ring[X]), t.Finite → ∀ (extra : Set L.B), extra.Finite →
    ∃ d : PairAt r.Y.B σ (B₀.spread_constants τ hτ)
        (detectorPair (r.w.j.comp r.f) (r.chain.restrict δ) r.axis r.slope (RingHom.id _)) w
        (detectorCoeffs (r.w.j.comp r.f) (r.chain.restrict δ) r.slope ∪ s) t P e L extra,
      d.legs.Everywhere r.Y.V.toArithmeticSystem

variable {K : Type} [Field K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
  {K₁ : Type} [Field K₁] [Algebra K K₁]

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Tangent.Current] in
/-- The embedding `e` extends `σ` on the constants also through the intermediate field `⊤`. -/
theorem top_constants (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ) :
    (e.comp (⊤ : IntermediateField K K₁).val.toRingHom).comp
      ((algebraMap K (⊤ : IntermediateField K K₁)).comp
        ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
          (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ :=
  RingHom.ext fun x => RingHom.congr_fun he x

set_option maxHeartbeats 400000 in
/-- **The input of the final centre.** Take a first centre `B₀` over `⊤ ≤ K₁` with
`B₀.M.genericPoint ∘ δ = δ₀` (`Centre.exists_generic_eval_top`), the embedding `e` of the desk
evaluation, and requests `req`. Put the `K`-algebra structure `e ∘ algebraMap K K₁` on `ℂ`. Then
`extendsK` holds for `τ := e`. Each request has a formula `P x` and an origin `o x` at the
point `e ∘ B₀.M.genericPoint`, as `TupleOrigin.common_centre_lifts` takes them, with the pairs
`PairsOver` over every lift of `o x`. -/
theorem first_origins (B₀ : Centre U N K (⊤ : IntermediateField K K₁))
    (δ₀ : Ed.1.A →+* K₁) (δ : Ed.1.A →+* B₀.ring) (hB : B₀.M.genericPoint.comp δ = δ₀)
    (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin n) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin n) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    {Λ : Type} (req : Λ → Ordinary.PairRequest Bt Ed) :
    letI : Algebra K ℂ := (e.comp (algebraMap K K₁)).toAlgebra
    e.comp (algebraMap K K₁) = algebraMap K ℂ ∧
    ∃ (F : Λ → IntermediateField ℚ ℂ) (_ : ∀ x, FiniteDimensional ℚ (F x))
      (le : ∀ x, (req x).Y.E ≤ F x)
      (P : ∀ x, Formula (pairedCentre (req x).Y.G (le x)) (pairedNormal (F x) (req x).Y.ι))
      (o : Λ → TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X]) (evalRingHom 0)
        (e.comp B₀.M.genericPoint)),
      ∀ x (L : (o x).Lift), PairsOver B₀ (e.comp (⊤ : IntermediateField K K₁).val.toRingHom)
        (top_constants e he) δ (req x) (P x) (o x) L := by
  refine ⟨rfl, ?_⟩
  have hδ : ((e.comp (⊤ : IntermediateField K K₁).val.toRingHom).comp B₀.M.e).comp δ =
      (Ed.1 : Hall).a.toRingHom := by
    change e.comp (B₀.M.genericPoint.comp δ) = _
    rw [hB, hδ₀]
  have hp := fun x => generic_pair B₀ (e.comp (⊤ : IntermediateField K K₁).val.toRingHom)
    (top_constants e he) δ hδ (req x)
  simp only [GenericPair] at hp
  choose F hF le P o ho using hp
  exact ⟨F, hF, le, P, o, ho⟩

end SectionConjecture.LogBound.TorusSelection.Coverage
