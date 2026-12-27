import SectionConjecture.LogBound.SeedCategory.ChartSeries
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.RationalSpecialization

/-!
# The actual coordinate arc at a specialization

For #2721, StandardTree items 1 and 3. This extends the comparison in
`GenericArcs.tread_generic` to every slope in the coefficient algebra.
We use the actual stage field throughout and never extend the specialization
to the fraction field. In particular the zero-slope second factor of the
paired symbol is included.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open GeometricDetection Transport HodgeMetric Availability Period Nonstandard

private theorem line_spec_over_ring {K R L I : Type} [Field K] [CommRing R] [Field L]
    (τ : K →+* L) (ψ : R →+* K) (η : I → R) (a : I → K) (P Q : MvPolynomial I R)
    (hQ : IsUnit (Q.eval η)) {Y : Type*} (s : Y → L) (x : Y → I → L)
    (b : Y → L) (hx : ∀ y k, x y k = τ (ψ (η k)) + s y * τ (a k))
    (hb : ∀ y, Q.eval₂ (τ.comp ψ) (x y) ≠ 0 ∧
      b y * Q.eval₂ (τ.comp ψ) (x y) = P.eval₂ (τ.comp ψ) (x y)) :
    RationalSpecialization τ s (lineSeries (ψ ∘ η) a (P.map ψ) (Q.map ψ)) b := by
  apply lineSeries_spec τ _ _ _ _ _ s x _ hx
  · intro y
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
    exact hb y
  · rw [MvPolynomial.eval_map]
    have hn := (hQ.map ψ).ne_zero
    rw [MvPolynomial.eval₂_comp] at hn
    exact hn

variable [Tangent.Current]

/-- The flag at an actual packet ray is obtained from the standard power series
on the chosen chart. The gauge need only be adapted where its frame is invertible.
The base and slope both use the same homomorphism ψ. -/
theorem tread_chart : ∀ᵂ M, ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y) (j : Ax Y)
    {R : Type} [CommRing R] (ψ : R →+* S.K) (η : Ax Y → R) (s : R)
    (g₀ : ★(Matrix n.α n.α Y.B.A)) (e : ★(n.α → ℤ)) (e₀ : n.E → ℤ)
    (Pg Qg Pω Qω : Matrix n.E n.E (MvPolynomial (Ax Y) R)),
    (∀ k, ψ (η k) = r.b k) →
    ☆(Y.V.Adapts Y.g Y.e) → ☆(Y.V.Adapts g₀ e) →
    (fun r => (e₀ r : ★ℤ)) = asVec ℤ n.E ✧e →
    (∀ (z : Y.Mark) (a b : n.E),
      (Qg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z) ≠ 0 ∧
      asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z) a b * (Qg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z)
        = (Pg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z)) →
    (∀ (z : Y.Mark) (a b : n.E),
      (Qω a b).eval₂ (S.K.subtype.comp ψ) (loc Y z) ≠ 0 ∧
      formAt Y j z a b * (Qω a b).eval₂ (S.K.subtype.comp ψ) (loc Y z)
        = (Pω a b).eval₂ (S.K.subtype.comp ψ) (loc Y z)) →
    (∀ a b, IsUnit ((Qg a b).eval η) ∧ IsUnit ((Qω a b).eval η)) →
    IsUnit (chartMatrix η (Pi.single j s) Pg Qg) →
    (r.tread j (ψ s)).F =
      (⟨(PowerSeries.C s • chartMatrix η (Pi.single j s) Pω Qω).map (PowerSeries.map ψ),
        (chartMatrix η (Pi.single j s) Pg Qg).map (PowerSeries.map ψ), e₀⟩ :
        FormalTransport S.K n.E).F := by
  eventually M =>
  intro _ n _ Y _ S y r j R _ ψ η s g₀ e e₀ Pg Qg Pω Qω hb hY hg he₀ hc hd hreg hu
  have adapt (z : Y.Mark) (u₁ : IsUnit (Y.frame z))
      (u₂ : IsUnit (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z))) :
      FlagInterpolation.push (Y.frame z) (FlagInterpolation.std r.e) =
        FlagInterpolation.push (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z))
          (FlagInterpolation.std e₀) := by
    rw [‡(asFlt_std ℂ) n.E _ _ r.labels, ‡(asFlt_std ℂ) n.E _ _ he₀, ‡(asFlt_push ℂ),
      ‡(asFlt_push ℂ)]
    rw [‡(asMat_isUnit ℂ)] at u₁ u₂
    congr 1
    transfer [hY, hg, u₁, u₂]
    exact (hY _ u₁).symm.trans (hg _ u₂)
  let c := ψ s
  let a : Ax Y → S.K := Pi.single j c
  let V := r.frameFamily.arcFrame a
  let W := arcAt (ψ ∘ η) j c (Pg.map (MvPolynomial.map ψ)) (Qg.map (MvPolynomial.map ψ))
    (Pω.map (MvPolynomial.map ψ)) (Qω.map (MvPolynomial.map ψ)) e₀
  have hw := arcAt_map ψ η j s Pg Qg Pω Qω e₀ hreg
  have hr : W.Ready := by
    unfold W c
    rw [hw]
    exact (RingHom.mapMatrix (PowerSeries.map ψ)).isUnit_map hu
  rw [← hw]
  let D := r.restrictedCoordinates.ArcPoint a r.restrictedCoordinates.home
  have hx (d : D) (k : Ax Y) :
      loc Y d.y.val k = S.K.subtype (ψ (η k)) + d.s * S.K.subtype (a k) := by
    rw [hb]
    exact d.on_arc k
  have hsum (d : D) :
      ∑ i, r.restrictedCoordinates.home (a i) • r.frameFamily.ω i d.y =
        (S.K.subtype c) • formAt Y j d.y.val := by
    rw [Finset.sum_eq_single j]
    · simp only [a, Pi.single_eq_same]
      rfl
    · intro i _ hi
      simp only [a, Pi.single_eq_of_ne hi, map_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hω₁ : MatrixSpecialization S.K.subtype (fun d : D => d.s) (r.tread j c).ω
      (fun d => (S.K.subtype c) • formAt Y j d.y.val) :=
    matrixSpecialization_congr (V.ω_spec _ r.restrictedCoordinates.member) hsum
  have hG₁ : MatrixSpecialization S.K.subtype (fun d : D => d.s) (r.tread j c).G
      (fun d => Y.frame d.y.val) :=
    V.g_spec _ r.restrictedCoordinates.member
  have hω₂ : MatrixSpecialization S.K.subtype (fun d : D => d.s) W.ω
      (fun d => (S.K.subtype c) • formAt Y j d.y.val) := by
    intro u v
    have h := line_spec_over_ring S.K.subtype ψ η a (Pω u v) (Qω u v) (hreg u v).2
      (fun d : D => d.s) (fun d => loc Y d.y.val) _ hx (fun d => hd d.y.val u v)
    exact (RationalSpecialization.constant c).mul h
  have hG₂ : MatrixSpecialization S.K.subtype (fun d : D => d.s) W.G
      (fun d => asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡d.y.val)) := by
    intro u v
    exact line_spec_over_ring S.K.subtype ψ η a (Pg u v) (Qg u v) (hreg u v).1
      (fun d : D => d.s) (fun d => loc Y d.y.val) _ hx (fun d => hc d.y.val u v)
  have w := ‡CompatibleFrame.wide r
  exact arcFlag_eq_of_spec S.K.subtype _ (w a) (r.tread j c) W V.ready hr _ _ _ hω₁ hω₂
    hG₁ hG₂ (fun d => adapt d.y.val)

end SectionConjecture.LogBound.SeedCategory.GenericArcs
