import SectionConjecture.LogBound.TorusCharts.ScalarSpread
import SectionConjecture.LogBound.TorusCharts.TorsionCoordinates
import SectionConjecture.LogBound.TorusCharts.VertexFunctions

/-!
# The marking field and the torsion centre on one scalar chart

Trperiod 387–412, trmark 95–119. The nonempty open on the universal
extension is chosen before the generic field and the list of functions.
The torsion point must survive the shrink that makes all of them regular.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  (U : ScalarOpen V.family)

/-- The spread and one point over which to take the entire fibre.
The multiple need only annihilate the point. -/
structure Centre (N : ℕ) (K L : Type) [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] where
  M : Spread.Model U.h K L
  T : V.family.B k
  multiple : ℕ
  pos : 0 < multiple
  primeTo : multiple.Coprime N
  torsion : multiple • T = 0
  regular : (U.restrict M.b).At T

namespace Centre

variable {U} {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K]
  [Algebra K L] (B : Centre U N K L)

/-- Scalar chart with the denominator of the finite spread. -/
def chart : ScalarChart (V := V.family) B.T (Fin (n + (model G).dim)) :=
  (U.restrict B.M.b).atCentre B.regular

/-- The original ring of the marking cover, before translation. -/
abbrev ring := B.M.ring

instance alg : Algebra (Localization.Away B.chart.h) B.ring :=
  inferInstanceAs (Algebra (Localization.Away (U.h * B.M.b)) (AdjoinRoot B.M.p))

instance finite : Module.Finite (Localization.Away B.chart.h) B.ring := B.M.finite
instance etale : Algebra.Etale (Localization.Away B.chart.h) B.ring := B.M.etale

/-- The original geometric lifts of the chosen point. -/
abbrev Fibre := Sol B.chart.centre.toRingHom B.ring

theorem card [IsAlgClosed k] : Nat.card B.Fibre = Module.finrank K L :=
  B.M.card B.chart.centre.toRingHom

theorem chart_etale :
    (eval₂Hom (algebraMap k (Localization.Away B.chart.h))
      (fun i => (B.chart.y i).val)).Etale :=
  (U.restrict B.M.b).atCentre_etale B.regular

/-- The pullback over the origin has the original degree, even if
it no longer has a single component. -/
theorem card_pullback [IsAlgClosed k] {O : OriginChart G} {s : V.family.Normalized O}
    (P : B.chart.Pullback s) :
    Nat.card (Sol P.zeroPoint (P.Cover B.ring)) = Module.finrank K L :=
  (Nat.card_congr (P.fibreEquiv B.ring)).trans B.card

/-- The generic list is fixed before choosing the centre. All
nonzero elements of that list are units on the same cover. -/
theorem choose [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {P : V.family.B k} (a : U.At P) (hN : 0 < N)
    (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Set L) (hs : s.Finite) :
    ∃ B : Centre U N K L, s ⊆ Set.range B.M.e ∧
      ∀ y ∈ s, y ≠ 0 → ∃ u : B.ringˣ, B.M.e u = y := by
  have := U.domain a
  have : IsDomain U.C.R := Function.Injective.isDomain (MvPolynomial.C (σ := Fin n))
    (MvPolynomial.C_injective _ _)
  obtain ⟨M, hd, hM⟩ := U.spread a K s hs
  obtain ⟨T, χ, m, hp, hc, ht, hx, hy⟩ :=
    torsion_coordinates V U.t (d := U.h * M.b) hd hN
  exact ⟨⟨M, T, m, hp, hc, ht, χ, hx, hy⟩, hM⟩

end Centre
end
end SectionConjecture.LogBound.TorusCharts
