import SectionConjecture.LogBound.LegendreBlock.Spread
import SectionConjecture.LogBound.TorusCharts.SpreadLine

/-!
# The Legendre coordinates on the translated cover

Trperiod 1098–1128, trmark 95–151. The first entries of the generic
frame and the chart variables are the same functions on the spread.
After translation the identity holds on the whole cover, before
selecting a lift or a component.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open SAV AV Vertical PeriodFlags TorusCharts TorusCharts.GenericData MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
    {U : ScalarOpen V.family} {K Ω F J : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [Field F] [CharZero F] {d r : ℕ} {S : FlagData F (n + (model G).dim)}
    {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}

variable (B : Centre U N K (markingField K (entries T σ xb)))
    {base : MvPolynomial (Fin n) U.C.R →+* B.ring}
    {τ : Set (MvPolynomial (ListIndex (n + (model G).dim) d r J (Index (n + (model G).dim)))
      (MvPolynomial (Fin n) U.C.R))}
    (v : Reading (algebraMap (MvPolynomial (Fin n) U.C.R) K) (entries T σ xb) base B.M.e τ)
    (hy : ∀ i, σ (S.y i) = algebraMap K Ω (algebraMap (MvPolynomial (Fin n) U.C.R) K (U.z i)))

include hy

/-- For the flag of the scalar open, the generic identity is definitional.
The marking field retains this identity in the spread ring. -/
theorem coord_spreadChart (i : Fin (n + (model G).dim)) : coord v i = B.spreadChart (X i) := by
  apply v.ambient_injective
  rw [coord_eq, hy, Centre.spreadChart, RingHom.comp_apply, eval₂Hom_X']
  exact (congrArg Subtype.val (B.M.base (U.z i))).symm

/-- Use the actual units of the translated chart, simultaneously at all lifts. -/
theorem coord_translated {O : OriginChart G} {s : V.family.Normalized O}
    (P : B.chart.Pullback s) (i : Fin (n + (model G).dim)) :
    P.fromSpread B.ring (coord v i) =
      algebraMap (Localization.Away P.d) (P.Cover B.ring) (P.values.coord i).val := by
  rw [coord_spreadChart B v hy, Centre.spreadChart, RingHom.comp_apply, eval₂Hom_X']
  exact P.fromSpread_apply B.ring (B.chart.y i).val

end
end SectionConjecture.LogBound.LegendreBlock.Sections
