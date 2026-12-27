import SectionConjecture.LogBound.TorusCharts.ParameterCount
import SectionConjecture.LogBound.TorusCharts.Principal

/-!
# An étale torus chart on the extension, before selecting the centre

Trperiod 387–402 and trmark 95–119. The polynomial coordinates come
from a section on an affine chart of the projected point. First
choose the open and its scalar functions. Each later choice of a
point on that open uses the same functions and the same denominators.
-/

set_option autoImplicit false

open SAV

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ}

/-- A principal open in the vector extension with étale coordinates
in the torus. It need not contain the final centre until that point
has been chosen. -/
structure ScalarOpen (V : Family G n) where
  C : Chart G
  t : V.Section C
  h : MvPolynomial (Fin n) C.R
  z : Fin (n + (model G).dim) → MvPolynomial (Fin n) C.R
  unit : ∀ i, IsUnit (algebraMap _ (Localization.Away h) (z i))
  etale : ((algebraMap _ (Localization.Away h)).comp
    (eval₂Hom (algebraMap k (MvPolynomial (Fin n) C.R)) z)).Etale

namespace ScalarOpen

variable {V : Family G n} (U : ScalarOpen V)

/-- Membership with the chart point exhibited. -/
structure At (T : V.B k) where
  χ : U.C.R →ₐ[k] k
  point : U.C.point χ = V.π k T
  regular : evaluate χ (U.t.values T) U.h ≠ 0

/-- There is such an open at any initial point of the extension.
At this point the scalar coordinates are all one. -/
theorem exists_at (V : Family G n) (T : V.B k) :
    ∃ (U : ScalarOpen V) (a : U.At T), ∀ i, evaluate a.χ (U.t.values T) (U.z i) = 1 := by
  obtain ⟨C, χ, hχ⟩ := AV.exists_chart (V.π k T)
  obtain ⟨t⟩ := V.exists_section C
  let u := evaluate χ (t.values T)
  have := extension_smooth C n
  have hp := parameters u
  rw [extension_count C u] at hp
  obtain ⟨d, z, hd, hz, hu, he⟩ := hp
  exact ⟨⟨C, t, d, z, hu, he⟩, ⟨χ, hχ, hd⟩, hz⟩

/-- The scalar chart required by the translated section construction.
The index type depends only on the two dimensions. -/
def atCentre {T : V.B k} (a : U.At T) : ScalarChart (V := V) T (Fin (n + (model G).dim)) where
  C := U.C
  t := U.t
  χ := a.χ
  point := a.point
  h := U.h
  regular := a.regular
  y i := (U.unit i).unit

/-- The values on the localized chart are the fixed polynomial coordinates. -/
theorem atCentre_unit {T : V.B k} (a : U.At T) (i) :
    ((U.atCentre a).y i).val = algebraMap _ (Localization.Away U.h) (U.z i) := rfl

/-- The torus coordinates in the scalar chart give an étale map
to affine space, independently of which centre on the open is used. -/
theorem atCentre_etale {T : V.B k} (a : U.At T) :
    (eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => ((U.atCentre a).y i).val)).Etale := by
  have h := U.etale
  rw [comp_eval₂Hom, ← IsScalarTower.algebraMap_eq] at h
  exact h

/-- Pull back at a point of the chosen open. The same polynomial
coordinates still give the special values at zero. -/
theorem translated {T : V.B k} (a : U.At T) {O : OriginChart G} (s : V.Normalized O) :
    ∃ P : (U.atCentre a).Pullback s, ∀ i,
      P.values.atOrigin i = evaluate a.χ (U.t.values T) (U.z i) := by
  obtain ⟨P⟩ := (U.atCentre a).pullback s
  exact ⟨P, fun i => (P.atOrigin i).trans
    (Fractions.lift_apply U.h _ (isUnit_iff_ne_zero.mpr a.regular) (U.z i))⟩

/-- Impose one additional polynomial nonvanishing, for example a
denominator for the defining equations of the finite spread. -/
def restrict (b : MvPolynomial (Fin n) U.C.R) : ScalarOpen V where
  C := U.C
  t := U.t
  h := U.h * b
  z := U.z
  unit i := by
    let f : Localization.Away U.h →+* Localization.Away (U.h * b) :=
      IsLocalization.Away.awayToAwayRight U.h b
    have h := (U.unit i).map f
    rw [show f (algebraMap _ _ (U.z i)) = algebraMap _ _ (U.z i) from
      IsLocalization.Away.awayToAwayRight_eq U.h b (U.z i)] at h
    exact h
  etale := by
    have := extension_smooth U.C n
    exact etale_mul U.z U.h b U.etale

/-- A point lies in the smaller chart exactly when it lies in the
original and the extra denominator does not vanish there. -/
theorem restrict_iff (b : MvPolynomial (Fin n) U.C.R) (T : V.B k) :
    Nonempty ((U.restrict b).At T) ↔
      ∃ a : U.At T, evaluate a.χ (U.t.values T) b ≠ 0 := by
  constructor
  · rintro ⟨a⟩
    let χ : U.C.R →ₐ[k] k := a.χ
    have h : evaluate χ (U.t.values T) (U.h * b) ≠ 0 := a.regular
    rw [map_mul, mul_ne_zero_iff] at h
    exact ⟨⟨a.χ, a.point, h.1⟩, h.2⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨a.χ, a.point, ?_⟩⟩
    change evaluate a.χ (U.t.values T) (U.h * b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero a.regular ha

end ScalarOpen
end
end SectionConjecture.LogBound.TorusCharts
