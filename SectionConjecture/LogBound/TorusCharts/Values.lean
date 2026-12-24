import SectionConjecture.LogBound.RationalJets.Equations
import SectionConjecture.LogBound.Division.Fractions
import SectionConjecture.LogBound.Division.Graph
import SectionConjecture.LogBound.SmallDivision.Disk

/-!
# Torus coordinates on a principal neighbourhood

Lemma 12.2 (`lem:equations`). The coordinates of the translated
section are regular units on an open containing zero. Keep the
same functions over all coefficient fields and all local rings.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision MvPolynomial RationalJets

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ τ ρ : Type} {n : ℕ} {u : σ → O.R}

/-- Functions on the principal neighbourhood on which the
translated section lands in the chosen torus chart. -/
structure Values (O : OriginChart G) (τ : Type) where
  den : O.R
  regular : O.origin den ≠ 0
  coord : τ → (Localization.Away den)ˣ

namespace Values

variable (V : Values O τ)
  {L : Type} [CommRing L] [Algebra k L] (q : O.R →ₐ[k] L)

/-- Evaluate the actual coordinate functions, with no scaling. -/
def atPoint (hq : IsUnit (q V.den)) (j : τ) : L :=
  Fractions.lift V.den q hq (V.coord j)

/-- Every torus entry stays a unit at every point of the open. -/
theorem unit (hq : IsUnit (q V.den)) (j : τ) : IsUnit (V.atPoint q hq j) :=
  (V.coord j).isUnit.map (Fractions.lift V.den q hq)

/-- Values at zero are allowed to differ from one. -/
def atOrigin : τ → k := V.atPoint O.origin (isUnit_iff_ne_zero.mpr V.regular)

/-- A polynomial presentation in the already chosen generators.
The identities are required over all algebras, including jet rings. -/
structure Presentation (V : Values O τ) (u : σ → O.R) where
  formula : Data k σ τ
  defined : ∀ {A : Type} [CommRing A] [Algebra k A] (x : O.R →ₐ[k] A),
    IsUnit (x V.den) → formula.Defined (x ∘ u)
  solves : ∀ {A : Type} [CommRing A] [Algebra k A] (x : O.R →ₐ[k] A)
    (hx : IsUnit (x V.den)), formula.Solves (x ∘ u) (V.atPoint x hx)

/-- Choose the numerators and denominator once from the localized
functions, after the original affine presentation is fixed. -/
theorem presentation [Finite τ] (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (Presentation V u) := by
  obtain ⟨b, w, hw⟩ := Fractions.polynomial V.den u hu (fun j => (V.coord j).val)
  exact ⟨⟨⟨w, fun _ => b⟩, fun x hx _ => (hw x).1.mpr hx,
    fun x hx j => ((hw x).2 hx j).symm⟩⟩

end Values

end
end SectionConjecture.LogBound.TorusCharts
