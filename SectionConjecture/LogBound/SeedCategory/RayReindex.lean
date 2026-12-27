import SectionConjecture.LogBound.SeedCategory.ChartSeries

/-!
# Ordered coordinates for the two packet transports

Trmark 95–111. A chart can use its ordinary names for the axes and
the frame. Renaming to the packet order commutes with restricting to
a coordinate ray, including the determinant test at the centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped PowerSeries

variable {I J A B R : Type} [CommRing R] (e : I ≃ J) (u : A ≃ B)
    (P Q : Matrix I I (MvPolynomial A R))

/-- Relabel both matrix indices and the polynomial variables. -/
def reorder : Matrix J J (MvPolynomial B R) :=
  (P.map (MvPolynomial.rename u)).submatrix e.symm e.symm

theorem reorder_eval {K : Type} [CommRing K] (ψ : R →+* K) (z : B → K) (a b : I) :
    (reorder e u P (e a) (e b)).eval₂ ψ z = (P a b).eval₂ ψ (z ∘ u) := by
  simp [reorder, MvPolynomial.eval₂_rename]

theorem reorder_unit (η : A → R) (h : ∀ a b, IsUnit ((P a b).eval η)) (a b : J) :
    IsUnit ((reorder e u P a b).eval (η ∘ u.symm)) := by
  simp only [reorder, submatrix_apply, map_apply, MvPolynomial.eval_rename,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact h _ _

variable [DecidableEq A] [DecidableEq B] (η : A → R) (i : A) (s : R)

theorem rename_line (p : MvPolynomial A R) :
    chartLine (η ∘ u.symm) (Pi.single (u i) s) (MvPolynomial.rename u p) =
      chartLine η (Pi.single i s) p := by
  rw [chartLine, MvPolynomial.eval₂_rename, chartLine]
  congr 1
  funext j
  simp [Pi.single_apply]

theorem reorder_chart :
    chartMatrix (η ∘ u.symm) (Pi.single (u i) s) (reorder e u P) (reorder e u Q) =
      reindex e e (chartMatrix η (Pi.single i s) P Q) := by
  ext a b : 1
  simp only [reindex_apply, submatrix_apply, chartMatrix, of_apply, chartSeries,
    reorder, map_apply, rename_line]

theorem reorder_chart_unit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (h : IsUnit (chartMatrix η (Pi.single i s) P Q)) :
    IsUnit (chartMatrix (η ∘ u.symm) (Pi.single (u i) s) (reorder e u P) (reorder e u Q)) := by
  rw [reorder_chart]
  exact h.map (reindexRingEquiv R⟦X⟧ e)

end SectionConjecture.LogBound.SeedCategory.GenericArcs
