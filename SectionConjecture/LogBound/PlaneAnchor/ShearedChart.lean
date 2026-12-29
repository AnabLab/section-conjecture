import OAI.NumberTheory.Transcendence.Geo.An.CP
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Restricting a projective marking to a sheared affine chart

For #3672 and Prefix II of #2920 (#5143), recover the rotated projection
coordinate on a complex fibre of the plane pencil. This lets us restrict
the original Betti marking after deleting finitely many fibres.
The statement and proof sketch are due to worker-4 in #5202.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open AlgebraicGeometry PSpace Topology

/-- Restrict the projective marking by deleting finitely many projected fibres.
The rotation on the punctured line is retained in the abscissa. -/
theorem sheared_chart {Y : Type} [TopologicalSpace Y]
    (j : C(Y, (PSpace (Fin 3)).pt ℂ)) (hj : Function.Injective j)
    (inf : Set.Finite {p | ¬ InChart (j p) 1})
    (s r : ℂ) (hr : r ≠ 0) (P : ℂ → Polynomial ℂ) (hp : ∀ x, P x ≠ 0)
    (curve : ∀ p x y, Rep (j p) ![y, 1, x] → (P (x + s * y)).eval y = 0)
    (D : Set ℂ) (hd : D.Finite)
    (f : C({z : ↥(Dᶜ) × ℂ // (P (r * z.1.val)).eval z.2 = 0}, Y))
    (rep : ∀ z, Rep (j (f z)) ![z.val.2, 1, r * z.val.1.val - s * z.val.2]) :
    IsInducing f ∧ (Set.range f)ᶜ.Finite := by
  let Φ : Y → ℂ × ℂ := fun p =>
    ((normVec 1 (j p) 2 + s * normVec 1 (j p) 0) / r, normVec 1 (j p) 0)
  constructor
  · have hchart (z) : InChart (j (f z)) 1 := (rep z).inChart_iff.mpr (by simp)
    have hΦf : IsInducing (Φ ∘ f) := by
      have he : Φ ∘ f = Prod.map (Subtype.val : ↥(Dᶜ) → ℂ) id ∘ Subtype.val := by
        funext z
        have hn (i : Fin 3) : normVec 1 (j (f z)) i =
            ![z.val.2, 1, r * z.val.1.val - s * z.val.2] i := by
          simpa using (rep z).mul_normVec (hchart z) i
        simp [Φ, hn, hr, Prod.map_apply']
      rw [he]
      exact (IsInducing.subtypeVal.prodMap .id).comp .subtypeVal
    rw [isInducing_iff_nhds]
    intro z
    refine le_antisymm (f.continuous.tendsto z).le_comap ?_
    have hΦ : ContinuousAt Φ (f z) := by
      have hn := (OAI.NumberTheory.Transcendence.Analytic.CP.regAt_normVec
        (k := .hol) (hchart z)).continuousAt.comp j.continuous.continuousAt
      have hx := (continuous_apply 2).continuousAt.comp hn
      have hy := (continuous_apply 0).continuousAt.comp hn
      exact ((hx.add (continuousAt_const.mul hy)).div_const r).prodMk hy
    rw [hΦf.nhds_eq_comap z, ← Filter.comap_comap]
    exact Filter.comap_mono hΦ.le_comap
  · have hrep (p : Y) (h : InChart (j p) 1) :
        Rep (j p) ![(Φ p).2, 1, r * (Φ p).1 - s * (Φ p).2] := by
      convert h.rep using 1
      funext i
      fin_cases i <;> simp [Φ, h.normVec_self, mul_div_cancel₀ _ hr]
    have hroot (p : Y) (h : InChart (j p) 1) : (P (r * (Φ p).1)).eval (Φ p).2 = 0 := by
      simpa only [sub_add_cancel] using curve p _ _ (hrep p h)
    have hfin : Set.Finite (⋃ u ∈ D, ({u} : Set ℂ) ×ˢ {y | (P (r * u)).IsRoot y}) :=
      hd.biUnion fun u _ => (Set.finite_singleton u).prod
        (Polynomial.finite_setOfPred_isRoot (hp _))
    have haff : Set.Finite {p | InChart (j p) 1 ∧ (Φ p).1 ∈ D} := by
      refine Set.Finite.of_injOn (f := Φ) ?_ ?_ hfin
      · intro p h
        exact Set.mem_biUnion h.2 ⟨rfl, hroot p h.1⟩
      · intro p h q k e
        refine hj ((hrep p h.1).unique ?_)
        rw [e]
        exact hrep q k.1
    refine (inf.union haff).subset ?_
    intro p hmiss
    by_cases h : InChart (j p) 1
    · refine Or.inr ⟨h, ?_⟩
      by_contra hu
      apply hmiss
      refine ⟨⟨(⟨(Φ p).1, hu⟩, (Φ p).2), hroot p h⟩, ?_⟩
      exact hj ((rep _).unique (hrep p h))
    · exact Or.inl h

end SectionConjecture.LogBound.PlaneAnchor.Comb
