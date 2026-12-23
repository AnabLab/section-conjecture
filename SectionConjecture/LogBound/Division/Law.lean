import SectionConjecture.LogBound.Division.Fractions

/-!
# Fixed duplication formulas over the field of the chart

For Lemma 12.2 (`eq:pull`), express the multiple of the generic
chart point over a localization, then compute the discrepancy of
the two section values in the vector kernel over the same ring.
This constructs the fixed formulas used for repeated doubling.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Vertical.Family

noncomputable section

namespace Formula

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ : Type} [Finite σ] {n : ℕ} {V : Family G n}

/-- A rational formula for any fixed multiple on an open containing
the origin. In the repeated composition we use only D = 2. -/
theorem exists_for (L : Type) [NormedField L] [Algebra k L]
    (s : V.Normalized O) (u : σ → O.R) (hu : Algebra.adjoin k (Set.range u) = ⊤) (D : ℕ) :
    ∃ F, Computes s u D F := by
  have ho : G.map (O.atZero L) (chartPoint O) = 0 := O.point_atZero
  obtain ⟨d, hd, p, hp⟩ := factor O (D • chartPoint O) (O.atZero L)
    (by rw [map_nsmul, ho, smul_zero])
  let i := IsScalarTower.toAlgHom k O.R (Localization.Away d)
  have he : D • G.map i (chartPoint O) = G.map p (chartPoint O) := by
    rw [hp, map_nsmul]
  have hker : V.π _ (V.map p s.val - D • V.map i s.val) = 0 := by
    rw [map_sub, map_nsmul, V.project, V.project, s.proj]
    exact sub_eq_zero.mpr he.symm
  obtain ⟨w, hw⟩ := (V.kernel _).mp hker
  let a : σ ⊕ Fin n → Localization.Away d := Sum.elim (p ∘ u) w
  obtain ⟨b, t, ht⟩ := Fractions.polynomial d u hu a
  refine ⟨⟨b, t ∘ Sum.inl, t ∘ Sum.inr⟩, ?_, ?_⟩
  · have hd' : O.origin d ≠ 0 := by
      intro h
      apply hd
      rw [OriginChart.atZero, AlgHom.comp_apply, h, map_zero]
    exact ((ht O.origin).1.mpr (isUnit_iff_ne_zero.mpr hd')).ne_zero
  · intro A _ _ q z B hB
    have hq := (ht q).1.mp hB
    let f := Fractions.lift d q hq
    have hi : f.comp i = q := Fractions.lift_comp d q hq
    refine ⟨f.comp p, f ∘ w, ?_, ?_, fun j => (ht q).2 hq (.inl j),
      fun j => (ht q).2 hq (.inr j)⟩
    · rw [G.map_comp, ← he, map_nsmul, ← G.map_comp, hi]
    · rw [← V.vector, hw, map_sub, map_nsmul, V.comp, V.comp, hi]

end Formula

end
end SectionConjecture.LogBound.Division
