import SectionConjecture.LogBound.Complexity.Rational

/-!
# The field of the rows precedes the multiple in (12.1)

Choose the field from the fixed duplication formulas and the fixed
affine embedding equations. In Lemma 12.2 one can then choose the
target equations with rational coefficients. Even their homogenized
forms contribute only rational constants, so no enlargement of the
field is needed, regardless of the multiple.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open AV Vertical Division Equations

noncomputable section

variable {k σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {O : OriginChart G} {n : ℕ} {V : Family G n}
  {s : V.Normalized O} {u : σ → O.R} {b : Tower s u}

/-- The field is fixed even before the number and degrees of the
target equations are known. It works for arbitrary rational systems. -/
theorem fixed_field (ρ : Type) [Finite σ] [Finite ρ] (a : Rate b.forms) :
    ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧
      ∀ {h : ℕ} (E : Relations.System ℚ (Slots σ ρ n) h),
        ∃ (H : Clearing.Forms (E.baseChange (algebraMap ℚ k)).poly)
          (L : IntegralRows (E := E.baseChange (algebraMap ℚ k)) a H), L.ground.field = K := by
  obtain ⟨S, A, hs, ha, ht⟩ := Built.family (b.chart.chart ρ n)
  obtain ⟨K⟩ := Ground.exists_for (a.finite.union hs)
  refine ⟨K.field, K.finite, ?_⟩
  intro h E
  obtain ⟨H⟩ := Clearing.forms E.poly
  let F := E.baseChange (algebraMap ℚ k)
  let J : Clearing.Forms F.poly := rationalForms H k
  obtain ⟨T, B, hu, _, hv⟩ := Built.family H.num
  let f := algebraMap ℚ k
  have ht' : ∀ i, Built S lie (b.chart.chart ρ n i) A A := by simpa using ht lie 1 lie_le
  have hv' : ∀ i, Built (f '' T) (fun _ => 1) (J.num i) B B := by
    intro i
    have he := (hv (fun _ => 1) 1 (fun _ => le_rfl) i).map f
    rw [mul_one] at he
    exact he
  let P := Bound.assemble (E := F) a J hs (hu.image f) ha ht' hv'
  have hc : P.constants ⊆ K.field := by
    intro x hx
    change x ∈ a.constants ∪ S ∪ f '' T at hx
    rcases hx with hx | ⟨q, _, rfl⟩
    · exact K.contains hx
    · exact K.field.algebraMap_mem q
  obtain ⟨K'⟩ := Ground.exists_for P.finite
  let L : Ground P.constants := ⟨K.field, K.finite, hc, K'.den, K'.pos, K'.integral⟩
  exact ⟨J, ⟨P, L⟩, rfl⟩

end
end SectionConjecture.LogBound.Complexity
