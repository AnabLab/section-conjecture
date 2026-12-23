import SectionConjecture.LogBound.Division.Graph

/-!
# Equations of the affine embedding

In Lemma 12.2 impose one fixed list of chart equations as well as
the pullbacks of the target equations. They cut out chart points
over every algebra, so the argument works in the jet quotient before
any smoothness of that quotient has been established.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV

noncomputable section

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {σ : Type}

/-- A fixed finite presentation for a generating list of functions. -/
structure Presentation (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : σ → R) where
  count : ℕ
  poly : Fin count → MvPolynomial σ k
  ideal : Ideal.span (Set.range poly) = RingHom.ker (aeval u : MvPolynomial σ k →ₐ[k] R)
  generators : Algebra.adjoin k (Set.range u) = ⊤

namespace Presentation

variable {u : σ → R} (B : Presentation k u)

/-- Fix the equations before varying D or the centre. -/
theorem exists_for [Finite σ] (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (Presentation k u) := by
  let I := RingHom.ker (aeval u : MvPolynomial σ k →ₐ[k] R)
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian I)
  exact ⟨⟨m, g, hg, hu⟩⟩

variable {A : Type} [CommRing A] [Algebra k A]

/-- The fixed equations vanish identically on the embedded chart. -/
theorem vanish (q : R →ₐ[k] A) (j : Fin B.count) : aeval (q ∘ u) (B.poly j) = 0 := by
  have h : aeval u (B.poly j) = 0 := by
    change B.poly j ∈ RingHom.ker (aeval u : MvPolynomial σ k →ₐ[k] R)
    rw [← B.ideal]
    exact Ideal.subset_span (Set.mem_range_self j)
  rw [Function.comp_def, ← comp_aeval_apply, h, map_zero]

/-- Over any algebra, a solution of the chart equations comes
from a chart point. -/
theorem realize (z : σ → A) (hz : ∀ j, aeval z (B.poly j) = 0) :
    ∃ q : R →ₐ[k] A, q ∘ u = z := by
  let f : MvPolynomial σ k →ₐ[k] R := aeval u
  have hf : Function.Surjective f := by
    have h := B.generators
    rwa [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at h
  let t : MvPolynomial σ k →ₐ[k] A := aeval z
  have h : RingHom.ker f ≤ RingHom.ker t := by
    rw [show RingHom.ker f = _ from B.ideal.symm]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  let l := Ideal.Quotient.liftₐ (RingHom.ker f) t (fun _ ha => h ha)
  refine ⟨l.comp e.symm.toAlgHom, ?_⟩
  funext i
  have he : e (Ideal.Quotient.mk _ (X i)) = u i :=
    (Ideal.quotientKerAlgEquivOfSurjective_mk hf _).trans (aeval_X u i)
  change l (e.symm (u i)) = z i
  rw [← he, e.symm_apply_apply]
  exact aeval_X z i

variable {G : AbVar k} {O : OriginChart G} {ρ : Type} {n : ℕ}
  {u : σ → O.R} (B : Presentation k u)

/-- Embedded chart equations in the full list of independent slots. -/
def chart (ρ : Type) (n : ℕ) (i : Fin B.count) : MvPolynomial (Slots σ ρ n) k :=
  rename Sum.inl (B.poly i)

theorem chart_vanish (x : Tuple O ρ n A) (j : Fin B.count) :
    aeval (x.entries u) (B.chart ρ n j) = 0 := by
  rw [chart, aeval_rename]
  exact B.vanish x.q j

/-- All other coordinates are independent on this affine chart. -/
theorem tuple (z : Slots σ ρ n → A) (hz : ∀ j, aeval z (B.chart ρ n j) = 0) :
    ∃ x : Tuple O ρ n A, x.entries u = z := by
  obtain ⟨q, hq⟩ := B.realize (z ∘ Sum.inl) (by
    intro j
    rw [← aeval_rename]
    exact hz j)
  refine ⟨⟨q, fun i => z (.inr (.inl i)) - 1, fun i => z (.inr (.inr i)) - 1⟩, ?_⟩
  funext i
  rcases i with i | i | i
  · exact congrFun hq i
  · exact add_sub_cancel _ _
  · exact add_sub_cancel _ _

end Presentation

end
end SectionConjecture.LogBound.Division
