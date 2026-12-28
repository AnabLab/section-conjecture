import SectionConjecture.LogBound.SeedEstimates.UniformDeskTests

/-!
# Finitely many origins over the fixed field of the desk

Only the complex embeddings inducing the prescribed ground map are
points of the desk. Select one mark for each distinct evaluation on
the desk algebra. The ambient algebraic field can be infinite.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {K : IntermediateField ℚ ℂ} {D : Desk K}
    {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

def OverGround (D : Desk K) (q : D.A →+* ℂ) : Prop :=
  ∀ a : D.E, q (algebraMap D.E D.A a) = algebraMap D.E ℂ a

theorem finite_desk_marks [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    {I : Type} [Finite I] (u : I → D.A →+* k) (x r : D.A)
    (reg : ∀ i, u i x ≠ 0) (openAt : ∀ i, u i r ≠ 0)
    (existsPlace : ∃ (i : I) (ψ : k →+* ℂ), OverGround D (ψ.comp (u i))) :
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (y : J → D.Mark),
      (∀ j, D.eval (y j) x ≠ 0) ∧ (∀ j, D.eval (y j) r ≠ 0) ∧
      ∀ (ψ : k →+* ℂ) (i : I), OverGround D (ψ.comp (u i)) →
        ∃ j, D.eval (y j) = ψ.comp (u i) := by
  let S := (⋃ i, Set.range fun ψ : k →+* ℂ => ψ.comp (u i)) ∩ {q | OverGround D q}
  have hs : S.Finite :=
    (Set.finite_iUnion fun i => finite_desk_places (D := D) (u i)).inter_of_left _
  have hn : S.Nonempty := by
    obtain ⟨i, ψ, hψ⟩ := existsPlace
    exact ⟨ψ.comp (u i), Set.mem_iUnion.mpr ⟨i, ψ, rfl⟩, hψ⟩
  choose y hy using fun q : S => D.toHall.mark_properties.2.1 (⟨q.val, q.property.2⟩ : D.Pt)
  have read (q : S) : D.eval (y q) = q.val := congrArg Sol.toRingHom (hy q)
  have regular (z : D.A) (hz : ∀ i, u i z ≠ 0) (q : S) : D.eval (y q) z ≠ 0 := by
    rw [read]
    obtain ⟨i, ψ, e⟩ := Set.mem_iUnion.mp q.property.1
    rw [← e, RingHom.comp_apply]
    exact (map_ne_zero_iff _ ψ.injective).mpr (hz i)
  refine ⟨S, hs.to_subtype, hn.to_subtype, y, regular x reg, regular r openAt, ?_⟩
  intro ψ i hψ
  exact ⟨⟨ψ.comp (u i), Set.mem_iUnion.mpr ⟨i, ψ, rfl⟩, hψ⟩, read _⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
