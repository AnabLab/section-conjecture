import SectionConjecture.LogBound.SeedEstimates.DeskReturnTests
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Uniform desk tests over algebraic fibres

Each evaluation of the finitely generated desk in an algebraic field
has only finitely many restrictions at infinity. Collect the tests
before fixing the place and the index of the lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems PeriodFlags
open OAI.NumberTheory.RankCircuits.EC

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)
    {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem finite_desk_places (g : D.A →+* k) :
    (Set.range fun ψ : k →+* ℂ => ψ.comp g).Finite := by
  let : Algebra.FiniteType ℚ D.A :=
    Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance
  let f := g.toRatAlgHom
  have : Algebra.FiniteType ℚ f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.IsIntegral ℚ f.range := .of_injective f.range.val Subtype.val_injective
  have : Module.Finite ℚ f.range := Algebra.IsIntegral.finite
  refine (Set.finite_range fun p : f.range →ₐ[ℚ] ℂ => (p.comp f.rangeRestrict).toRingHom).subset ?_
  rintro _ ⟨ψ, rfl⟩
  exact ⟨ψ.toRatAlgHom.comp f.range.val, rfl⟩

set_option maxHeartbeats 400000 in
theorem uniform_return_tests :
    ∃ s : D.A, s ≠ 0 ∧
      ∀ {J : Type} [Finite J] (u : J → D.A →+* k), (∀ j, u j s ≠ 0) →
      ∃ (T : Finset D.A) (δ : ℝ), 0 < δ ∧
        ∀ (j : J) (ψ : k →+* ℂ) (p q : D.A →+* ℂ),
          (∀ a ∈ T, dist (p a) (ψ (u j a)) < δ) →
          (∀ a ∈ T, dist (q a) (ψ (u j a)) < δ) →
          (∀ i, p (c.entry (.inl i)) = q (c.entry (.inl i))) → p = q := by
  classical
  obtain ⟨s, hs, test⟩ := c.return_tests
  refine ⟨s, hs, ?_⟩
  intro J _ u hu
  let V := ⋃ j, Set.range fun ψ : k →+* ℂ => ψ.comp (u j)
  have hv : V.Finite := Set.finite_iUnion fun j => finite_desk_places (D := D) (u j)
  letI : Fintype V := hv.fintype
  have hn (v : V) : v.val s ≠ 0 := by
    obtain ⟨v, hv'⟩ := v
    obtain ⟨j, ψ, rfl⟩ := Set.mem_iUnion.mp hv'
    exact (map_ne_zero_iff _ ψ.injective).mpr (hu j)
  choose T δ pos good using fun v : V => test v.val (hn v)
  obtain ⟨ε, hε, le⟩ := World.exists_pos_lt pos
  refine ⟨Finset.univ.biUnion T, ε, hε, fun j ψ p q hp hq he => ?_⟩
  let v : V := ⟨ψ.comp (u j), Set.mem_iUnion.mpr ⟨j, ψ, rfl⟩⟩
  exact good v p q
    (fun b hb => (hp b (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hb⟩)).trans (le v))
    (fun b hb => (hq b (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hb⟩)).trans (le v)) he

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
