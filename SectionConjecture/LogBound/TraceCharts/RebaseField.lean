import SectionConjecture.LogBound.TraceCharts.RebaseCover

/-!
# A field fixed before drawing the packet

Include the coefficients for both descent comparisons in a single
finite extension of an arbitrarily prescribed field. The translated
cover and its rational chart suffice, independently of the level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

open IntermediateField

variable [Algebra.IsAlgebraic ℚ k]

/-- A single finite field accounts for the origin lifts and the
whole comparison over the given projection tests. -/
theorem level_field (s₀ : Finset O.R) (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀] :
    ∃ D : IntermediateField ℚ k, K₀ ≤ D ∧ FiniteDimensional ℚ D ∧
      ∃ t : Finset k, (∀ a ∈ t, a ∈ D) ∧
        (∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
          ∀ u : Sol C.P.zeroPoint N₁, g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
            u.toRingHom.comp R.coverBase) ∧
        ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
          ∃ (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
            (∀ c, f (algebraMap k R₁ c) = algebraMap k R₁ (g.symm c)) ∧
            (∀ a ∈ s₀, f (algebraMap O.R R₁ a) = algebraMap O.R R₁ a) ∧
            j.toRingHom.comp ((C.P.fromSpread B.ring).comp R.M.A.incl) =
              (C.P.fromSpread B.ring).comp R.M.A.incl ∧
            j.toRingHom.comp R.coverBase = R.coverBase ∧
            ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (f a) := by
  classical
  obtain ⟨s, hs⟩ := R.origin_test
  obtain ⟨t, ht⟩ := R.cover_maps s₀
  let L := adjoin ℚ (↑(s ∪ t) : Set k)
  have : FiniteDimensional ℚ L :=
    finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨K₀ ⊔ L, le_sup_left, finiteDimensional_sup _ _, s ∪ t, ?_, ?_, ?_⟩
  · intro a ha
    exact (show L ≤ K₀ ⊔ L from le_sup_right) (subset_adjoin ℚ _ ha)
  · exact fun g hg => hs g (fun a ha => hg a (Finset.mem_union_left _ ha))
  · exact fun g hg => ht g (fun a ha => hg a (Finset.mem_union_right _ ha))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
