import SectionConjecture.AbelianVarieties.PlotTests
import SectionConjecture.LogBound.TraceCharts.RebaseField
import SectionConjecture.LogBound.TraceCharts.ProjectionTests
import SectionConjecture.LogBound.TraceCharts.RoomPrice
import SectionConjecture.LogBound.MarkedCharts.RoomPolydisk

/-!
# The field and room estimates for the projected cover

The field is chosen from the algebraic chart, the projection
and the translated cover before drawing the packet. Convergence
holds separately at the resulting rooms at every embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open CategoryTheory AlgebraicGeometry Limits Projection Projection.Geometry
open Counterexample.Coordinates

namespace BlockModel

/-- The small disks used to rebase a ray are available for all
the algebraic markings of both lists. -/
theorem roomRadii : RoomRadii := by
  intro S M U L τ
  exact MarkedCharts.Convergence.room_polydisk L τ

variable {k : Type} [Field k] [CharZero k] {p₀ : ℕ} [Fact p₀.Prime]
  [Algebra k (PadicAlgCl p₀)] {G : AbVar k} (P₀ : Projector G p₀)
  {n N : ℕ} {V : Universal (target P₀) n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart (target P₀)} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

open IntermediateField

variable [Algebra.IsAlgebraic ℚ k]

local notation "π₀" => pullback.fst P₀.A.sch.hom (ground P₀)

/-- The two tests in `label_graph` and the origin test in
`label_walk` use one prior finite extension. -/
theorem graph_field (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀] :
    ∃ D : IntermediateField ℚ k, K₀ ≤ D ∧ FiniteDimensional ℚ D ∧
      ∃ s₀ : Finset O.R,
        (∀ (u v : O.R →+* ℂ),
          (u.comp (algebraMap k O.R)).comp P₀.incl =
            (v.comp (algebraMap k O.R)).comp P₀.incl →
          (∀ z ∈ s₀, u z = v z) →
          Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
            Spec.map (CommRingCat.ofHom v) ≫ O.emb ≫ π₀) ∧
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
  obtain ⟨s, hs⟩ := projection_tests P₀ O AV.Plot.finite_tests
  obtain ⟨D, le, hf, t, ht⟩ := R.level_field s K₀
  exact ⟨D, le, hf, s, hs, t, ht⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
