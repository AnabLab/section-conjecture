import SectionConjecture.LogBound.TraceCharts.GraphField
import SectionConjecture.LogBound.TraceCharts.SeedLines

/-!
# One field of definition for all seed lines

Trmark 95–119, 189–209. The union of the finite tests on the zero
sections is taken before choosing any frame levels. Both lists use
one comparison of the translated cover, also for the seed lines of
the auxiliary source factors.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open CategoryTheory AlgebraicGeometry Limits Projection Projection.Geometry
open Counterexample.Coordinates

open scoped Classical
open IntermediateField

namespace SeedLines

variable {k : Type} [Field k] [CharZero k] {p₀ : ℕ} [Fact p₀.Prime]
  [Algebra k (PadicAlgCl p₀)] {G : AbVar k} (P₀ : Projector G p₀)
  {n N : ℕ} {V : Universal (target P₀) n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}
  {σ : k →+* ℂ} {O : OriginChart (target P₀)} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Type} [Fintype S]
  {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

/-- Agreement on one finite set gives agreement over every seed base. -/
theorem base_tests :
    ∃ t : Finset N₁, ∀ {Z : Type} [CommRing Z] [Algebra ℚ Z] (x y : N₁ →+* Z),
      (∀ c ∈ t, x c = y c) → ∀ i, x.comp (a.coverBase i) = y.comp (a.coverBase i) := by
  choose s hs using fun i => rational_tests (a.line i).M.A
  let b (i : S) := (C.P.fromSpread B.ring).comp (a.line i).M.A.incl
  refine ⟨Finset.univ.biUnion (fun i => (s i).image (b i)), fun {Z} _ _ x y h i => ?_⟩
  have hb : x.comp (b i) = y.comp (b i) :=
    hs i _ _ fun c hc => h (b i c) (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hc⟩)
  exact congrArg (fun f : (a.line i).M.A.R →+* Z => f.comp (a.line i).M.D.ev) hb

variable [Algebra.IsAlgebraic ℚ k]

local notation "π₀" => pullback.fst P₀.A.sch.hom (ground P₀)

/-- The chosen field covers the projected coordinates, the original lifts,
and the joint scalar change preserving all the moving chart bases. -/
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
          (∀ g : k ≃+* k, (∀ c ∈ t, g c = c) →
            ∀ u : Sol C.P.zeroPoint N₁, ∀ i, g.toRingHom.comp (u.toRingHom.comp (a.coverBase i)) =
              u.toRingHom.comp (a.coverBase i)) ∧
          ∀ g : k ≃+* k, (∀ c ∈ t, g c = c) →
            ∃ (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
              (∀ c, f (algebraMap k R₁ c) = algebraMap k R₁ (g.symm c)) ∧
              (∀ c ∈ s₀, f (algebraMap O.R R₁ c) = algebraMap O.R R₁ c) ∧
              (∀ i, j.toRingHom.comp (a.coverBase i) = a.coverBase i) ∧
              ∀ c, j (algebraMap R₁ N₁ c) = algebraMap R₁ N₁ (f c) := by
  obtain ⟨s₀, hs₀⟩ := projection_tests P₀ O AV.Plot.finite_tests
  obtain ⟨w, hw⟩ := a.base_tests P₀
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol C.P.zeroPoint N₁) := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let := Fintype.ofFinite (Sol C.P.zeroPoint N₁)
  let v := (Finset.univ ×ˢ w).image (fun z : Sol C.P.zeroPoint N₁ × N₁ => z.1 z.2)
  have : Algebra.FiniteType k R₁ := Algebra.FiniteType.trans (S := O.R) inferInstance inferInstance
  have := C.P.finite B.ring
  have : Algebra.FiniteType k N₁ := Algebra.FiniteType.trans (S := R₁) inferInstance inferInstance
  obtain ⟨t, ht⟩ := RebasePoints.diagram (k := k) (s₀.image (algebraMap O.R R₁)) w
  let E := adjoin ℚ (↑(t ∪ v) : Set k)
  have : FiniteDimensional ℚ E :=
    finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  refine ⟨K₀ ⊔ E, le_sup_left, finiteDimensional_sup _ _, s₀, hs₀, t ∪ v, ?_, ?_, ?_⟩
  · exact fun c hc => (show E ≤ K₀ ⊔ E from le_sup_right) (subset_adjoin ℚ _ hc)
  · intro g hg u
    exact hw (g.toRingHom.comp u.toRingHom) u.toRingHom fun c hc =>
      hg _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(u, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩))
  · intro g hg
    obtain ⟨f, j, hf, hf', hj, he⟩ :=
      ht g.symm (fun c hc => g.symm_apply_eq.mpr (hg c (Finset.mem_union_left _ hc)).symm)
    let : Algebra ℚ N₁ := ((algebraMap k N₁).comp (algebraMap ℚ k)).toAlgebra
    exact ⟨f, j, hf, fun c hc => hf' _ (Finset.mem_image_of_mem _ hc),
      hw j.toRingHom (RingHom.id _) hj, he⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
