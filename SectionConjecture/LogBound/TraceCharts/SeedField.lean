import SectionConjecture.LogBound.TraceCharts.GraphField
import SectionConjecture.LogBound.TraceCharts.SeedLines

/-!
# One field for the lines of all seeds

Trmark 95–119 and 189–209, for the seeds of any rank. `BlockModel.graph_field` gives, for
one block model, a finite field whose automorphisms fix the central base at the origin and
lift to the localization and the translated cover, fixing the rational moving chart. For the
finite family of seed lines on one translated cover (`SeedLines`) one field does this for all
seeds at once: the automorphism `g` lifts to ONE pair `(f, j)` on the common localization
`Localization.Away r.P.d` and the common cover `r.P.Cover B.ring`, which fixes the moving charts
and central bases of every seed. Separate witnesses per seed would give a lift per seed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open CategoryTheory AlgebraicGeometry Limits Projection Projection.Geometry
open Counterexample.Coordinates
open IntermediateField
open scoped Classical

/-- A rational chart is determined, among maps into a `ℚ`-algebra, by finitely many values
(as in `RebaseCover`). -/
private theorem rational_tests {k E : Type} [Field k] [CharZero k] [CommRing E]
    {d : ℕ} {a : MvPolynomial (Fin d) k →+* E} (W : RationalChart a) :
    ∃ s : Finset W.R, ∀ {Z : Type} [CommRing Z] [Algebra ℚ Z] (x y : W.R →+* Z),
      (∀ a ∈ s, x a = y a) → x = y := by
  let A := MvPolynomial (Fin d) ℚ
  let : Algebra A W.R := W.chart.toAlgebra
  have : Algebra.Etale A W.R := W.etale
  let : Algebra ℚ W.R := (W.chart.comp (algebraMap ℚ A)).toAlgebra
  have : IsScalarTower ℚ A W.R := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType ℚ W.R := Algebra.FiniteType.trans (S := A)
    inferInstance inferInstance
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := W.R)
  refine ⟨s, fun {Z} _ _ x y h => ?_⟩
  have he : x.toRatAlgHom = y.toRatAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs (fun a ha => h a ha)
  exact congrArg AlgHom.toRingHom he

variable {k : Type} [Field k] [CharZero k] {p₀ : ℕ} [Fact p₀.Prime]
  [Algebra k (PadicAlgCl p₀)] {G : AbVar k} (P₀ : Projector G p₀)
  {n N : ℕ} {V : Universal (target P₀) n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {Seed : Type} {J I H : Seed → Type}
  {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {σ : k →+* ℂ} {O : OriginChart (target P₀)} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R}

namespace SeedLines

variable [Finite Seed] {r : (Centre.Paths.jointPaths D).OnCover s z σ} (Ls : SeedLines r)

local notation "π₀" => pullback.fst P₀.A.sch.hom (ground P₀)
local notation "N₁" => r.P.Cover B.ring
local notation "R₁" => Localization.Away r.P.d

variable [Algebra.IsAlgebraic ℚ k]

/-- **One field for all seeds.** One finite extension `D` of `K₀`, the projection tests of
the chart, and one finite set `t` of constants in `D`. Every automorphism fixing `t` fixes the
central base of every seed at the origin, and lifts to one automorphism `f` of the common
localization and one `j` of the common translated cover, fixing the projection tests, the
rational moving chart and the central base of every seed. -/
theorem joint_field (K₀ : IntermediateField ℚ k) [FiniteDimensional ℚ K₀] :
    ∃ D : IntermediateField ℚ k, K₀ ≤ D ∧ FiniteDimensional ℚ D ∧
      ∃ s₀ : Finset O.R,
        (∀ (u v : O.R →+* ℂ),
          (u.comp (algebraMap k O.R)).comp P₀.incl =
            (v.comp (algebraMap k O.R)).comp P₀.incl →
          (∀ z ∈ s₀, u z = v z) →
          Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
            Spec.map (CommRingCat.ofHom v) ≫ O.emb ≫ π₀) ∧
        ∃ t : Finset k, (∀ a ∈ t, a ∈ D) ∧
          (∀ g : k ≃+* k, (∀ a ∈ t, g a = a) → ∀ τ : Seed, ∀ u : Sol r.P.zeroPoint N₁,
            g.toRingHom.comp (u.toRingHom.comp (Ls.coverBase τ)) =
              u.toRingHom.comp (Ls.coverBase τ)) ∧
          ∀ g : k ≃+* k, (∀ a ∈ t, g a = a) →
            ∃ (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
              (∀ c, f (algebraMap k R₁ c) = algebraMap k R₁ (g.symm c)) ∧
              (∀ a ∈ s₀, f (algebraMap O.R R₁ a) = algebraMap O.R R₁ a) ∧
              (∀ τ : Seed, j.toRingHom.comp ((r.P.fromSpread B.ring).comp (Ls.line τ).M.A.incl) =
                (r.P.fromSpread B.ring).comp (Ls.line τ).M.A.incl) ∧
              (∀ τ : Seed, j.toRingHom.comp (Ls.coverBase τ) = Ls.coverBase τ) ∧
              ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (f a) := by
  let := Fintype.ofFinite Seed
  obtain ⟨s₀, hs₀⟩ := projection_tests P₀ O AV.Plot.finite_tests
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol r.P.zeroPoint N₁) := Finite.of_equiv _ (r.P.fibreEquiv B.ring).symm
  let := Fintype.ofFinite (Sol r.P.zeroPoint N₁)
  have : Algebra.FiniteType k R₁ := Algebra.FiniteType.trans (S := O.R) inferInstance inferInstance
  have := r.P.finite B.ring
  have : Algebra.FiniteType k N₁ := Algebra.FiniteType.trans (S := R₁) inferInstance inferInstance
  choose st hst using fun τ => rational_tests (Ls.line τ).M.A
  let b := fun τ : Seed => (r.P.fromSpread B.ring).comp (Ls.line τ).M.A.incl
  let t₁ : Finset k := Finset.univ.biUnion fun τ =>
    (Finset.univ ×ˢ st τ).image fun x : Sol r.P.zeroPoint N₁ × (Ls.line τ).M.A.R => x.1 (b τ x.2)
  let u₁ : Finset N₁ := Finset.univ.biUnion fun τ => (st τ).image (b τ)
  obtain ⟨t₂, ht₂⟩ := RebasePoints.diagram (k := k) (s₀.image (algebraMap O.R R₁)) u₁
  let F₁ := adjoin ℚ (↑(t₁ ∪ t₂) : Set k)
  have : FiniteDimensional ℚ F₁ :=
    finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨K₀ ⊔ F₁, le_sup_left, finiteDimensional_sup _ _, s₀, fun u v h hz => hs₀ u v h hz,
    t₁ ∪ t₂, fun a ha => (show F₁ ≤ K₀ ⊔ F₁ from le_sup_right) (subset_adjoin ℚ _ ha), ?_, ?_⟩
  · intro g hg τ u
    have hb : g.toRingHom.comp (u.toRingHom.comp (b τ)) = u.toRingHom.comp (b τ) :=
      hst τ _ _ fun a ha => hg _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨τ, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨(u, a), Finset.mem_product.mpr ⟨Finset.mem_univ u, ha⟩, rfl⟩⟩))
    exact congrArg (fun f : (Ls.line τ).M.A.R →+* k => f.comp (Ls.line τ).M.D.ev) hb
  · intro g hg
    obtain ⟨f, j, hf, hf', hj, he⟩ :=
      ht₂ g.symm (fun a ha => g.symm_apply_eq.mpr (hg a (Finset.mem_union_right _ ha)).symm)
    let : Algebra ℚ N₁ := ((algebraMap k N₁).comp (algebraMap ℚ k)).toAlgebra
    have hb : ∀ τ, j.toRingHom.comp (b τ) = b τ := fun τ =>
      hst τ _ _ fun a ha => hj _ (Finset.mem_biUnion.mpr
        ⟨τ, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩)
    refine ⟨f, j, hf, fun a ha => hf' _ (Finset.mem_image_of_mem _ ha), hb, fun τ => ?_, he⟩
    exact congrArg (fun f : (Ls.line τ).M.A.R →+* N₁ => f.comp (Ls.line τ).M.D.ev) (hb τ)

end SeedLines

end SectionConjecture.LogBound.TraceCharts
