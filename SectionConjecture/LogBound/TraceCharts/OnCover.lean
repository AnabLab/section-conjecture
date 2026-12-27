import SectionConjecture.LogBound.PeriodBoxes.ConjugateBounds
import SectionConjecture.LogBound.TraceCharts.Principal

/-!
# Complex chart radii above the common trace domain

Trmark 443–462. Choose the cuts once, then fix the presentations
on their preimages. One constant works for all period coordinates,
depths and points of the finite covers, including conjugate sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes.Cut

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open Vertical Trace TraceRows TraceCharts

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (q : Origin A g) {ι : Type*} [Fintype ι] (V : ι → Cut A)
  (hg : 0 < g) (i : ι)

/-- Apply the principal chart estimate to a finite algebra on one
of the affine cuts. The specialization can be any point of the fibre. -/
theorem chart_radius {R : Type} [CommRing R]
    {f : Γ((model A).alg.X, (V i).locus) →+* R} (hf : f.Finite)
    {J : Type} [Fintype J] (T : J → Presentation R)
    (hd : 1 ∈ Ideal.span (Set.range fun j => (T j).d)) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
      ∀ φ : R →+* ℂ, (∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
        ((model A).alg.X.rawOf (V i).locus t)) → ∃ j, (T j).Solved C L φ := by
  let P (L : ℝ) (φ : R →+* ℂ) := ∃ (c : Coordinates A (2 * g)) (z : Space g),
    z ∈ ((divisors q V hg).sections c).region.domain L ∧
    ∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
      ((model A).alg.X.rawOf (V i).locus t)
  have hp : Growth P := by
    intro a
    obtain ⟨B, hB, h⟩ := algebra_le q V hg i hf a
    refine ⟨B, hB, fun L hL φ hφ => ?_⟩
    obtain ⟨c, z, hz, he⟩ := hφ
    exact h c L hL z hz φ he
  obtain ⟨C, hC, h⟩ := Presentation.cover hp T hd
  exact ⟨C, hC, fun c L hL z hz φ he => h L hL φ ⟨c, z, hz, he⟩⟩

/-- Evaluate sections on the entire open at the given complex lift. -/
def valueAt {Y : Scheme.{0}} {U : Y.Opens} (y : Y.pt ℂ) (hy : y.support ∈ U) :
    Γ(Y, U) →+* ℂ :=
  y.evalOs.comp (Y.germOs U y.support hy)

/-- The charts vary with the point but the exponent works on every
cover and every component. -/
theorem chart_radii {Y : ι → Scheme.{0}} (π : ∀ i, Y i ⟶ (model A).alg.X)
    (hπ : ∀ i, ((π i).app (V i).locus).hom.Finite)
    {J : ι → Type} [∀ i, Fintype (J i)]
    (T : ∀ i, J i → Presentation Γ(Y i, π i ⁻¹ᵁ (V i).locus))
    (hd : ∀ i, 1 ∈ Ideal.span (Set.range fun j => (T i j).d)) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
      ∀ i (y : (Y i).pt ℂ), (π i).pt y = ((model A).exp (base F ℂ) (q.lie z)).val →
        ∃ hv : y.support ∈ π i ⁻¹ᵁ (V i).locus, ∃ j, (T i j).Solved C L (valueAt y hv) := by
  choose B hb h using fun i => chart_radius q V hg i (hπ i) (T i) (hd i)
  have hs : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨1 + ∑ i, B i, by positivity, fun c L hL z hz i y hy => ?_⟩
  have hx : ((π i).pt y).support ∈ (V i).locus := hy.symm ▸ inside q V hg c hz i
  have hv : y.support ∈ π i ⁻¹ᵁ (V i).locus := hx
  obtain ⟨j, hj⟩ := h i c L hL z hz (valueAt y hv) (fun t => by
    rw [← hy, Scheme.pt.eval_def, Scheme.rawOf_apply _ _ hx, Scheme.pt.evalOs_pt]
    exact congrArg y.evalOs ((π i).mapOs_germOs _ y.support hx t).symm)
  exact ⟨hv, j, hj.mono hL
    ((Finset.single_le_sum (f := B) (fun j _ => (hb j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))⟩

/-- The finite algebra can also come from a cover defined over a
finite extension. Shrink on the ground model, allowing the centred
presentations to be fixed on the resulting affine cuts. The point
in the conclusion can lie above any embedding of the extension. -/
theorem conjugate_chart_radii {K : ι → Type} [∀ i, Field (K i)] {f : ∀ i, F →+* K i}
    (hf : ∀ i, (f i).Finite) {G : ∀ i, AGp (Sp (K i))}
    (a : ∀ i, AGp.Cart (Sp.map (f i)) (G i) (model A))
    (W : ∀ i, (G i).alg.X.Opens)
    (hW : ∀ i, (0 : (G i).ratPt).val.support ∈ W i)
    {Y : ι → Scheme.{0}} (π : ∀ i, Y i ⟶ (G i).alg.X)
    (hπ : ∀ i U, IsAffineOpen U → U ≤ W i → ((π i).app U).hom.Finite) :
    ∃ (V : ι → Cut A), (∀ i, (a i).alg.hom ⁻¹ᵁ (V i).locus ≤ W i) ∧
      ∀ (J : ι → Type) [∀ i, Fintype (J i)],
      ∀ T : ∀ i, J i → Presentation Γ(Y i, π i ⁻¹ᵁ ((a i).alg.hom ⁻¹ᵁ (V i).locus)),
      (∀ i, 1 ∈ Ideal.span (Set.range fun j => (T i j).d)) →
      ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
        ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
        ∀ i (y : (Y i).pt ℂ), (a i).alg.hom.pt ((π i).pt y) =
          ((model A).exp (base F ℂ) (q.lie z)).val →
          ∃ hv : y.support ∈ π i ⁻¹ᵁ ((a i).alg.hom ⁻¹ᵁ (V i).locus),
          ∃ j, (T i j).Solved C L (valueAt y hv) := by
  choose U hU hUW using fun i => shrink (hf i) (a i) (W i) (hW i)
  choose V hV using fun i => exists_le (hU i)
  have hw (i : ι) : (a i).alg.hom ⁻¹ᵁ (V i).locus ≤ W i := fun x hx => hUW i (hV i hx)
  refine ⟨V, hw, fun J _ T hd => chart_radii q V hg (fun i => π i ≫ (a i).alg.hom) ?_ T hd⟩
  intro i
  have : IsFinite (a i).alg.hom := MorphismProperty.of_isPullback (a i).alg.pb.flip
    (show IsFinite (Sp.map (f i)) from
      (IsFinite.SpecMap_iff (CommRingCat.ofHom (f i))).mpr (hf i))
  exact (hπ i _ ((V i).affine.preimage _) (hw i)).comp
    ((a i).alg.hom.finite_app _ (V i).affine)

end
end SectionConjecture.LogBound.PeriodBoxes.Cut
