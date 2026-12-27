import SectionConjecture.LogBound.SeedEstimates.WindowSplit
import SectionConjecture.LogBound.SeedEstimates.VertexMinor
import SectionConjecture.LogBound.SeedEstimates.SampledBounds

/-!
# Read the selected minor on every sample of the moving plan

Here the map of flags is forced by the quotient or the inverse image in
the original plan. Both period bounds are on the same marked window.
The cost is polynomial at exp(S), where the sampling radius is exp(−S).
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push_le le_pull)
open ScalarCopy.Labels (columns)
open NodeFrame
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {I J : FI} {X : P → PointComparison I} {Y : P → PointComparison J}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ I}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ J}
    {f : Arrow R I J} {ag : f.agrees φ X Y} {W : Set P}

/-- The sampled quotient in the original Betti coordinates. -/
theorem Plan.atImage.sample {a : Plan φ I X F} {epi : Function.Surjective f.betti.mulVec}
    {l : a.Charts} {u : a.Curves} {t : MinorData I J}
    (est : a.atImage f ag epi l t u W) (hX : PeriodBound X W) (hY : PeriodBound Y W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M]
      [Fintype (columns I).E] [Fintype (columns J).E] [DecidableEq (columns J).E]
      (i : I.α ≃ (columns I).E) (j : J.α ≃ (columns J).E),
      (∀ x, ☆(⬡(i x) = x)) → (∀ x, ☆(⬡(j x) = x)) →
      ∀ (y : ★P) {S : ★ℝ} (z : ★ℂ), ☆(y ∈ W) → Huge S → cnorm z = sExp (-S) →
      SplitEpi (Poly (sExp S)) (asFlt ℂ (columns I).E ✧(a.read l u y z))
        (asFlt ℂ (columns J).E ✧((a.map f ag epi).read l u y z))
        ((f.betti.submatrix j.symm i.symm).map (Rat.castHom (★ℂ))) := by
  have split := (est.2 hX hY).split (f := f.betti) (fun _ _ _ _ => push_le.mp le_rfl)
  eventually M =>
  intro _ _ _ _ _ i j hi hj y S z hy hS radius
  have : Giant (sExp S) := ⟨hS.exp⟩
  obtain ⟨hn, small, cost⟩ := sampled_bounds hS radius
  exact ‡split i j hi hj (BoundLE.subpower.trans BoundLE.poly) y z hy hn small cost

/-- The sampled subobject in the original Betti coordinates. -/
theorem Plan.atInverse.sample {a : Plan φ J Y G} {mono : Function.Injective f.betti.mulVec}
    {l : a.Charts} {u : a.Curves} {t : MinorData J I}
    (est : a.atInverse f ag mono l t u W) (hX : PeriodBound X W) (hY : PeriodBound Y W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M]
      [Fintype (columns I).E] [Fintype (columns J).E] [DecidableEq (columns I).E]
      (i : I.α ≃ (columns I).E) (j : J.α ≃ (columns J).E),
      (∀ x, ☆(⬡(i x) = x)) → (∀ x, ☆(⬡(j x) = x)) →
      ∀ (y : ★P) {S : ★ℝ} (z : ★ℂ), ☆(y ∈ W) → Huge S → cnorm z = sExp (-S) →
      SplitMono (Poly (sExp S)) (asFlt ℂ (columns I).E ✧((a.comap f ag mono).read l u y z))
        (asFlt ℂ (columns J).E ✧(a.read l u y z))
        ((f.betti.submatrix j.symm i.symm).map (Rat.castHom (★ℂ))) := by
  have split := (est.2 hY hX).split (f := f.betti) (fun _ _ _ _ => le_pull.mp le_rfl)
  eventually M =>
  intro _ _ _ _ _ i j hi hj y S z hy hS radius
  have : Giant (sExp S) := ⟨hS.exp⟩
  obtain ⟨hn, small, cost⟩ := sampled_bounds hS radius
  exact ‡split j i hj hi (BoundLE.subpower.trans BoundLE.poly) y z hy hn small cost

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
