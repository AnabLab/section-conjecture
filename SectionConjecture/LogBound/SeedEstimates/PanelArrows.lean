import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Reading the actual panel morphisms of an ordinary construction

For #2721 and #3911, before specialization. The ordinary morphism is a
`LogPanelMap` on one marked chart. Its de Rham matrix is pulled to the
coefficient algebra of the chart, with the same rational Betti matrix.
The test for rank may use the generic point. The marked comparison and
weight equalities must hold at every nominated return.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Function

variable {R P : Type} [CommRing R] {H : Hall} {i j : FI}
  {U : LogPanel H i} {V : LogPanel H j}
  {φ : P → R →+* ℂ} {K : Type} [Field K]

/-- Only the coefficient algebra changes. -/
def Arrow.over {A : Type} [CommRing A] (a : Arrow A i j) (χ : A →+* R) : Arrow R i j :=
  ⟨a.dr.map χ, a.betti⟩

/-- Obtain the exact `Arrow.agrees` of `Plan.map` and `Plan.comap` along the
chosen chart, including both motions and the ordinary logarithm. -/
theorem Arrow.OverAgrees (a : Arrow H.A i j) (χ : H.A →+* R) (m : P → EmbeddingReturn H) :
  U.LogPanelMap V a.betti a.dr →
  (∀ p, (φ p).comp χ = H.eval (m p).y) →
    (a.over χ).agrees φ (fun p => U.shot (m p)) (fun p => V.shot (m p)) := by
  intro h e p
  change (U.shot (m p)).Agree (V.shot (m p)) a.betti (a.dr.map ((φ p).comp χ))
  rw [e p]
  exact h.agree (m p)

attribute [local instance] Clarity.holds

/-- From the generic de Rham epi obtain both the Betti epi and the
actual marked weight equality required at an image vertex. -/
theorem Arrow.StrictEpi (a : Arrow H.A i j) (x : H.A →+* K) (m : P → EmbeddingReturn H)
    (W : ModuleFlag ℚ i) :
  U.LogPanelMap V a.betti a.dr →
  Surjective (a.dr.map x).mulVec →
  WeightAt (fun p => U.shot (m p)) W →
    Surjective a.betti.mulVec ∧ WeightAt (fun p => V.shot (m p)) (W.map a.betti) := by
  intro h rank hw
  have surj : Surjective a.betti.mulVec := by
    obtain ⟨f, hb, hd⟩ := h.panel
    rw [← hb]
    rw [← hd] at rank
    exact (f.dR_surj x).mpr rank
  refine ⟨surj, fun p k => ?_⟩
  have e : W.vecScale (Rat.castHom ℂ) = U.weight (m p).y := funext (hw p)
  rw [ModuleFlag.scale_map, e]
  exact congrFun (h.epi surj (m p).y).2 k

/-- From the generic de Rham mono obtain the corresponding Betti and
weight statements for an inverse image. -/
theorem Arrow.StrictMono (a : Arrow H.A i j) (x : H.A →+* K) (m : P → EmbeddingReturn H)
    (W : ModuleFlag ℚ j) :
  U.LogPanelMap V a.betti a.dr →
  Injective (a.dr.map x).mulVec →
  WeightAt (fun p => V.shot (m p)) W →
    Injective a.betti.mulVec ∧ WeightAt (fun p => U.shot (m p)) (W.comap a.betti) := by
  intro h rank hw
  have inj : Injective a.betti.mulVec := by
    obtain ⟨f, hb, hd⟩ := h.panel
    rw [← hb]
    rw [← hd] at rank
    exact (f.dR_inj x).mpr rank
  refine ⟨inj, fun p k => ?_⟩
  have e : W.vecScale (Rat.castHom ℂ) = V.weight (m p).y := funext (hw p)
  rw [ModuleFlag.scale_comap, e]
  exact congrFun (h.mono inj (m p).y).2 k

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
