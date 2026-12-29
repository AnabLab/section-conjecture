import SectionConjecture.LogBound.AbelianPanel.Extension
import SectionConjecture.LogBound.AbelianPanel.Additive

/-!
# Coordinates of forms from the abelian quotient

A cotangent vector gives the same linear combination of the absolute
de Rham basis and of the logarithmic coordinates.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt) {ι : Type} [Fintype ι]
    (b : Basis ι H.E E.total.ratLie) (φ : Dual H.E G.ratLie)

/-- Coordinates of the form pulled back by the vector extension projection. -/
def cotangent (j : ι) : H.E := φ (E.p.d _ (b j))

lemma cotangent_sum :
    ∑ j, cotangent E b φ j • b.coord j = φ.comp (E.p.d _) := by
  apply b.ext
  intro i
  classical
  simp [LinearMap.sum_apply, cotangent, Basis.coord_apply, Finsupp.single_apply]

lemma cotangent_eval (z : E.total.Lie (base H)) :
    ∑ j, algebraMap H.E ℂ (cotangent E b φ j) • extendDual (base H) (b.coord j) z =
      extendDual (base H) (φ.comp (E.p.d _)) z := by
  have he := congrArg (extendDual (base H)) (cotangent_sum E b φ)
  simpa only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply,
    LinearMap.smul_apply, base, Sp.toRingHom_pt] using DFunLike.congr_fun he z

variable {d : Basis ι H.E ((single G.alg).HN 1)}

lemma cotangent_absolute (h : G.AbVar)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)) :
    ∑ j, cotangent E b φ j • (single G.alg).fromN 1 (d j) = G.invariantD φ := by
  have := AGp.ExpTheory.assembled
  have := AGp.GeometryTheory.assembled
  have := Geo.Comparison.assembled
  simp only [hd, ← map_smul, ← map_sum, cotangent_sum]
  exact E.deRham_comp (algebraMap H.E ℂ) h.toGood φ

lemma cotangent_naive (h : G.AbVar)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)) :
    ∑ j, cotangent E b φ j • d j = invariantN φ := by
  have := Geo.Comparison.assembled
  apply (fromN_bijective (single G.alg) (algebraMap H.E ℂ) (fun _ => h.smooth) 1).1
  rw [fromN_invariantN, map_sum]
  simp only [map_smul]
  exact cotangent_absolute E b φ h hd

end SectionConjecture.LogBound.AbelianPanel
