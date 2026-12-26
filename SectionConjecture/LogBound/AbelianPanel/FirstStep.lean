import SectionConjecture.LogBound.AbelianPanel.Cotangent
import SectionConjecture.LogBound.AbelianPanel.Logarithm
import SectionConjecture.LogBound.AbelianPanel.Naturality
import SectionConjecture.LogBound.AbelianPanel.PeriodExt
import SectionConjecture.LogBound.AbelianPanel.InvariantSteps

/-!
# The distinguished relative lift of a form on the abelian quotient

The lift with coordinates given by the projection has the right restriction.
Its path integral agrees with the canonical relative invariant class because
both are computed on the same vector extension, with the same logarithm.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}

namespace Framed

variable {Y : G.pt (Sp.pt (algebraMap H.E H.A))} (F : Framed Y a d)

/-- Lift a ground combination using only the nondistinguished coordinates. -/
def combine (r : ι → H.E) : (relative Y).HN 1 :=
  ∑ j, algebraMap H.E H.A (r j) • F.c (.inr j)

lemma combine_restrict (r : ι → H.E) (φ : Dual H.E G.ratLie)
    (hr : ∑ j, r j • d j = invariantN φ) :
    restrictN (sectionOf G 0) (sectionOf G Y) (F.combine r) =
      restrictN (sectionOf G 0) (sectionOf G Y) (relativeInvariant φ Y) := by
  rw [combine, restrict_relativeInvariant, ← hr]
  simp only [map_sum, map_smul, F.restN, LinearMap.map_smulₛₗ]

lemma combine_period (r : ι → H.E) (v : H.Mark) :
    betti (pt := Sp.pt (H.eval v)) (F.m.b v)
      ((F.P.P v).val *ᵥ Sum.elim (fun _ => 0) (fun j => algebraMap H.E ℂ (r j))) =
        (relative Y).periodN (H.eval v) 1 (F.combine r) := by
  have hp := FitsPeriod.expresses (s := H.eval v) (b := F.m.b v) (d := F.c)
    (P := F.P.P v) (F.frame.period v)
  refine (hp.mulVec (Sum.elim (fun _ => 0) (fun j => algebraMap H.E ℂ (r j)))).symm.trans ?_
  have he (j : ι) : H.eval v (algebraMap H.E H.A (r j)) = algebraMap H.E ℂ (r j) :=
    (H.loc v).commutes' (r j)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    zero_smul, zero_add, combine, map_sum, LinearMap.map_smulₛₗ, he, Function.comp_apply]

lemma combine_read (r : ι → H.E) (v : H.Mark)
    (q : (relative Y).HB (Sp.pt (H.eval v)) ℂ 1 →ₗ[ℂ] ℂ) (x : ι → ℂ)
    (hq : ∀ j, q ((relative Y).periodN (H.eval v) 1 (F.c (.inr j))) = x j) :
    q ((relative Y).periodN (H.eval v) 1 (F.combine r)) =
      ∑ j, algebraMap H.E ℂ (r j) • x j := by
  have he (t : H.E) : H.eval v (algebraMap H.E H.A t) = algebraMap H.E ℂ t :=
    (H.loc v).commutes' t
  simp only [combine, map_sum, LinearMap.map_smulₛₗ, map_smul, he, hq]

end Framed

variable (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (F : Framed (E.p.pt _ Z) a d) (b : Basis ι H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j))
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (b.coord j) Z)

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

private lemma pull_cotangent (φ : Dual H.E G.ratLie) :
    pullN 1 (extensionMap E Z) (relativeInvariant φ (E.p.pt _ Z)) =
      relativeInvariant (φ.comp (E.p.d _)) Z := by
  unfold extensionMap
  exact pull_relativeInvariant E.p φ Z

private lemma logRead_first [ExpTheory] (h : G.AbVar)
    (v : H.Mark) (z : E.total.Lie (base H)) (hz : E.total.exp (base H) z = atMark E.total Z v) :
    logRead E Z v z hz ℂ ((relative (E.p.pt _ Z)).periodN (H.eval v) 1 (F.c (.inl ()))) = 1 := by
  rw [← F.cast_first h v]
  refine (TwoMarks.reading_cast (extensionMap E Z) (fieldAlong Z (H.eval v))
    (logRoute v Z z hz) (F.m.b v (.inl ()))).trans ?_
  rw [F.first_at h v]
  exact (congrArg (algebraMap ℚ ℂ) (logRead_unit E Z v z hz)).trans (map_one _)

set_option maxHeartbeats 400000 in
include hd hc in
/-- Each cotangent vector of the abelian quotient gives a relative Hodge vector
with vanishing boundary coordinate in the calibrated de Rham frame. -/
theorem cotangent_mem [ExpTheory] (h : G.AbVar) (hb : E.total.Balanced (base H))
    (v : H.Mark) (z : E.total.Lie (base H)) (hz : E.total.exp (base H) z = atMark E.total Z v)
    (φ : Dual H.E G.ratLie) :
    (F.P.P v).val *ᵥ Sum.elim (fun _ => 0)
      (fun j => algebraMap H.E ℂ (cotangent E b φ j)) ∈ (F.P.fiber v).F 1 := by
  apply F.mem_F_of_period h φ v
  rw [F.combine_period]
  apply F.period_ext h v (logRead E Z v z hz ℂ) (logRead_first E Z F h v z hz)
    (F.combine_restrict _ φ (cotangent_naive E b φ h hd))
  · have hf := logRead_period E Z v z hz h hb (φ.comp (E.p.d _))
      _ (pull_cotangent E Z φ)
    refine Eq.trans ?_ ((cotangent_eval E b φ z).trans hf.symm)
    exact F.combine_read (cotangent E b φ) v (logRead E Z v z hz ℂ)
      (fun j => extendDual (base H) (b.coord j) z)
      (fun j => logRead_period E Z v z hz h hb _ _ (hc j))

end SectionConjecture.LogBound.AbelianPanel
