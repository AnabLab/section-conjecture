import SectionConjecture.LogBound.SeedCategory.DetectsOn
import SectionConjecture.LogBound.SeedEstimates.Puncture
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentResidue

/-!
# Scalar detection at one ordinary mark

Part of #2721, doubt 2 of #3672. Use the detector of
GeometricDetection/HodgeDetectors.lean 34–71 at the given mark.
The constant ray supplies the centre and the unit ray supplies the
punctured germ. The two flag comparisons are in the same Betti frame.
The coefficient map may be the embedding `D.val` of a Desk at its
generic mark. Only the field embedding into ℂ must be injective.

The rank statement is #3936 on #3924. Its use is confined to the
punctured germ. Obtaining the analytic frame and the two comparisons
from the given formal transports is a separate input.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pinned

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection HodgeMetric Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree (laurentMatrix)
open Filter Topology
open scoped LaurentSeries

open Matrix Groups

/-- Transfer both operator equations and every tested Laurent flag to one
Betti frame. The residue square may have a nonzero scalar factor. -/
private theorem detectsOn_of_laurent_scan
    {n k K : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Field K]
    {T : Set K} {C : Matrix n n K} {π : Matrix k n K} {F : K → ModuleFlag K⸨X⸩ n} {m : ℤ}
    (σ : K →+* ℂ) (P : GL n ℂ) (Q : GL k ℂ) (N : Matrix n n ℂ) (β : Matrix k n ℂ)
    (pn : ∃ t : ℂ, t ≠ 0 ∧ P.val * C.map σ = t • (N * P.val))
    (sq : β * P.val = Q.val * π.map σ)
    (scan : ∀ (B : Matrix n n ℂ) (A : Matrix k k ℂ), B * N = 0 → β * B = A * β →
      (∀ r ∈ T, LossMod (castL N)
        (((F r).vecScale (LaurentSeries.mapHom σ)).map (castL P.val)) m (castL B)) →
      ∃ a : ℂ, A = a • (1 : Matrix k k ℂ)) :
    DetectsOn T C π F m := by
  intro H D h0 h1 loss
  let B := P.val * H.map σ * (P⁻¹).val
  let A := Q.val * D.map σ * (Q⁻¹).val
  have bp : B * P.val = P.val * H.map σ := by
    unfold B
    rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
  have aq : A * Q.val = Q.val * D.map σ := by
    unfold A
    rw [Matrix.mul_assoc, Q.inv_mul, Matrix.mul_one]
  clear_value A B
  obtain ⟨t, ne, tn⟩ := pn
  have bn : B * N = 0 := by
    apply P.isUnit.mul_right_cancel
    rw [Matrix.zero_mul, Matrix.mul_assoc, ← smul_eq_zero_iff_right ne,
      ← Matrix.mul_smul, ← tn, ← Matrix.mul_assoc, bp, Matrix.mul_assoc,
      ← Matrix.map_mul, h0]
    simp
  have sq' : β * B = A * β := by
    apply mat_cancel_right (msurj_gl P)
    rw [Matrix.mul_assoc, bp, ← Matrix.mul_assoc β, sq, Matrix.mul_assoc,
      ← Matrix.map_mul, h1, Matrix.map_mul, ← Matrix.mul_assoc, ← aq,
      Matrix.mul_assoc, Matrix.mul_assoc, sq]
  have tn' : castL P.val * castL (C.map σ) = castL N * castL (t • P.val) := by
    simp only [castL, ← Matrix.map_mul, tn, Matrix.mul_smul]
  have bp' : castL B * castL P.val = castL P.val * castL (H.map σ) := by
    simp only [castL, ← Matrix.map_mul, bp]
  obtain ⟨a, e⟩ := scan B A bn sq' fun r hr => by
    have h : LossMod (castL (C.map σ)) ((F r).vecScale (LaurentSeries.mapHom σ))
        m (castL (H.map σ)) := by
      rw [castL_map, castL_map]
      exact (LossMod.scale (LaurentSeries.mapHom σ)).mpr (loss r hr)
    exact h.rotate tn' bp'
  apply liftScalar σ D a
  apply Q.isUnit.mul_left_cancel
  rw [← aq, e, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

variable [Tangent.Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [DecidableEq ι] [Fintype ι] {B : BoundaryPair E ι}
  {S : Hall} {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
  {j : Pass S B.D} {b : NearbyMark B}
  {V : Panel 2 S k} {W : PeriodVariation B n} {c : BoundaryVariation b W}
  {K : Type} [Field K] [CharZero K]

/-- Scalar detection over the generic field. Supply the preceding
punctured-loss implication for the frame on the unit ray. The constant
ray at the same marked origin gives the missing step at zero. -/
theorem detectsOn_of_germ (m : ℕ) (π : (c.panel.pull j).Map V) (G : VariationBase B) (u t : ι)
    (s : S.Mark) (ρ : S.A →+* K) (σ : K →+* ℂ) (F : K → ModuleFlag K⸨X⸩ n)
    (lossRay : ∀ (A : ℂ → Matrix n n ℂ) (d : n → ℤ),
      (∀ i l, AnalyticAt ℂ (fun z => A z i l) 0) →
      ∀ (N H : Matrix n n ℂ) (r : ℤ),
        LossMod (castL N) (framed (laurentMatrix A) d) r (castL H) →
        ∀ᶠ z in 𝓝[≠] (0 : ℂ), LossMod N (framed (A z) d) r H) :
  HodgeTest m G u t π → σ.comp ρ = S.eval s →
  let y := j.lift s
  let betti := fun r : K =>
    ((F r).vecScale (LaurentSeries.mapHom σ)).map (castL (c.P y).val)
  ∀ (a : ℂ → B.D.Mark), a 0 = y →
    (∀ᶠ z in 𝓝 0, ContinuousAt a z ∧
      center B (a z) = center B y + z • Pi.single t 1) →
    ∀ (A : ℂ → Matrix n n ℂ) (d : n → ℤ),
      (∀ i l, AnalyticAt ℂ (fun z => A z i l) 0) →
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), (c.fiber (a z)).F = framed (A z) d) →
      betti 0 = ModuleFlag.vecScale (algebraMap ℂ ℂ⸨X⸩) (c.fiber y).F →
      betti 1 = framed (laurentMatrix A) d →
      DetectsOn {0, 1} ((pulledResidue j W).map ρ) (π.dR.map ρ) F m := by
  intro test mark y betti a ha germ A d anal comp zero one
  refine detectsOn_of_laurent_scan σ (c.P y) (V.P s) c.nc
    (π.β.map (algebraMap ℚ ℂ)) ?_ ?_ ?_
  · refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹, inv_ne_zero ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    · rw [Matrix.map_map, ← RingHom.coe_comp, mark, ← Matrix.smul_mul]
      exact pulledResidue_spin j c s
  · rw [Matrix.map_map, ← RingHom.coe_comp, mark]
    exact (π.comm s).symm
  intro H D hn hπ loss
  refine test.scalarTest s a ha germ H D hn hπ ?_
  have centerLoss : LossMod c.nc (c.fiber (a 0)).F m H := by
    rw [ha]
    apply (LossMod.scale (algebraMap ℂ ℂ⸨X⸩)).mp
    rw [← zero]
    exact loss 0 (by simp)
  have rayLoss : LossMod (castL c.nc) (framed (laurentMatrix A) d) m (castL H) := by
    rw [← one]
    exact loss 1 (by simp)
  have around := eventually_nhdsWithin_iff.mp ((lossRay A d anal c.nc H m rayLoss).and comp)
  filter_upwards [around] with z hz
  by_cases e : z = 0
  · subst z
    exact centerLoss
  · obtain ⟨h, he⟩ := hz e
    rw [he]
    exact h

end SectionConjecture.LogBound.SeedCategory.Pinned
