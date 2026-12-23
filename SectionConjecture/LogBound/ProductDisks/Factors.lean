import SectionConjecture.LogBound.ProductDisks.Coupling

/-!
# Two marginal estimates on the common root cover

Addendum Propositions 15–16 (`prop:prep`, `prop:markings`), (21.1).
Allow the two projections to reuse coordinates. We keep the actual
realized discrepancy and use its two marginal bounds to prove
integrability and pay for its mean square.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

open VolumeComparison

local instance : InterpolationSystem := recovery.sky

variable {r : Regime} {d n : ℕ} {b o a k ε : ℝ} {W : Windows d n} {j : Fin W.rows}

/-- (P1) boundary estimate in its own coordinates. -/
structure Motion (d : ℕ) where
  m : ℕ
  roots : Roots d m
  error : (Fin m → Circle) × Circle → ℝ
  pos : ∀ x, 0 ≤ error x
  integrable : Integrable (fun x => error x ^ 2) ((hue (Fin m)).prod circleMeasure)

/-- (P2) without a sampling angle. The same private coordinates
may be used on the moving side. -/
structure Scalar (d : ℕ) where
  m : ℕ
  roots : Roots d m
  error : (Fin m → Circle) → ℝ
  pos : ∀ x, 0 ≤ error x
  integrable : Integrable (fun x => error x ^ 2) (hue (Fin m))

/-- The two original allowances are root mean squares. -/
def Motion.rms (v : Motion d) :=
  √(∫ x, v.error x ^ 2 ∂((hue (Fin v.m)).prod circleMeasure))

/-- The scalar root mean square uses only its own phase measure. -/
def Scalar.rms (v : Scalar d) :=
  √(∫ x, v.error x ^ 2 ∂hue (Fin v.m))

/-- Use the moving estimate with its original joint law. -/
def Motion.piece (v : Motion d) (h : v.rms ≤ ε) : Piece d ε :=
  ⟨v.m, v.roots, v.error, v.pos, v.integrable, (Real.sqrt_le_iff.mp h).2⟩

/-- (P2) is unchanged when the extra circle is adjoined. -/
def Scalar.piece (v : Scalar d) (h : v.rms ≤ ε) : Piece d ε where
  m := v.m
  roots := v.roots
  f x := v.error x.1
  positive _ := v.pos _
  integrable := v.integrable.comp_fst _
  small := by
    rw [integral_prod _ (v.integrable.comp_fst circleMeasure)]
    simpa using (Real.sqrt_le_iff.mp h).2

/-- Square integrability of the actual discrepancy follows from
the individual second moments and measurability. -/
theorem integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hm : AEMeasurable h μ) (hp : ∀ x, 0 ≤ h x) (hc : ∀ x, h x ≤ f x + g x) :
    Integrable (fun x => h x ^ 2) μ := by
  apply ((hf.add hg).const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖h x ^ 2‖ ≤ 2 * (f x ^ 2 + g x ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h x))]
  exact (pow_le_pow_left₀ (hp x) (hc x) 2).trans (by nlinarith [sq_nonneg (f x - g x)])

/-- Combine the two marginal estimates with no assumption of
independence or of centering at the finite replica. -/
def combine (M S : Piece d ε) (hb : 2 * ε ≤ b)
    (g : UnitAddTorus (Fin d) × Circle → ℝ)
    (hm : AEMeasurable g ((law d).prod circleMeasure))
    (hp : ∀ x, 0 ≤ g x)
    (hc : ∀ x, g x ≤ M.f (M.roots.read x) + S.f (S.roots.read x))
    (he : 0 ≤ ε) : Preparation d b where
  n := 2
  ε := ε
  nonneg := he
  budget := by simpa using hb
  leaves := ![M, S]
  g := g
  positive := hp
  integrable := integrable (f := M.f ∘ M.roots.read) (g := S.f ∘ S.roots.read)
    (M.roots.preserves.integrable_comp_of_integrable M.integrable)
    (S.roots.preserves.integrable_comp_of_integrable S.integrable) hm hp hc
  compare x := by simpa [Fin.sum_univ_two] using hc x

/-- A trial at every private point on the retained board. The
boundary and center identifications refer to the actual row,
with its specified normalization. -/
structure Row (r : Regime) (k o : ℝ) (W : Windows d n) (j : Fin W.rows) where
  trial : ∀ w, Trial r k o (meanSq (W.inner j w))
  observed : ∀ w, W.boundary w j = (trial w).comparison
  measurable : AEMeasurable (fun x => (trial x.1).total x.2) ((law d).prod circleMeasure)
  endpoint : ∀ i, dist (W.centre j i) (W.target j i) ≤
    let t := trial 0
    dist (t.join.tensor (t.s.G 0) t.split) (t.join.tensor t.target t.split) / t.norm
  motion : Motion d
  scalar : Scalar d
  moves : ∀ x, (trial x.1).moving x.2 ≤ motion.error (motion.roots.read x)
  fixed : ∀ x, (trial x.1).tate ≤ scalar.error (scalar.roots.read x).1

namespace Row

variable (v : Row r k o W j)

/-- The normalized center error on the moving realization alone. -/
def gap := dist ((v.trial 0).s.G 0) (v.trial 0).target / (v.trial 0).norm

/-- (21.1), addendum Proposition 15. A moving and a scalar
allowance of ε give a boundary allowance of 2ε. The inner
threshold and the comparison with the target only concern
the moving disk. -/
theorem circles (hm : v.motion.rms ≤ ε) (hs : v.scalar.rms ≤ ε)
    (hb : 2 * ε ≤ b) (ha : v.gap ≤ a) : CirclesAt r k W b o a j := by
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans hm
  let p := combine (v.motion.piece hm) (v.scalar.piece hs) hb
    (fun x => (v.trial x.1).total x.2) v.measurable (fun _ => Trial.nonneg ..)
    (fun x => ((v.trial x.1).estimate x.2).trans (add_le_add (v.moves x) (v.fixed x))) he
  refine ⟨⟨p, fun w => ?_⟩, fun i => ?_⟩
  · rw [v.observed w]
    exact ⟨_, ⟨(v.trial w).boundary⟩⟩
  · exact (v.endpoint i).trans (((v.trial 0).centre).trans_le ha)

end Row

end
end SectionConjecture.LogBound.ProductDisks
