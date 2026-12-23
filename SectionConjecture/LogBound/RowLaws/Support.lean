import SectionConjecture.LogBound.RowLaws.Parameters
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
# Support conditions through the common sampling law

Section 23.8, item 1. Work at each fixed cloud index with
an arbitrary base law, in particular the one after imposing
the working condition.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes

variable {X Y V : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y} [hk : IsMarkovKernel κ]
  {Z : Type 1} [MeasurableSpace Z] [TopologicalSpace Z] [OpensMeasurableSpace Z]
  [SecondCountableTopology Z]

/-- Only the conditional law given the current base point is
needed to enforce the support condition at a single place. -/
theorem supported (L : Kernel V Z) {f : X → V} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, MeasurePreserving g (κ x) (L (f x))) :
    ∀ᵐ z ∂μ ⊗ₘ κ, g z.2 ∈ (L (f z.1)).support := by
  have hs := (measurableSet_kernel_support L).preimage (hf.prodMap hg)
  apply (Measure.ae_compProd_iff hs).mpr
  exact Filter.Eventually.of_forall fun x =>
    (h x).quasiMeasurePreserving.tendsto_ae.eventually Measure.support_mem_ae

attribute [local instance] Auxiliary.angle Auxiliary.prob Auxiliary.archSpace
  Auxiliary.space Auxiliary.archMarkov Auxiliary.markov

variable {I A : Type} [MeasurableSpace I] [MeasurableSpace A]
  {J : Type} [Fintype J] {B : J → Type} [∀ j, MeasurableSpace (B j)]
  (u : Auxiliary I A B) (b : ℕ) (x : I × A × ∀ j, B j)

/-- The complex parameter at the fixed embedding. -/
theorem complex_at :
    MeasurePreserving Prod.fst (u.joint b x) (u.L b (x.1, x.2.1)) := by
  rw [Auxiliary.joint, LocalDraw.family, Kernel.prod_apply, Kernel.comap_apply]
  exact measurePreserving_fst

/-- The receiver parameter at the fixed embedding. -/
theorem receiver_at (j : J) :
    MeasurePreserving (fun y => y.2 j) (u.joint b x) (u.R b j (x.1, x.2.2 j)) := by
  rw [Auxiliary.joint, LocalDraw.family, Kernel.prod_apply]
  exact (LocalDraw.together_eval
    (fun i => (u.R b i).comap (fun y : I × A × ∀ j, B j => (y.1, y.2.2 i))
      (by fun_prop)) j x).comp measurePreserving_snd

attribute [local instance] Parameters.finite

namespace Parameters

variable (c : Parameters) {p : ℕ} [Fact p.Prime]
  (r : Roof qbar Set.univ)
  (bad : ∀ b : ℕ, ℕ → Set (c.Point p I J b)) (hm : ∀ b j, MeasurableSet (bad b j))

/-- Fix a cloud index and use the actual thermal law, allowing
arbitrary dependence of the retained base variables. -/
abbrev draws (b : ℕ) (ν : Measure (c.Base p I J)) : Measure (c.Base p I J × c.Prices p J b) :=
  ν ⊗ₘ Kernel.prodMkLeft (UnitAddTorus (Fin c.ordinary)) ((c.auxiliary p I J r bad hm).joint b)

variable (ν : Measure (c.Base p I J)) [IsProbabilityMeasure ν]

/-- Almost surely, the same warm prices satisfy the required
support conditions at every one of the requested places and levels. -/
theorem in_support (b : ℕ) :
    ∀ᵐ z ∂c.draws r bad hm b ν,
      decode _ z.2.1 ∈ ((r.sheet _ (VolumeComparison.tick_pos b)).law none trivial
        z.1.2.2.1).support ∧
      ∀ j a, decode _ (z.2.2 j a) ∈ ((r.sheet _ (c.charge_pos b a)).law
        (JointSampling.prime p) trivial (z.1.2.2.2 j)).support := by
  let u := c.auxiliary p I J r bad hm
  have hk : IsMarkovKernel (Kernel.prodMkLeft (UnitAddTorus (Fin c.ordinary))
      ((c.auxiliary p I J r bad hm).joint b)) := by
    change IsMarkovKernel (Kernel.prodMkLeft u.Θ (u.joint b))
    infer_instance
  let L := (r.sheet _ (VolumeComparison.tick_pos b)).law none trivial
  let R := fun a => (r.sheet _ (c.charge_pos b a)).law (JointSampling.prime p) trivial
  have hR : ∀ a, IsMarkovKernel (R a) := fun _ => Sheet.markov _ _ _
  refine Filter.Eventually.and ?_ (ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ?_)
  · refine supported (hk := hk) L (f := fun x : c.Base p I J => x.2.2.1)
      (g := fun y : c.Prices p J b => decode _ y.1)
      (by fun_prop) ((decode _).measurable.comp measurable_fst) ?_
    exact fun x => (at_point L x.2.2.1).comp (complex_at u b x.2)
  · refine supported (hk := hk) (R a) (f := fun x : c.Base p I J => x.2.2.2 j)
      (g := fun y : c.Prices p J b => decode _ (y.2 j a))
      (by fun_prop) ((decode _).measurable.comp (by fun_prop)) ?_
    intro x
    have h := measurePreserving_eval_infinitePi (fun i => encode (R i) (x.2.2.2 j)) a
    exact (at_point (R a) (x.2.2.2 j)).comp (h.comp (receiver_at u b x.2 j))

end Parameters

end
end SectionConjecture.LogBound.RowLaws
