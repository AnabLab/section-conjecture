import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Moderate growth from a family of spanning periods

On a semialgebraic parameter space, a family of period tests that is constant
along paths takes only finitely many values. Choose one left inverse per value
to bound the period matrix itself. The polarization identity then bounds the
inverse matrix without estimating determinants near the discriminant.

For a plane curve the rows are intended to read lifted meridians. Constructing
the covering, proving that the rows span, and bounding those integrals are the
geometric inputs to `Trials` (C2.9 of the curve construction).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix Function
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {T : Type} [SACoord T] [TopologicalSpace T] [SASpace Set.univ T]
  {n : Type} [DecidableEq n] [Fintype n] {H : Hall}

/-- A path-invariant choice on a semialgebraic space has finite range.
The target need not have a topology. -/
theorem finite_matrices {A : Type} (M : T → A)
    (h : ∀ s t, Joined s t → M s = M t) : (Set.range M).Finite := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  obtain ⟨_, W, c⟩ := SATopology.exists_good_cover Set.univ T
  have a (i) : (M '' W i).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have := (c.contractible i ⟨s, hs⟩).space
    exact h s t ((isPathConnected_iff_pathConnectedSpace.mpr
      (inferInstance : PathConnectedSpace (W i))).joinedIn s hs t ht).joined
  apply (Set.finite_iUnion a).subset
  rintro _ ⟨s, rfl⟩
  obtain ⟨i, hi⟩ := c.cover s
  exact Set.mem_iUnion.mpr ⟨i, s, hi, rfl⟩

/-- Pull a growth scale back to the space of tests. -/
def alongMap {X T : Type} (g : Growth X) (p : T → X) : Growth T :=
  ⟨g.base ∘ p, fun t => g.two (p t)⟩

/-- Descend estimates from a surjective family of spanning period tests.
Only pointwise existence of a left inverse is required. -/
theorem recover {X I : Type} [Fintype I] (p : T → X) (onto : Surjective p)
    (g : Growth X) (P : X → Matrix n n ℂ) (M : T → Matrix I n ℂ)
    (h : ∀ s t, Joined s t → M s = M t)
    (span : ∀ t, ∃ L : Matrix n I ℂ, L * M t = 1)
    (b : (alongMap g p).Mat fun t => M t * P (p t)) : g.Mat P := by
  classical
  let R := Set.range M
  have : Finite R := (finite_matrices M h).to_subtype
  have a : ∀ r : R, ∃ L : Matrix n I ℂ, L * r.val = 1 := by
    rintro ⟨_, t, rfl⟩
    exact span t
  choose L hL using a
  let r (t) : R := ⟨M t, t, rfl⟩
  have bl : (alongMap g p).Mat (fun t => L (r t)) := by
    intro i j
    obtain ⟨c, hc⟩ := (Set.finite_range (fun s => ‖L s i j‖)).bddAbove
    exact Growth.bounded (c := c) (fun t => hc (Set.mem_range_self (r t)))
  have bm : (alongMap g p).Mat (fun t => P (p t)) := by
    refine (bl.mul b).congr fun t => ?_
    change L (r t) * ((r t).val * _) = _
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  intro i j
  obtain ⟨k, hk⟩ := bm i j
  refine ⟨k, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := onto x
  exact hk t

/-- The polarization expresses the inverse through the transpose of the
period matrix and the inverse of the algebraic pairing. -/
theorem paired {X : Type} (g : Growth X) (x : X → H.Mark)
    (m : g.marks x) (V : Coeff H n)
    (pol : ∀ s, (V.P s).valᵀ * V.B.Q * (V.P s).val =
      V.c.val • V.J.val.map (H.eval s))
    (b : g.Mat fun t => (V.P (x t)).val) : g.Pair (V.P ∘ x) := by
  refine ⟨b, ?_⟩
  have bt : g.Mat (fun t => (V.P (x t)).valᵀ) := fun i j => b j i
  let c := V.c.val
  have r := (m.pair V.J).2.mul (bt.mul (Growth.mat_const (c⁻¹ • V.B.Q)))
  refine r.congr ?_
  intro t
  let P := V.P (x t)
  let J := GeneralLinearGroup.map (H.eval (x t)) V.J
  change (J⁻¹).val * (P.valᵀ * (c⁻¹ • V.B.Q)) = (P⁻¹).val
  have eq : P.valᵀ * V.B.Q * P.val = c • J.val := pol (x t)
  have one : (J⁻¹).val * (P.valᵀ * (c⁻¹ • V.B.Q)) * P.val = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, eq, inv_smul_smul₀ V.c.ne_zero]
    exact J.inv_val
  rw [← Matrix.mul_one ((J⁻¹).val * _), ← P.val_inv, ← Matrix.mul_assoc, one, Matrix.one_mul]
  rfl

/-- A parameter space of spanning period tests. Only the parameter space needs
to be semialgebraic. The matrices may be defined through analytic continuation. -/
structure Trials {X : Type} (g : Growth X) (P : X → GL n ℂ) where
  space : Type
  [coord : SACoord space]
  [top : TopologicalSpace space]
  [sa : SASpace Set.univ space]
  p : space → X
  onto : Surjective p
  I : Type
  [fin : Fintype I]
  M : space → Matrix I n ℂ
  same : ∀ s t, Joined s t → M s = M t
  span : ∀ t, ∃ L : Matrix n I ℂ, L * M t = 1
  readout : (alongMap g p).Mat fun t => M t * (P (p t)).val

attribute [instance] Trials.coord Trials.top Trials.sa Trials.fin

/-- Convert bounds on the spanning periods into both growth estimates for
the same coefficient. No prior growth hypothesis on the coefficient is used. -/
theorem moderate_of_trials (V : Coeff H n)
    (pol : ∀ s, (V.P s).valᵀ * V.B.Q * (V.P s).val =
      V.c.val • V.J.val.map (H.eval s))
    (trials : ∀ {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
      (x : X → H.Mark), Continuous x → SemialgebraicMark x →
      ∀ g : Growth X, g.marks x → Nonempty (Trials g (V.P ∘ x))) : Moderate V.P := by
  intro X _ _ _ x cx sx g m
  obtain ⟨D⟩ := trials x cx sx g m
  apply paired g x m V pol
  exact recover D.p D.onto g _ D.M D.same D.span D.readout

end SectionConjecture.LogBound.PlaneAnchor
