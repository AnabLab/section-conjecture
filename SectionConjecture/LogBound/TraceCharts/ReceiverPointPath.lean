import SectionConjecture.LogBound.TraceCharts.ReceiverSeriesAlong
import SectionConjecture.LogBound.TraceCharts.SumGerm

/-!
# Reading the unperturbed receiver on the original base leg

Use the controlled Taylor series on the entire small leg. Its left
projection agrees with the prescribed path by the separation of the
designated generators. Its right projection is constant in the
independent chart. Addition then gives equality on the principal open,
including all the fractions defining the torus coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open LocalSplitting Receiver MovingGates Specialize
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open Filter Topology
open scoped Classical

section Series

variable {k R I T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype I] {q : R →+* qbar}
    (l : Receiver.Lift k q (some : I → Option I)) {entry : T → R}
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ)

/-- Evaluate the ordinary inverse on the given leg, with no substitution
of the separate error variables. -/
theorem receiver_series_path {B : ℝ} (hB : D.slope (Emb.ofCompleted none τ) ≤ B)
    (z : unitInterval → I → ℂ) (hz : Continuous z) (hz₀ : z 0 = 0)
    (small : ∀ v j, ‖z v j‖ < Real.exp (-(B + 1))) :
    ∃ χ : unitInterval → R →+* ℂ, (∀ x, Continuous fun v => χ v x) ∧
      χ 0 = τ.comp q ∧
      (∀ v a, χ v (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) = τ (ground I q a)) ∧
      (∀ v i, χ v (coord k R i) = τ (q (coord k R i)) + z v i) ∧
      ∀ v x, χ v x = eval τ (z v) (l.series x) := by
  have ha (v) := Control.series_absolute l D τ hB (z := z v) (fun j => (small v j).le)
  let b : I → ℂ := fun _ => (Real.exp (-(B + 1)) : ℂ)
  have hb (j) : ‖b j‖ = Real.exp (-(B + 1)) := by
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have outer := Control.series_absolute l D τ hB (z := b) (fun j => (hb j).le)
  let χ (v : unitInterval) : R →+* ℂ :=
    (evalRingHom τ (z v)).comp (l.series.codRestrict (absoluteRing τ (z v)) (ha v))
  have read (v x) : χ v x = eval τ (z v) (l.series x) := rfl
  refine ⟨χ, ?_, ?_, ?_, ?_, read⟩
  · intro x
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have lt (j) : ‖z v j‖ < ‖b j‖ := (small v j).trans_eq (hb j).symm
    exact ((outer x).holomorphic lt (ha v x).regular).continuousAt.comp hz.continuousAt
  · refine RingHom.ext fun x => ?_
    rw [read, hz₀, TaylorPoint.eval_zero_point, l.constant, RingHom.comp_apply]
  · intro v a
    rw [read, l.on_ground, eval_C]
  · intro v i
    have h := (absolute_C (q (coord k R i))).neg.add (ha v (coord k R i))
    rw [l.on_coord, neg_add_cancel_left] at h
    rw [read, l.on_coord, eval_add (absolute_C _) h, eval_C]
    change _ + eval τ (z v) (HahnSeries.single (Pi.single i 1) 1) = _ + z v i
    rw [eval_single, map_one, one_mul, mon, Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, zpow_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zpow_zero]
    · exact fun h => (h (Finset.mem_univ i)).elim

end Series

open SAV AV Vertical.Family InverseChart

attribute [local instance] PairPatch.ring PairPatch.alg

private theorem same_leg {k R : Type} [Field k] [CommRing R] [Algebra k ℂ] [Algebra k R]
    (f g : unitInterval → R →ₐ[k] ℂ) (hf : ∀ x, Continuous fun v => f v x)
    (hg : ∀ x, Continuous fun v => g v x) (start : f 0 = g 0)
    (step : ∀ v, f v = g v → ∀ᶠ w in 𝓝 v, f w = g w) :
    ∀ v, f v = g v := by
  have closed : IsClosed {v | f v = g v} := by
    have eq : {v | f v = g v} = ⋂ x, {v | f v x = g v x} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h x => DFunLike.congr_fun h x, fun h => AlgHom.ext h⟩
    rw [eq]
    exact isClosed_iInter fun x => isClosed_eq (hf x) (hg x)
  have cl : IsClopen {v | f v = g v} :=
    ⟨closed, isOpen_iff_mem_nhds.mpr fun v hv => step v hv⟩
  intro v
  change v ∈ {w | f w = g w}
  rw [cl.eq_univ ⟨0, start⟩]
  exact Set.mem_univ _

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    {G : AbVar k} {O W : OriginChart G} {σ : Type} [Finite σ] {u : σ → O.R}
    (ν : Parameters O.origin u) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {d : O.R} (B : PairPatch O d (u ∘ ν.index) ν.coord)
    (π : W.R →ₐ[k] B.A) (hπ : G.map π (chartPoint W) = G.map B.right (chartPoint O))

set_option maxHeartbeats 400000 in
include hπ in
/-- The second argument stays at zero and the first follows the base leg.
Only the actual base leg needs the uniform separation bound. -/
theorem receiver_pair_path {I : Type} [Finite I] (params : I → W.R)
    (etale : (algebraMap k W.R).FormalChart params)
    (b : unitInterval → B.A →ₐ[k] ℂ) (cont : ∀ x, Continuous fun v => b v x)
    (L : unitInterval → Localization.Away d →ₐ[k] ℂ)
    (hL : ∀ x, Continuous fun v => L v x)
    (left : (b 0).comp B.left = (L 0).comp (IsScalarTower.toAlgHom k O.R _))
    (right : (b 0).comp π = W.atZero ℂ)
    (near : ∀ v i, ‖L v (algebraMap O.R (Localization.Away d) (u i)) -
      algebraMap k ℂ (O.origin (u i))‖ < (ν.uniform_eq hu ℂ).choose)
    (slot : ∀ v i, b v (B.left (u (ν.index i))) =
      L v (algebraMap O.R (Localization.Away d) (u (ν.index i))))
    (zero : ∀ v i, b v (π (params i)) = b 0 (π (params i))) :
    ∀ v, ((b v).comp B.plus).toRingHom = (L v).toRingHom := by
  let base (v : unitInterval) := (L v).comp (IsScalarTower.toAlgHom k O.R (Localization.Away d))
  have leftEq : ∀ v, base v = (b v).comp B.left := by
    refine same_leg _ _ (fun x => hL _) (fun x => cont _) left.symm ?_
    intro v hv
    exact ν.eq_germ_of_slots hu base (fun w => (b w).comp B.left)
      (fun x => (hL _).continuousAt) (fun x => (cont _).continuousAt) hv
      (near v) (Eventually.of_forall fun w i => (slot w i).symm)
  have rightEq : ∀ v, (b v).comp π = W.atZero ℂ := by
    refine same_leg (fun v => (b v).comp π) (fun _ => W.atZero ℂ)
      (fun x => cont _) (fun _ => continuous_const) right ?_
    intro v hv
    have eq := EtaleLift.eq_germ_of_chart W params etale
      (f := fun w => ((b w).comp π).toRingHom) (g := fun _ => (W.atZero ℂ).toRingHom)
      (z₀ := v) (fun x => (cont _).continuousAt) (fun _ => continuousAt_const)
      (congrArg AlgHom.toRingHom hv)
      (Eventually.of_forall fun w =>
        ((b w).comp π).comp_algebraMap.trans (W.atZero ℂ).comp_algebraMap.symm)
      (Eventually.of_forall fun w i =>
        (zero w i).trans (DFunLike.congr_fun right (params i)))
    exact eq.mono fun w hw => AlgHom.ext (RingHom.congr_fun hw)
  intro v
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  rw [pair_chartValue B π hπ (b v), ← leftEq v, rightEq v, W.point_atZero, add_zero,
    chartValue_point]
  rfl

end SectionConjecture.LogBound.TraceCharts
