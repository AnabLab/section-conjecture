import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuous families of preimages in ultrametric Banach spaces
-/

noncomputable section

open Metric

namespace SectionConjecture.Foundations

variable {𝕜 E F T : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [IsUltrametricDist F]
  [TopologicalSpace T] [CompactSpace T]

/-- Continuous maps from compact spaces to ultrametric Banach spaces lift through a
surjective continuous linear map. A bounded choice of preimages works on locally constant
maps. These maps are dense by the partition into balls of a fixed radius. -/
theorem exists_continuous_lift_of_surjective_ultrametric
    (f : E →L[𝕜] F) (hf : Function.Surjective f) (z : T → F) (hz : Continuous z) :
    ∃ u : T → E, Continuous u ∧ ∀ t, f (u t) = z t := by
  classical
  let L := f.compLeftContinuous 𝕜 T
  let φ : NormedAddGroupHom C(T, E) C(T, F) :=
    ⟨L, map_add L, ‖L‖, L.le_opNorm⟩
  let K : AddSubgroup C(T, F) :=
    { carrier := {u | IsLocallyConstant u}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun {u v} hu hv ↦ IsLocallyConstant.comp₂ hu hv (· + ·)
      neg_mem' := fun {u} hu ↦ IsLocallyConstant.comp hu (-·) }
  obtain ⟨C, hC, h⟩ := f.exists_preimage_norm_le hf
  choose s hs hbound using h
  have hlift : φ.SurjectiveOnWith K C := by
    intro w hw
    have hc : IsLocallyConstant w := hw
    refine ⟨⟨fun t ↦ s (w t), (hc.comp s).continuous⟩, ContinuousMap.ext fun t ↦ hs (w t), ?_⟩
    exact (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg w))).mpr fun t ↦
      (hbound _).trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) hC.le)
  have hmem : (⟨z, hz⟩ : C(T, F)) ∈ K.topologicalClosure := by
    change (⟨z, hz⟩ : C(T, F)) ∈ closure (K : Set C(T, F))
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let r := ε / 2
    have hr : 0 < r := half_pos hε
    let a (U : Set F) : F := if h : U.Nonempty then h.choose else 0
    have ha (x : F) : a (ball x r) ∈ ball x r := by
      have h : (ball x r).Nonempty := ⟨x, mem_ball_self hr⟩
      simp only [a, dite_eq_left h]
      exact h.choose_spec
    let w (t : T) := a (ball (z t) r)
    have hw : IsLocallyConstant w := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t ↦ ?_
      filter_upwards [hz.continuousAt (ball_mem_nhds (z t) hr)] with t' ht'
      exact congrArg a (IsUltrametricDist.ball_eq_of_mem ht').symm
    refine ⟨⟨w, hw.continuous⟩, hw, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact (ContinuousMap.dist_le hr.le).mpr fun t ↦
      (dist_comm _ _).trans_le (Metric.mem_ball.mp (ha (z t))).le
  obtain ⟨u, hu, -⟩ := controlled_closure_of_complete hC zero_lt_one hlift _ hmem
  exact ⟨u, u.continuous, fun t ↦ DFunLike.congr_fun hu t⟩

/-- A finite-dimensional algebraic cokernel suffices for lifting families in the
image. Adjoin a finite-dimensional complement and apply the surjective case. -/
theorem exists_continuous_lift_of_exact_ultrametric
    [CompleteSpace 𝕜] {W : Type} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    (f : E →L[𝕜] F) (q : F →ₗ[𝕜] W) (hex : Function.Exact f q)
    (z : T → F) (hz : Continuous z) (hzq : ∀ t, q (z t) = 0) :
    ∃ u : T → E, Continuous u ∧ ∀ t, f (u t) = z t := by
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.ker q)
  have hinj : Function.Injective (q.comp S.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ Subtype.ext ?_
    exact (Submodule.disjoint_def.mp hS.disjoint) w (show (w : F) ∈ LinearMap.ker q from hw) w.2
  have : FiniteDimensional 𝕜 S := FiniteDimensional.of_injective _ hinj
  have : CompleteSpace S := FiniteDimensional.complete 𝕜 S
  let L : E × S →L[𝕜] F := f.coprod S.subtypeL
  have hL : Function.Surjective L := by
    intro x
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp (hS.sup_eq_top.symm ▸
      (Submodule.mem_top : x ∈ (⊤ : Submodule 𝕜 F)) : x ∈ LinearMap.ker q ⊔ S)
    obtain ⟨a, rfl⟩ := (hex y).mp hy
    exact ⟨(a, ⟨w, hw⟩), rfl⟩
  obtain ⟨u, hu, he⟩ := exists_continuous_lift_of_surjective_ultrametric L hL z hz
  refine ⟨fun t ↦ (u t).1, hu.fst, fun t ↦ ?_⟩
  have ht : f (u t).1 + ((u t).2 : F) = z t := he t
  have hzero : (u t).2 = 0 := by
    apply hinj
    rw [map_zero]
    have h := hzq t
    rw [← ht, map_add, (hex _).mpr ⟨_, rfl⟩, zero_add] at h
    exact h
  rw [hzero, Submodule.coe_zero, add_zero] at ht
  exact ht

end SectionConjecture.Foundations
