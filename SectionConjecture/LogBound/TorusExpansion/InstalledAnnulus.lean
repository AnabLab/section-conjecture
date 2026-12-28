import SectionConjecture.LogBound.TorusExpansion.ArcAnnulus
import SectionConjecture.LogBound.TorusExpansion.MarkedSample
import SectionConjecture.LogBound.JointPlan.Centres.SampledLogBounds

/-!
# Uniform estimates on the existing marked sample

Use the graph equation for the point already serving as the end of
the marked leg. The time has depth c₀ κ^a. Both it and the full point
meet the two-sided bound of the installed reading, and the sharper
point estimates are available for the perturbed columns.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries ComplexGraph
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
open JointPlan.Centres.FactorialColumns (powered_time_bound)

local notation "w∞" => World.inf (RingEquiv.refl ℂ)
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

private theorem eventually_arc_depth (D : Scales.Band) (C c₀ : ℝ) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, D.admits a s →
      C ≤ Real.exp (κ ^ (D.α + 10 * D.upper)) ∧ c₀ * κ ^ a ≤ κ ^ s ∧
      Real.exp (κ ^ (D.α + 10 * D.upper)) ≤ Real.exp (κ ^ s) ∧
      Real.exp (κ ^ s) ≤ Real.exp κ := by
  let η := D.α + 9 * D.upper
  have hz : 0 < η := by
    unfold η Scales.Band.α Scales.Band.upper
    linarith [D.gamma.1, D.gamma.2]
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop hz).eventually_ge_atTop (max C c₀)] with κ hk grow
  intro a s had
  have hk₀ : 0 < κ := zero_lt_one.trans_le hk
  have common := D.admitted_common had
  have le : C ≤ κ ^ (D.α + 10 * D.upper) :=
    ((le_max_left _ _).trans grow).trans (Real.rpow_le_rpow_of_exponent_le hk (by
      unfold η Scales.Band.upper
      linarith [D.gamma.1]))
  refine ⟨le.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)),
    ?_, Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hk common.height.le),
    Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hk
      (common.ceiling.1.trans (common.ceiling.2.1.le.trans common.ceiling.2.2.le)))⟩
  calc
    c₀ * κ ^ a ≤ κ ^ η * κ ^ D.upper := mul_le_mul ((le_max_right _ _).trans grow)
      (Real.rpow_le_rpow_of_exponent_le hk had.1.2)
      (Real.rpow_nonneg hk₀.le _) (Real.rpow_nonneg hk₀.le _)
    _ = κ ^ (D.α + 10 * D.upper) := by
      rw [← Real.rpow_add hk₀, show η + D.upper = D.α + 10 * D.upper by unfold η; ring]
    _ ≤ κ ^ s := Real.rpow_le_rpow_of_exponent_le hk common.height.le

set_option maxHeartbeats 400000 in
theorem ArcSource.Matches.eventually_installed_sample (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (D : Scales.Band) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, D.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (W₀ : J → ℝ) (ξ : J → Circle) (t : J),
      W₀ t = c₀ * κ ^ a →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ) {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)}
        (b : Reserved.Sample slots),
      let τ₀ : Unit → ℂ := fun _ => tint e W₀ ξ t ^ (e t : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      b.time = τ₀ () →
      (∀ j, b.point j = w∞.sum (PowerSeries.map α (Y.arc n j)) τ₀) →
      let M := Real.exp (κ ^ s)
      (‖b.time‖ ≤ M ∧ ‖b.time⁻¹‖ ≤ M) ∧
      (∀ j, b.point j ≠ 0 ∧ ‖b.point j‖ ≤ M ∧ ‖(b.point j)⁻¹‖ ≤ M) ∧
      ∀ j, ‖b.point j‖ ≤ Real.exp (κ ^ (D.α + 10 * D.upper)) ∧
        ‖(b.point j)⁻¹‖ ≤ Real.exp κ := by
  obtain ⟨r, C, hr, radius, _, bound⟩ := hA.sample_annulus norm c
  filter_upwards [eventually_ge_atTop 0, eventually_tint_time D hc hr,
    eventually_arc_depth D C c₀] with κ hk ht hscale
  intro a s had J e W₀ ξ t depth v d Y ψ n h slots b τ₀ α time point M
  have small : ‖τ₀ ()‖ < r := (ht had e W₀ ξ t depth.ge).2
  obtain ⟨hC, price, hM, hκ⟩ := hscale had
  have full (j) : b.point j ≠ 0 ∧ ‖b.point j‖ ≤ C ∧ ‖(b.point j)⁻¹‖ ≤ C := by
    have eq : b.point j = (arcPoint α (Y.arc n) + value (displacement α (Y.arc n)) τ₀) j :=
      (point j).trans (Y.graph_point α n j (small.trans radius)).symm
    rw [eq]
    exact bound Y α n τ₀ small j
  have clock : ‖b.time‖ = Real.exp (-(c₀ * κ ^ a)) := by
    rw [time]
    exact (norm_tint_time e W₀ ξ t).trans (by rw [depth])
  refine ⟨powered_time_bound clock (mul_nonneg hc.le (Real.rpow_nonneg hk _)) price,
    fun j => ?_, fun j => ?_⟩
  · obtain ⟨nz, lo, hi⟩ := full j
    exact ⟨nz, lo.trans (hC.trans hM), hi.trans (hC.trans hM)⟩
  · obtain ⟨_, lo, hi⟩ := full j
    exact ⟨lo.trans hC, hi.trans (hC.trans (hM.trans hκ))⟩

end
end SectionConjecture.LogBound.TorusExpansion
