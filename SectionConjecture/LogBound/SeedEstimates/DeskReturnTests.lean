import SectionConjecture.LogBound.SeedEstimates.ExpansionFlags
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.ShaAV.Analytic.Basic

/-!
# Identifying a prescribed return by finitely many chart tests

Use one principal open fixed before taking the lifts. On this open,
two nearby desk evaluations agreeing on the indicated coordinates
are equal on every element. The test is expressed entirely on the
original ring, even though the étale chart uses its localization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

namespace PeriodFlags.ChartField

open AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology

private theorem finite_test {A Z : Type} (ev : Z → A → ℂ) (o : Z) (U : Set Z)
    (hU : U ∈ @nhds Z (TopologicalSpace.induced ev inferInstance) o) :
    ∃ (T : Finset A) (ε : ℝ), 0 < ε ∧
      ∀ z, (∀ a ∈ T, dist (ev z a) (ev o a) < ε) → z ∈ U := by
  obtain ⟨W, hw, sub⟩ := (mem_nhds_induced ev o U).mp hU
  rw [nhds_pi, Filter.mem_pi'] at hw
  obtain ⟨T, t, ht, small⟩ := hw
  choose r pos inside using fun a => Metric.mem_nhds_iff.mp (ht a)
  obtain ⟨ε, hε, less⟩ := OAI.NumberTheory.RankCircuits.EC.World.exists_pos_lt
    (r := fun a : ↥T => r a.val) (fun a => pos a.val)
  refine ⟨T, ε, hε, fun z hz => sub ?_⟩
  change ev z ∈ W
  exact small fun a ha => inside a (Metric.mem_ball.mpr ((hz a ha).trans (less ⟨a, ha⟩)))

variable {h : ℕ} {A K : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [Field K] [Algebra ℚ K]

set_option maxHeartbeats 400000 in
theorem return_tests (f : A →+* K) (hf : Function.Injective f)
    (x : Fin h → A) (basis : IsTranscendenceBasis ℚ (fun j => f (x j))) :
    ∃ s : A, s ≠ 0 ∧ ∀ φ : A →+* ℂ, φ s ≠ 0 →
      ∃ (T : Finset A) (δ : ℝ), 0 < δ ∧ ∀ p q : A →+* ℂ,
        (∀ a ∈ T, dist (p a) (φ a) < δ) → (∀ a ∈ T, dist (q a) (φ a) < δ) →
        (∀ i, p (x i) = q (x i)) → p = q := by
  classical
  let P := MvPolynomial (Fin h) ℚ
  let m : P →ₐ[ℚ] A := MvPolynomial.aeval x
  let := m.toRingHom.toAlgebra
  obtain ⟨s, hs, et⟩ := exists_etale_away f hf x basis
  refine ⟨s, hs, fun φ hφ => ?_⟩
  let V := Localization.Away s
  let g : A →+* V := algebraMap A V
  let α : P →+* V := algebraMap P V
  have ax (j : Fin h) : α (MvPolynomial.X j) = g (x j) := by
    change algebraMap P V _ = _
    rw [IsScalarTower.algebraMap_apply P A V]
    exact congrArg g (MvPolynomial.aeval_X x j)
  have : Etale (Sp.map α) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr et)
  let Z := {p : A →+* ℂ // p s ≠ 0}
  let ev (p : Z) (a : A) := p.val a
  letI : TopologicalSpace Z := TopologicalSpace.induced ev inferInstance
  let o : Z := ⟨φ, hφ⟩
  let u (p : Z) : V →+* ℂ := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr p.property)
  have ug (p : Z) (a : A) : u p (g a) = ev p a := IsLocalization.Away.lift_eq s _ a
  have ce (a : A) : Continuous fun p => ev p a :=
    (continuous_apply a).comp (continuous_induced_dom (f := ev))
  have cu (b : V) : Continuous fun p => u p b := by
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj s b
    have eq (p : Z) : u p b = ev p a / (ev p s) ^ n := by
      apply (eq_div_iff (pow_ne_zero _ (show ev p s ≠ 0 from p.property))).mpr
      rw [← ug p a, ← ug p s, ← map_pow, ← map_mul]
      exact congrArg (u p) e
    simp only [eq]
    exact (ce a).div ((ce s).pow n) (fun p => pow_ne_zero _ p.property)
  have cp : Continuous fun p => Sp.pt (u p) := Sp.continuous_pt cu
  obtain ⟨U, ho, hu, hi⟩ := (Sp.map α).isLocallyInjective_pt (Sp.pt (u o))
  obtain ⟨T, ε, hε, test⟩ := finite_test ev o ((fun p => Sp.pt (u p)) ⁻¹' U)
    (cp.continuousAt.preimage_mem_nhds (ho.mem_nhds hu))
  let δ := min ε ‖φ s‖
  have hit (p : A →+* ℂ) (hp : ∀ a ∈ insert s T, dist (p a) (φ a) < δ) :
      ∃ z : Z, z.val = p ∧ Sp.pt (u z) ∈ U := by
    have hn : p s ≠ 0 := by
      intro hz
      have e := hp s (Finset.mem_insert_self ..)
      rw [hz, dist_zero_left] at e
      exact (not_lt_of_ge (min_le_right ε ‖φ s‖)) e
    exact ⟨⟨p, hn⟩, rfl, test _ fun a ha =>
      (hp a (Finset.mem_insert_of_mem ha)).trans_le (min_le_left ..)⟩
  refine ⟨insert s T, δ, lt_min hε (norm_pos_iff.mpr hφ), ?_⟩
  intro p q hp hq he
  obtain ⟨z, rfl, hz⟩ := hit p hp
  obtain ⟨w, rfl, hw⟩ := hit q hq
  have eq : (u z).comp α = (u w).comp α := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    rw [RingHom.comp_apply, RingHom.comp_apply, ax, ug, ug]
    exact he j
  have e : Sp.pt (u z) = Sp.pt (u w) := hi hz hw (by
    simp only [Sp.map_pt, Sp.toRingHom_pt, eq])
  have hzw : u z = u w := Function.LeftInverse.injective Sp.toRingHom_pt e
  exact RingHom.ext fun a => (ug z a).symm.trans ((RingHom.congr_fun hzw _).trans (ug w a))

end PeriodFlags.ChartField

namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems PeriodFlags

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)

theorem return_tests :
    ∃ s : D.A, s ≠ 0 ∧ ∀ φ : D.A →+* ℂ, φ s ≠ 0 →
      ∃ (T : Finset D.A) (δ : ℝ), 0 < δ ∧ ∀ p q : D.A →+* ℂ,
        (∀ a ∈ T, dist (p a) (φ a) < δ) → (∀ a ∈ T, dist (q a) (φ a) < δ) →
        (∀ i, p (c.entry (.inl i)) = q (c.entry (.inl i))) → p = q := by
  let : Algebra.FiniteType ℚ D.A :=
    Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance
  refine ChartField.return_tests D.val D.inj (fun j => c.entry (.inl j)) ?_
  simp only [c.value, FrameData.val]
  exact S.isTranscendenceBasis

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
