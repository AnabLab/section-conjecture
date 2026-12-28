import SectionConjecture.LogBound.SeedEstimates.DiskArms
import SectionConjecture.LogBound.TraceCharts.LeftBranch

/-!
# Compact disks around the given point of the ordered line

Trmark 155–174 and 187–220. Invert the actual étale coordinates at
the chosen lift. On a closed ball the ground field stays fixed. The
two projections then place the whole family on the two open faces.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open Polynomial Filter Topology Metric

variable {J : Hall} {R : Type} [CommRing R] {κ : Type} [Fintype κ]

/-- The branch reads the literal increments in the chosen chart.
Connectedness keeps the field of the ordered model fixed on the ball. -/
theorem centred_disk_at (ev : J.A →+* R) (x₀ : R →+* ℂ)
    (fixed₀ : (x₀.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (chart : MvPolynomial κ ℚ →+* R) (h : chart.Etale) :
    ∃ (x : (κ → ℂ) → R →+* ℂ) (ε : ℝ), 0 < ε ∧ x 0 = x₀ ∧
      ∀ z ∈ closedBall 0 ε,
        (∀ i, x z (chart (MvPolynomial.X i)) = x₀ (chart (MvPolynomial.X i)) + z i) ∧
        (∀ᶠ u in 𝓝 z, ∀ a, AnalyticAt ℂ (fun w => x w a) u) ∧
        ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ := by
  let := (chart.comp MvPolynomial.C).toAlgebra
  let a := fun i => chart (MvPolynomial.X i)
  have eq : (MvPolynomial.aeval (R := ℚ) a).toRingHom = chart := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      rfl
    · intro i
      exact MvPolynomial.aeval_X _ _
  obtain ⟨y, zero, near⟩ :=
    TraceCharts.EtaleLift.exists_branch a (eq.symm ▸ h) x₀.toRatAlgHom
  obtain ⟨ε, pos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near.eventually_nhds
  refine ⟨fun z => (y z).toRingHom, ε, pos, congrArg AlgHom.toRingHom zero, fun z hz => ?_⟩
  refine ⟨(sub hz).self_of_nhds.1, (sub hz).mono fun _ hy => hy.2, ?_⟩
  ext r
  let v (u : κ → ℂ) := y u (ev (algebraMap J.E J.A r))
  have cont : ContinuousOn v (closedBall 0 ε) := fun u hu =>
    ((sub hu).self_of_nhds.2 _).continuousAt.continuousWithinAt
  have fixed : v z = v 0 :=
    (convex_closedBall (0 : κ → ℂ) ε).isPreconnected.constant_of_mapsTo
      (Set.finite_range (fun g : J.E →ₐ[ℚ] ℂ => g r)).isDiscrete cont
      (fun u _ => ⟨(((y u).toRingHom.comp ev).comp (algebraMap J.E J.A)).toRatAlgHom, rfl⟩)
      hz (mem_closedBall_self pos.le)
  refine fixed.trans ?_
  unfold v
  rw [zero]
  exact RingHom.congr_fun fixed₀ r

/-- The anchor version for a distinguished point of the ordered line. -/
theorem centred_disk (ev : J.A →+* R) (x₀ : R →+* ℂ) (anchor : x₀.comp ev = J.a.toRingHom)
    (chart : MvPolynomial κ ℚ →+* R) (h : chart.Etale) :
    ∃ (x : (κ → ℂ) → R →+* ℂ) (ε : ℝ), 0 < ε ∧ x 0 = x₀ ∧
      ∀ z ∈ closedBall 0 ε,
        (∀ i, x z (chart (MvPolynomial.X i)) = x₀ (chart (MvPolynomial.X i)) + z i) ∧
        (∀ᶠ u in 𝓝 z, ∀ a, AnalyticAt ℂ (fun w => x w a) u) ∧
        ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ := by
  refine centred_disk_at ev x₀ ?_ chart h
  rw [anchor]
  exact RingHom.ext J.a.commutes

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n} (a₁ a₂ : Arc F.B)
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    {Q : Formula c v} {C : Cage J} {hF : L ≤ J.E}
    {b : Option F.ι ⊕ Option F.ι → J.A} (D : Projections F.B C Q b hF)
    (hc : C.cusp)
    [Algebra R[X] J.A] [Algebra.Etale R[X] J.A] (ev : J.A →+* R)

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "Idx" => Option F.ι ⊕ Option F.ι

include a₁ a₂ in
/-- The radii are fixed on the template before choosing either of the
two actual marked rays or the order of the root. -/
theorem anchor_disks_all (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x₀ : R →+* ℂ) (anchor : x₀.comp ev = J.a.toRingHom)
    (chart : MvPolynomial κ ℚ →+* R) (ht : chart.Etale)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ (K : Set (Idx → ℂ)) (x : (κ → ℂ) → R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = x₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε)) ∧
      (∀ z ∈ closedBall 0 ε,
        (∀ i, x z (chart (MvPolynomial.X i)) = x₀ (chart (MvPolynomial.X i)) + z i) ∧
        ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ ∧
        Nonempty (CuspLine.DiskLift ev C b (x z) K δ)) ∧
      ∀ l₁ l₂ : Arc F.B, ∀ d, Nonempty (DiskArms l₁ l₂ D hc ev K r δ d) := by
  obtain ⟨x, ε, pos, zero, read⟩ := centred_disk ev x₀ anchor chart ht
  have good (z) (hz : z ∈ closedBall 0 ε) (j) :
      (fun i => x z (ev (b (side a₁ a₂ j (some i))))) ∈ ((O).B j).face.good := by
    let u : J.Pt := ⟨(x z).comp ev, RingHom.congr_fun (read z hz).2.2⟩
    have hg (l : MarkedSystems.Hom J F.B.D) (f : F.ι → J.A)
        (hf : ∀ i, l.ψ (F.B.face.X i) = f i) :
        (fun i => x z (ev (f i))) ∈ F.B.face.good := by
      have co : F.B.face.coord (l.pt u) = fun i => x z (ev (f i)) :=
        funext fun i => congrArg u (hf i)
      exact co ▸ F.B.face.good_coord (l.pt u)
    rcases j with (⟨⟩|⟨⟩)
    · exact hg D.baseLeft _ D.baseLeft_eq
    · exact hg D.baseRight _ D.baseRight_eq
  obtain ⟨K, δ, r, _, hδ, hr, lifts, arms⟩ := disk_arms_all a₁ a₂ D hc ev hev x
    (closedBall 0 ε) (isCompact_closedBall _ _) (fun z hz => (read z hz).2.1)
    good bl br vl vr sl sr
  exact ⟨K, x, ε, δ, r, pos, hδ, hr, zero,
    fun a z hz => ((read z hz).2.1.self_of_nhds a).continuousAt.continuousWithinAt,
    fun z hz =>
    ⟨(read z hz).1, (read z hz).2.2, lifts z hz⟩, arms⟩

/-- The ball and both radii precede the prescribed order, frame level
and angles. The stationary centre and every small passive displacement
use this one ball. -/
theorem anchor_disks (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x₀ : R →+* ℂ) (anchor : x₀.comp ev = J.a.toRingHom)
    (chart : MvPolynomial κ ℚ →+* R) (ht : chart.Etale)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ (K : Set (Idx → ℂ)) (x : (κ → ℂ) → R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = x₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε)) ∧
      (∀ z ∈ closedBall 0 ε,
        (∀ i, x z (chart (MvPolynomial.X i)) = x₀ (chart (MvPolynomial.X i)) + z i) ∧
        ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ ∧
        Nonempty (CuspLine.DiskLift ev C b (x z) K δ)) ∧
      ∀ d, Nonempty (DiskArms a₁ a₂ D hc ev K r δ d) := by
  obtain ⟨K, x, ε, δ, r, pos, hδ, hr, ref, cont, lifts, all⟩ :=
    anchor_disks_all a₁ a₂ D hc ev hev x₀ anchor chart ht bl br vl vr sl sr
  exact ⟨K, x, ε, δ, r, pos, hδ, hr, ref, cont, lifts, all a₁ a₂⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
