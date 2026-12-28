import SectionConjecture.LogBound.SeedEstimates.SectorMark
import SectionConjecture.LogBound.SeedEstimates.LegTaylor
import SectionConjecture.LogBound.SeedEstimates.LaurentRank
import SectionConjecture.LogBound.SeedCategory.GenericArcs
import SectionConjecture.LogBound.SeedCategory.GermDetection
import SectionConjecture.LogBound.SeedCategory.PuncturedLoss

/-!
# Scalar detection by two ordinary rays

For #2721, step 6c. Read the active arms of slopes zero and one in
the same Betti marking. The two rays may be presented on different
refinements whose coefficients have the same evaluation at the base.
The constant arm supplies the full Laurent flag at the centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period SeedCategory
open scoped LaurentSeries

open Filter Topology HodgeMetric
open FlagInterpolation (push std push_mul)
open scoped PowerSeries

private theorem castL_const {n : Type} (A : Matrix n n ℂ) :
    (A.map PowerSeries.C).map (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) = castL A := by
  ext i j : 1
  simp only [castL, Matrix.map_apply, IsScalarTower.algebraMap_apply ℂ ℂ⟦X⟧ ℂ⸨X⸩]
  rfl

/-- Restore the period matrix removed in the horizontal Taylor calculation. -/
private theorem period_frame {n : Type} [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup n ℂ) (A : ℂ → Matrix n n ℂ)
    (W : FormalTransport ℂ n)
    (h : HasTaylorMatrix (fun z => (P⁻¹).val * A z) W.M) :
    (∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) ∧
      W.F.map (castL P.val) = framed (laurentMatrix A) W.e := by
  have ht : HasTaylorMatrix A (P.val.map PowerSeries.C * W.M) := by
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using
      (HasTaylorMatrix.const P.val).mul h
  refine ⟨fun i j => (ht i j).1, ?_⟩
  have eq : laurentMatrix A =
      (P.val.map PowerSeries.C * W.M).map (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) :=
    Matrix.ext fun i j => congrArg (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (ht i j).2
  rw [eq, Matrix.map_mul, castL_const]
  exact (push_mul (castL P.val) (W.M.map (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) (std W.e)).symm

section

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {H : Hall} {f : Pass H X.X.H} {c : H.A}
    {K : Type} [Field K] [CharZero K]

private theorem Ray.scale_active (r : Ray w f w.t c) (ψ : H.A →+* K) (σ : K →+* ℂ) :
    (r.active ℂ (σ.comp ψ)).F =
      (r.active K ψ).F.vecScale (LaurentSeries.mapHom σ) := by
  refine GenericArcs.transport_F_map σ _ _ ?_ ?_ rfl
  · ext i j : 1
    simp only [active, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      PowerSeries.map_comp, RingHom.comp_apply, map_mul, PowerSeries.map_C]
  · ext i j : 1
    simp only [active, Matrix.map_apply, PowerSeries.map_comp, RingHom.comp_apply]

variable [HodgeMetric.Rules] {d : ℕ} {u : ℝ}

/-- The Taylor identity uses the evaluation at the chosen sector point.
No compatibility between the two lifts of a marking is required. -/
private theorem Ray.at_sector [DecidableEq Y.ι] (r : Ray w f w.t c)
    (ψ : H.A →+* ℂ) {s : X.X.H.Mark} (hs : ψ.comp f.ψ = X.X.H.eval s)
    (h : Y.Good d) (hr : Y.Ready (w.j.lift s) u)
    (b : ℂ) (hb : ψ c = b) (ha : ‖b‖ ≤ Real.exp u) :
    let A := legFrame Y (w.j.lift s) (Pi.single w.t b)
    (∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) ∧
      (r.active ℂ ψ).F.map (castL (Y.c.P (w.j.lift s)).val) =
        framed (laurentMatrix A) Y.e := by
  subst b
  dsimp only
  apply period_frame _ _ (r.active ℂ ψ)
  apply leg_taylor h hr _ (by rw [Pi.norm_single]; exact ha) ((PowerSeries.map ψ).comp r.line)
  · intro e
    rw [RingHom.comp_apply, r.constants, PowerSeries.map_C, Pass.eval_lift, ← hs]
    rfl
  · intro i
    rw [RingHom.comp_apply, Pass.eval_lift, ← hs]
    by_cases hi : i = w.t
    · subst i
      rw [r.along, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_C,
        PowerSeries.map_C, Pi.single_eq_same]
      rfl
    · rw [r.fixed i hi, PowerSeries.map_C, Pi.single_eq_of_ne hi, map_zero, mul_zero, add_zero]
      rfl
  · rfl
  · rw [Fintype.sum_eq_single w.t]
    · rw [Pi.single_eq_same]; rfl
    · intro i hi
      rw [Pi.single_eq_of_ne hi, map_zero, zero_smul]

private theorem leg_germ (h : Y.Good d) {y : Y.B.D.Mark} (hr : Y.Ready y u)
    {a : Y.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (ContinuousAt (Y.walk y a) z ∧
      center Y.B (Y.walk y a z) = center Y.B y + z • a) ∧
      (Y.c.fiber (Y.walk y a z)).F = framed (legFrame Y y a z) Y.e := by
  have pos : ‖(0 : ℂ)‖ < Real.exp (-(Y.K * u)) := by simpa using Real.exp_pos _
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds pos] with z hz
  have b := h.dance hr ha hz
  refine ⟨⟨b.cont, b.straight⟩, ?_⟩
  change _ = push (legFrame Y y a z) (std Y.e)
  rw [b.eq, ← push_mul, legFrame, HodgeEstimate.travel, Units.val_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

/-- Zero velocity gives a constant Laurent flag, including every coefficient. -/
private theorem zero_frame (h : Y.Good d) {y : Y.B.D.Mark} (hr : Y.Ready y u) :
    framed (laurentMatrix (legFrame Y y 0)) Y.e =
      ModuleFlag.vecScale (algebraMap ℂ ℂ⸨X⸩) (Y.c.fiber y).F := by
  have hz : ‖(0 : Y.ι → ℂ)‖ ≤ Real.exp u := by rw [norm_zero]; exact (Real.exp_pos u).le
  have e := (leg_germ h hr hz).self_of_nhds.2
  have walk (z : ℂ) : Y.walk y 0 z = y :=
    leg_eq Y.B y 0 z y (.refl y) (fun _ => by simp)
  rw [walk] at e
  have hc : legFrame Y y 0 = fun _ => legFrame Y y 0 0 := by
    funext z
    simp only [legFrame, walk]
  have lc (A : Matrix n n ℂ) : laurentMatrix (fun _ => A) = castL A := by
    rw [← castL_const]
    exact Matrix.ext fun i j => congrArg (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (HasTaylorGerm.const (A i j)).2
  rw [e, ModuleFlag.scale_frame, hc, lc]
  rfl

end

/-- Read the two active transports in a single sector of the original detector. -/
theorem detectsOn_of_rays [Tangent.Current] [HodgeMetric.Rules]
    {X : SystemData} {n : FI} {Y : HodgeEstimate n} {w : DetectorData X Y}
    {m d k : ℕ} {s : X.X.H.Mark}
    (good : X.X.Good) (bounds : w.SatisfiesBounds m d k s)
    {K : Type} [Field K] [CharZero K]
    (ρ : X.X.H.A →+* K) (σ : K →+* ℂ) (mark : σ.comp ρ = X.X.H.eval s)
    (F : K → ModuleFlag K⸨X⸩ n)
    (rays : ∀ b ∈ ({0, 1} : Set K),
      ∃ (H : Hall) (f : Pass H X.X.H) (ψ : H.A →+* K) (c : H.A)
        (r : Ray w f w.t c),
        ψ.comp f.ψ = ρ ∧ ψ c = b ∧ F b = (r.active K ψ).F) :
    Pinned.DetectsOn {0, 1} ((pulledResidue w.j Y.V).map ρ) (w.π.dR.map ρ) F m := by
  let := w.dec
  obtain ⟨t, u, _, eq, ready⟩ := sector_mark good bounds
  have es := mark.trans eq.symm
  let y := w.j.lift t
  let betti := fun b : K =>
    ((F b).vecScale (LaurentSeries.mapHom σ)).map (castL (Y.c.P y).val)
  have cmp (b : K) (hb : b ∈ ({0, 1} : Set K)) (a : ℂ) (e : σ b = a)
      (ha : ‖a‖ ≤ Real.exp u) :
      let A := legFrame Y y (Pi.single w.t a)
      (∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) ∧
        betti b = framed (laurentMatrix A) Y.e := by
    obtain ⟨H, f, ψ, c, r, hf, hc, hF⟩ := rays b hb
    have mark' : (σ.comp ψ).comp f.ψ = X.X.H.eval t := by
      change σ.comp (ψ.comp f.ψ) = _
      rw [hf, es]
    unfold betti
    rw [hF, ← r.scale_active]
    exact r.at_sector _ mark' bounds.good ready a (by rw [RingHom.comp_apply, hc, e]) ha
  have unit : ‖(1 : ℂ)‖ ≤ Real.exp u := by
    rw [norm_one]
    exact Real.one_le_exp (zero_le_one.trans ready.one_le)
  have germ := leg_germ bounds.good ready
    (show ‖(Pi.single w.t 1 : Y.ι → ℂ)‖ ≤ Real.exp u by rw [Pi.norm_single]; exact unit)
  obtain ⟨analytic, one⟩ := cmp 1 (by simp) 1 σ.map_one unit
  have zero := (cmp 0 (by simp) 0 σ.map_zero (by rw [norm_zero]; exact (Real.exp_pos _).le)).2
  have h0 : (Pi.single w.t 0 : Y.ι → ℂ) = 0 := by
    funext i
    by_cases hi : i = w.t
    · rw [hi, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne hi]; rfl
  rw [h0] at zero
  exact Pinned.detectsOn_of_germ m w.π Y.G w.u w.t t ρ σ F
    (Pinned.loss_punctured eventually_rank_laurentMatrix) bounds.boundedDetector.finds es
    (Y.walk y (Pi.single w.t 1)) (leg_zero ..) (germ.mono fun _ h => h.1)
    (legFrame Y y (Pi.single w.t 1)) Y.e analytic
    (germ.filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.2)
    (zero.trans (zero_frame bounds.good ready)) one

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
