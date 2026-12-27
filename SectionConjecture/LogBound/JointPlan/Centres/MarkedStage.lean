import SectionConjecture.LogBound.SeedEstimates.MarkedSpec
import SectionConjecture.LogBound.JointPlan.Centres.CentreTarget
import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# The direct moving disk at the nominated target

For M5, take the measured reading of the analytic output case at all
markings on the sector. Compare the same disk at zero to the nominated
moving target using the dyadic change of coordinates. The constant in
the inner radius of the disk is separate from the depth of the cusp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Tape Fits ReindexesFlags)
open Centres Centres.WireSide MarkedWires MarkedSystems FormalFlags Jet.PowerFrame Availability
open Wire Wire.Register DiskCentre SeedEstimates

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

private theorem fixed_positive (x : ℝ) (hx : 0 < x) : ∀ᵂ M, 0 < st (☆x : ★ℝ) := by
  obtain ⟨n, hn, h⟩ := Real.exists_nat_pos_inv_lt hx
  eventually M =>
  have hp : 0 < st (((☆n : ★ℕ) : ★ℝ)⁻¹) := by
    rw [‡(st_inv_fixed n)]
    exact inv_pos.mpr (by exact_mod_cast hn)
  have le : ((☆n : ★ℕ) : ★ℝ)⁻¹ ≤ ☆x := by
    transfer
    exact h.le
  exact hp.trans_le ((limited_of_st_ne_zero hp.ne').st_mono (‡(limited_fixed x)) le)

private theorem page_width : ∀ᵂ M, diskCap.width = ☆(GridInputs.cap.width) := by
  eventually M =>
  transfer
  simp [diskTherm, Therm.width, GridInputs.cap, ScaleCap]

/-- The analytic output and the prescribed display give one StageSpec for
all markings. The direct reading uses half of the circle allowance. -/
theorem stage_direct (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) {N : ℕ → Type} (S C' : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E]
      [DecidableEq (columns Z.moving).E] (i : ★ ℕ) {c : ℕ}
      (m : GridSystem (Active.value u i) (Q.arenaAt i) c)
      (hβ : m.Generic (Active.Stage.sample σ i)) {X Y : Case (columns Z.moving).E} {R : ℕ}
      {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p (columns Z.moving).E)
      (U : GL (columns Z.moving).E (★ℤ_[2]))
      (r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
        (((a.labels s sch.scale).band i).line (columns Z.moving).E))
      (width : rig.width = diskCap.width),
      let k := Active.value u i
      let β := Active.Stage.sample σ i
      let J := (a.labels s sch.scale).band i
      let D := ☆(sector i)
      r.Mirrors (J.pMap U⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt W i) j) (m.node j)) →
      ☆(Fits P (B i).F) → ☆(Fits P (B i).G) →
      (∀ j, |asVec ℝ (columns Z.moving).E ✧((B i).w) j| ≤ P) →
      CentralDisplay (I := (columns Z.moving).E) k Y ✧((B i).F) ✧((B i).G) ✧((B i).w) →
      Y.Costs k R → Valid k J → X.Costs k R → X.NearCases k β (c + 3) Y →
      OrientationData.ComesFromEngine (Q.arenaAt i) → 1 ≤ c →
      Wide k (OrientationData.margin R) J → BoundLE Limited p → Holds p k → Both p X.rack →
      X.F = A.F 0 → Huge ☆(S i) → ☆(S i) ≤ k → BoundLE p (Subpower (sExp ☆(S i))) →
      ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      (∀ z, cnorm z = sExp (-☆(S i)) → ∀ (ν : ★(N i)) (θ : ★ℝ), ☆(θ ∈ D) → ∃ v,
        (m.toRegisterModel.recast diskCap width).Rep v
          (untwist (dyGL U) ((Active.measure m hβ).run J {X with F := A.F z})) ∧
        Near (sLog k) v ((lineSamples a s Q smp i ν).at z θ)) →
      ((☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register (Q.arenaAt i)) =
        (r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
          k β ✧((B i).F) ✧((B i).G) ✧((B i).w)).band J)).shift (diskCap.lo - rig.lo)) →
      StageSpec (fun _ => GridInputs.cap.width) (fun j => (u j : ℝ)) S C' (fun _ => ε / 32)
        (fun j => κ * √(Real.log (u j : ℝ))) sector smp Pt i := by
  obtain ⟨n, hn, h⟩ := Real.exists_nat_pos_inv_lt hκ
  eventually M =>
  intro _ _ _ _ i c m hβ X Y R p _ A U r width k β J D hr sound hF hG hw display hc valid costs
    near warm hc₀ wide low scale rack origin large le bound deep circle target
  let e : OrientationData k β (Q.arenaAt i) c := ⟨m, hβ⟩
  have ht : diskCap.width = ☆((fun _ : ℕ => GridInputs.cap.width) i) := by
    rw [‡page_width]
    transfer +merge
    rfl
  have he : 0 < st ☆((fun _ : ℕ => ε / 32) i) := by
    have eq : ☆((fun _ : ℕ => ε / 32) i) = (☆(ε / 32) : ★ℝ) := by
      transfer +merge
      rfl
    rw [eq]
    exact ‡(fixed_positive (ε / 32) (by positivity))
  obtain ⟨y, hy, hm⟩ := ‡M5.marked_spec e width A (dyGL U) (lineSamples a s Q smp i)
    ☆(sector i) warm hc₀ costs wide low scale rack origin (dy_both U) large le bound deep
    ht he circle
  refine ‡(stage_spec a s Q P W u σ B (fun _ => GridInputs.cap.width) (fun j => (u j : ℝ))
    S C' (fun _ => ε / 32) sector smp Pt κ n hn h.le) i y r hy target ?_
  exact ‡(centre_probe_dy_near a s Q P W u σ B) i m hβ y U r hr sound hF hG hw display hc
    valid costs.good near hm

end SectionConjecture.LogBound.JointPlan.ProbeProducts
