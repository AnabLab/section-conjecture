import SectionConjecture.LogBound.InitialMotions.WalkLimits
import SectionConjecture.LogBound.PriceChange.RawMotor

/-!
# The raw gates of the ordinary terminal walk

Pojunction 146–164 and trcal 449–495. Apply the marked transport on
every step, keeping the original turn at each shared vertex. The
same gate at a step gives both the day-level route identity and the
stable comparison used by the installation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.InitialMotions

open Filter Topology OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PeriodBounds HodgeBounds.FourierGates SurfaceEnergy.JetCost
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance
open PriceChange
open ScalarSteps (point turn)

variable {ι : Type} {F : Pod ι} {P : ∀ i, ThermalPrice.Thermal (F.W.t i)}
    {S : PeriodBounds.Mask (Safe F.C.mood)} [S.Full] {A : Safe F.C.mood}
    {s : Shape} {N d : ℕ} [NeZero N] {c : s.Code} {a : s.Q}
    {H t T B ζ τ k R ρ : ℝ} {C K m : ℕ}
    {D : ι → ℕ} [∀ j, NeZero (D j)] [InterpolationSystem]
    {x y : ι → s.Q → ℂ} {u v : s.Q → ℂ} (order : Fin d ≃ s.Q)

local notation "logs" => fun j i => walkLog order (x i) (y i) j
local notation "axis" => Fin.cons (α := fun _ => s.Q) a order
local notation "codes" => Fin.cons (α := fun _ => s.Code) c (fun _ => 0)
local notation "limPt" => walkLog order u v

set_option maxHeartbeats 400000 in
/-- Every edge uses one shared sequence of vertices and markings.
Only the ramp needs a code bound and admissibility tests on letters. -/
theorem walk_transport
    (h : ∀ᶠ i in F.W.U, F.W.price i = P i) (U : GHZ.System (modify F.W P))
    (p : Action s N A.post)
    (r : ∀ j i, Endpoint N (point ((logs) j i)))
    (μ : AbsoluteValue ℂ ℝ) (hμ : ∀ z, μ z = ‖z‖)
    (supply : DiskEstimates s C K τ H) (hN : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds c (H ^ C))
    (hu : s.AdmissibleEndpoint c H u) (hv : s.AdmissibleEndpoint c H v)
    (hx : Tendsto x F.W.thermalScale.U (𝓝 u)) (hy : Tendsto y F.W.thermalScale.U (𝓝 v))
    (fixed : ∀ᶠ i in F.W.thermalScale.U, EqOutside a (x i) (y i))
    (hH : 100 ≤ H) (hk : 2 ≤ k) (hR : R = signal k (m + 3))
    (tuned : Tuned F.W.thermalScale D (R * ρ) H)
    (budget : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (Y : Fin (d + 2) → Dome F.C S A)
    (z₁ z₂ : Fin (d + 2) → AuxiliaryCompletion F.C S A)
    (strip₁ : ∀ j, Strip (z₁ j) (AuxiliaryCompletion.o F.C S A) (R * t))
    (strip₂ : ∀ j, Strip (z₂ j) (AuxiliaryCompletion.o F.C S A) (R * T))
    (short : ∀ j, dist (Y j).val (z₁ j) ≤ R * ρ / 2)
    (deep : ∀ j, dist (Y j).val (z₂ j) ≤ R * ζ / 2)
    (menu : ∀ j, Bool → Bool → Finset (s.Label ((codes) j) ((axis) j) N))
    (good : ∀ j b b', ReturnLabels τ H K (menu j b b')
      ((limPt) (side j b)) ((limPt) (side j b')))
    (loops : ∀ j b b', ∀ l ∈ menu j b b',
      ∃ f : C(Circle, Dome F.C S A), dist (wCenter f) (Y (side j b')) ≤ R * τ / 2 ∧
        (∀ z, dist (f z) (Y (side j b)) ≤ R * B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (R := ThermalReg F.W.thermalScale)
              (MatrixIso.perm fun i => p i (l.jump z)) (Y (side j b)).val.cell) ≤ R * τ / 2) :
    let X := fun j => run (R := ThermalReg F.W.thermalScale)
      (turn p ((logs) j) (r j)) (Y j).val.cell
    ∃ g : Fin (d + 1) → (JetRegister A.post D ⇝ JetRegister A.post D),
      (∀ j, ∀ᶠ i in F.W.thermalScale.U,
        EqOutside ((axis) j) ((logs) j.succ i) ((logs) j.castSucc i) ∧
        Small μ ((codes) j) ((axis) j) (point ((logs) j.succ i)) ∧
        Small μ ((codes) j) ((axis) j) (point ((logs) j.castSucc i)) ∧
        ∀ L : Route N ((axis) j) (point ((logs) j.succ i)) (point ((logs) j.castSucc i)),
          evalGL i (g j) = L.port (p i) μ ((codes) j) (D i) (r j.succ i) (r j.castSucc i)) ∧
      ∀ j, dist (run (g j) (basePt (mode F.W.thermalScale D) ⊠ X j.succ))
          (basePt (mode F.W.thermalScale D) ⊠ X j.castSucc) ≤ 3 * 10 ^ 6 * (R * ρ) ∧
        ArchDecay.Within (W := F.W) (g j) (3 * 10 ^ 6 * (R * ρ)) := by
  intro X
  have fetch (j : Fin (d + 1)) (b b' : Bool) :
      ∃ B', ∀ᶠ i in F.W.thermalScale.U, HasLogDisks H B' (menu j b b')
        ((logs) (side j b) i) ((logs) (side j b') i) := by
    obtain ⟨B', hb⟩ := (good j b b').fetch
    have data := walk_limits order hx hy fixed j
    refine ⟨B', ?_⟩
    filter_upwards [((data.2.1 b).prodMk_nhds (data.2.1 b')).eventually hb,
      data.2.2 b b'] with i hi hfix
    exact hi hfix
  have leg (j : Fin (d + 1)) :=
    let ends := walk_ends order (show 0 ≤ H by linarith only [hH]) code hu hv j
    let data := walk_limits order hx hy fixed j
    scaled_marked_transport_of_menu h U p (fun b => r (side j b)) μ hμ supply hN ends.1
      ends.2 data.1 data.2.1 data.2.2 hH (fun b => Y (side j b)) hk hR tuned budget
      (fun b => z₁ (side j b)) (fun b => z₂ (side j b))
      (fun b => strip₁ (side j b)) (fun b => strip₂ (side j b))
      (fun b => short (side j b)) (fun b => deep (side j b)) (menu j)
      (fun b b' => (good j b b').test) (fetch j) (loops j)
  choose g read fee using leg
  exact ⟨g, read, fee⟩

end SectionConjecture.LogBound.InitialMotions
