import SectionConjecture.LogBound.SeedEstimates.HomeRestrictions
import SectionConjecture.LogBound.SeedEstimates.ReframeProduct
import SectionConjecture.LogBound.SeedEstimates.ObservedTicket

/-!
# A prescribed home on the original ticket torsor

Trmark 189–220 and trchoice 348–425. A second ticket prescribes the
home before the branch and the embedding are read. The relative change
of frame is thus fixed too. At a measured return it suffices to identify
the nominated marking modulo the kernel at the occupied seed feeds.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters RootedSweep
open MarkedCharts Puiseux MovingGates
open scoped Grid Alphabet Real

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {N det : ℕ} {F : ∀ b, FrameCover (ι b) N det} {k J ε : ℝ}

namespace TicketTable

section
variable {R : B → ℕ → Type} {n : ℕ} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (t : TicketTable F p ℓ σ)
    (u : ∀ b g h, Wire.Ticket (t.written b g h))

/-- Prescribe one home on the original formal wire. On unused bins
one may take the original ticket itself. -/
def homeTable : TicketTable F p ℓ σ := { t with ticket := u }

/-- Lift the relative change using only the two prescribed tickets. -/
def homeLift (b) (g : Bin R b) (h : Occupied p b g) : GL (ι b) ℤ_[2] :=
  (t.homeTable u).representative b g h * (t.representative b g h)⁻¹

/-- Read the home ticket and the central ticket on the original wire. -/
theorem homeLift_product (b) (g : Bin R b) (h : Occupied p b g) :
    reduceP g.r (t.homeLift u b g h) * t.matrix b g h = (t.homeTable u).matrix b g h := by
  rw [homeLift, map_mul, map_inv, t.reduce_representative,
    (t.homeTable u).reduce_representative, inv_mul_cancel_right]

/-- One sufficient comparison for the product. The crossing and the shift
belong to the same nomination as the integral change being tested. -/
theorem home_at_nomination [Tangent.Current] (b) (g : Bin R b) (h : Occupied p b g)
    {wet : (t.wire b g h).Wet} {fuel : ThermalData k} {temp : Therm}
    {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth (ι b)}
    {x : FrameCover.Crossing (t.point b g h) wet W D diag}
    {shift : (t.wire b g h).M.G} {total : GL (ι b) ℤ_[2]}
    (paid : x.ProjectsProduct shift total)
    (agree : let w := t.wire b g h
      (t.point b g h).HomeOnLevel (F := F b) (u b g h) 1 (w.M.F.push shift (w.γ 0).1)) :
    (t.homeTable u).matrix b g h = reduceP g.r total := by
  have eq := (t.point b g h).home_product (F := F b) (u b g h) 1 wet shift rfl agree
  rw [map_one, one_mul] at eq
  exact eq.trans paid.2.symm

end

namespace OnChart

variable [Tangent.Current] [Fintype B] {v : Moving ι k J ε} {Y : Type}
    {t : TicketTable F v.p v.ℓ v.σ} {written : v.r = t.rows} {q : v.Chart Y}
    (a : t.OnChart written q)

set_option maxHeartbeats 400000 in
/-- The original program is recovered at the new embedding. The centre
is prepared before the observation. Its equality on the whole disk
supplies the circle comparison for `Moving.disk_at_ticket`. -/
theorem prescribed_home (u : ∀ b g h, Wire.Ticket (t.written b g h))
    (home : SampleProduct ι v.R v.Y) (ready : Ready k home v.p)
    (input : v.m = M5.FrameReset.sample (v.binShift (t.homeTable u).representative) home)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = v.ℓ.d)
    (S : Y → ℝ) (ψ : Y → Circle)
    (W : ∀ z, (v.r z).A → ℝ) (hW : ∀ z b, W z ((v.r z).axis b) = ℓ'.S b)
    (phase : ∀ z, (v.r z).A → Circle)
    (hS : ∀ z, S ∘ q.wire z = W z) (hψ : ∀ z x, phase z x = ψ (q.wire z x))
    {fuel : ThermalData k} (grid : GridW fuel v.temp) {D : ℝ} {L : ℕ}
    (diag : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    (d₀ d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (y : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b))
    (rows :
      let r := t.reread ℓ' σ' hd (fun b g h => S ∘ a.wire b g h)
        (a.axis ℓ' S W hW hS) (fun b g h => ψ ∘ a.wire b g h)
      let obs := (v.reread ℓ' σ' hd W hW phase).moving
      ∀ b g h, RegisteredRow v.p F r.wire r.point r.ticket grid D L
        (obs.marks diag arg) b g h (d₀ b g h) (d b g h) (y b g h))
    (hit : ∀ b (g : Bin v.R b) (h : Occupied v.p b g), v.ReadsBin home b g →
      (t.homeTable u).matrix b g h = reduceP g.r (d₀ b g h * d b g h)) :
    let mC := M5.FrameReset.sample (v.binShift (t.homeLift u)) home
    let r := t.reread ℓ' σ' hd (fun b g h => S ∘ a.wire b g h)
      (a.axis ℓ' S W hW hS) (fun b g h => ψ ∘ a.wire b g h)
    let obs := (v.reread ℓ' σ' hd W hW phase).moving
    let centre : Moving ι k J ε := { obs with m := mC }
    centre.r = r.rows ∧ centre.reframe (centre.binShift d) = obs ∧
      Ready k centre.m centre.p ∧
      ∀ s α, centre.m.sample centre.temp.width (centre.reads grid (centre.central diag d₀) s α) =
        home.sample centre.temp.width (centre.reads grid diag s α) := by
  intro mC r obs centre
  let original : Moving ι k J ε := { obs with m := home }
  have product : (fun b g h => t.homeLift u b g h * t.representative b g h) =
      (t.homeTable u).representative := by
    funext b g h
    exact inv_mul_cancel_right ((t.homeTable u).representative b g h) (t.representative b g h)
  have issued : centre.reframe (centre.binShift r.representative) = obs := by
    refine (original.reframe_binShift_mul (t.homeLift u) t.representative).trans ?_
    refine (congrArg (fun e => original.reframe (original.binShift e)) product).trans ?_
    exact congrArg (fun m : SampleProduct ι v.R v.Y => { obs with m := m }) input.symm
  have paid : ∀ b g h, RegisteredRow centre.p F r.wire r.point r.ticket grid D L
      (centre.marks diag arg) b g h (d₀ b g h) (d b g h) (y b g h) := rows
  refine ⟨a.chart_rows ℓ' σ' hd S ψ W hW phase hS hψ,
    (centre.reframe_binShift_eq d r.representative
    (r.reduction paid)).trans issued, M5.FrameReset.ready (v.binShift (t.homeLift u))
      home v.p ready, ?_⟩
  exact (centre.registered_home home (t.homeLift u) d₀ r grid diag arg rfl paid
    (fun b g h used => (t.homeLift_product u b g h).trans (hit b g h used))).2

end OnChart
end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
