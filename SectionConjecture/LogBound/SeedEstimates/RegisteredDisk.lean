import SectionConjecture.LogBound.SeedEstimates.TicketVisits
import SectionConjecture.LogBound.SeedEstimates.BinReduction

/-!
# Pay the preassigned central sample at the issued ticket

Trwindow 92–116, trmark 189–220 and trcal 349–363. The program and
its source pattern are fixed at issue. On the observed branch we only
compare the value at the specified circle and angular sector. Keep
the actual change of frame on every use of the marking in a tour.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters RootedSweep
open MarkedCharts Puiseux MovingGates
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {a : ThermalData k} (W : GridW a v.temp)
    (diag : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    (d₀ d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (y : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b))

/-- The central readings in the coordinates of the issued feeds.
The identity is used on unoccupied bins. -/
def central (s : ℂ) (α : ℝ) : HodgeState.Flags ι v.R :=
  fun b K j => placed (v.binShift d₀ b K j) (diag s α b K j)

theorem central_at (b : B) (g : Bin v.R b) (h : Occupied v.p b g) (θ : Spin) :
    v.marks (v.central diag d₀) arg θ b g.r g.g =
      placed (d₀ b g h) (v.marks diag arg θ b g.r g.g) := by
  classical
  simp only [marks, central, binShift, dite_eq_left h]

/-- Sufficient pointwise comparison when the central page uses the
transported incident feeds and the specified pattern. -/
theorem central_value (home : SampleProduct ι v.R v.Y)
    (feeds : v.m = M5.FrameReset.sample (v.binShift d₀) home) (s : ℂ) (α : ℝ) :
    v.m.sample v.temp.width (v.reads W (v.central diag d₀) s α) =
      home.sample v.temp.width (v.reads W diag s α) := by
  rw [feeds]
  exact M5.FrameReset.sample_eq (v.binShift d₀) home W (diag s α)

variable [Tangent.Current] {N det L : ℕ} {D : ℝ}
    {F : ∀ b, FrameCover (ι b) N det} (t : TicketTable F v.p v.ℓ v.σ)

set_option maxHeartbeats 400000 in
/-- Give the payment, the actual issued program and the visits as
one witness. The disk comparison is on the original diagonal flags.
It precedes the replacement of those flags by paid approximations. -/
theorem disk_at_ticket [Arena.Facts] {C : ℝ}
    (he : 0 < ε) (ok : Ready k v.m v.p)
    (angle : ∀ θ, arg θ = (v.ℓ.d : ℕ) * Complex.arg (θ false))
    (home : ℂ → ℝ → a.c.fuel.A v.Y) (target : ℂ → a.c.fuel.A v.Y)
    (spec : SpecAt v.temp.width k (v.ℓ.S true) C (ε/32) home target (Set.range arg))
    (compare : ∀ s : ℂ, ‖s‖ = Real.exp (-v.ℓ.S true) → ∀ α ∈ Set.range arg,
      v.m.sample v.temp.width (v.reads W (v.central diag d₀) s α) = home s α)
    (bound : √(Nat.card v.m.src.J : ℝ) * (4 * Real.exp (-k/4)) ≤ ε/32 * √(Real.log k))
    (regular : ∀ θ b K q, ¬ Occupied v.p b ⟨K, q⟩ →
      let x := v.marks diag arg θ b K q
      x.Regular ∧ x.B.L < N)
    (rows : ∀ b g h, RegisteredRow v.p F t.wire t.point t.ticket W D L
      (v.marks diag arg) b g h (d₀ b g h) (d b g h) (y b g h)) :
    let p := v.reframe (v.binShift d)
    p = v.reframe (v.binShift t.representative) ∧
    ∃ notes : ℂ → ℝ → HodgeState.Flags ι v.R,
      Ready k p.m p.p ∧
      v.UsesBins arg d (fun b g h => placed (d₀ b g h) ∘ y b g h) (v.binShift d) notes ∧
      (∀ θ b K q, let x := p.marks notes arg θ b K q
        x.Regular ∧ x.B.L < N) ∧
      SlotTours (ι := ι) (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
        (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
        v.p t.written t.letters (fun j => (F j.1).G.chart) (fun j => (F j.1).V j.2)
        k p.temp.width D L det N (p.marks notes arg) ∧
      SpecAt p.temp.width k (p.ℓ.S true) C (ε/16)
        (fun s α => p.m.sample p.temp.width (p.reads W notes s α)) target (Set.range arg) := by
  intro p
  have start : SpecAt v.temp.width k (v.ℓ.S true) C (ε/32)
      (fun s α => v.m.sample v.temp.width (v.reads W (v.central diag d₀) s α))
      target (Set.range arg) := by
    refine ⟨spec.holo, spec.caps, ?_, spec.center⟩
    intro s hs α hα
    rw [compare s hs α hα]
    exact spec.circle s hs α hα
  have full := v.paid_at_bins (N₀ := N) W (v.central diag d₀) arg d
    (fun b g h => placed (d₀ b g h) ∘ y b g h) he ok angle target start bound
  have get : ∃ notes : ℂ → ℝ → HodgeState.Flags ι v.R,
      Ready k p.m p.p ∧
      v.UsesBins arg d (fun b g h => placed (d₀ b g h) ∘ y b g h) (v.binShift d) notes ∧
      (∀ θ b K q, let x := p.marks notes arg θ b K q
        x.Regular ∧ x.B.L < N) ∧
      SpecAt p.temp.width k (p.ℓ.S true) C (ε/16)
        (fun s α => p.m.sample p.temp.width (p.reads W notes s α)) target (Set.range arg) := by
    apply full
    · intro θ b K q h
      exact ⟨placed_regular _ _ (regular θ b K q h).1, (regular θ b K q h).2⟩
    · intro b g h θ
      rw [central_at v diag arg d₀ b g h θ, Function.comp_apply, placed_dist]
      exact (rows b g h).2.2.1 θ
    · intro b g h θ
      exact ⟨placed_regular _ _ ((rows b g h).2.1 θ).1, ((rows b g h).2.1 θ).2⟩
  obtain ⟨notes, ready, marks, fits, disk⟩ := get
  refine ⟨v.reframe_binShift_eq d _ (t.reduction rows), notes, ready, marks, fits,
    t.visits rows _ ?_, disk⟩
  intro b g h θ
  have move := placed_undo (d₀ b g h) (d₀ b g h * d b g h) (y b g h θ)
  rw [inv_mul_cancel_left] at move
  exact ((marks b g h).2 θ).trans move

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
