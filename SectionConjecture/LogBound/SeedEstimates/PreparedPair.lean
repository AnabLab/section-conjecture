import SectionConjecture.LogBound.SeedEstimates.TicketAtFormat
import SectionConjecture.LogBound.SeedEstimates.PreparedPayment

/-!
# The paired reading of the page prepared at issue time

Trchoice 348–425, trmark 189–220 and 298–318, trcal 114–189. On the page
prepared at issue time, the payment of `paid_prepared` supplies the inputs of
`pair_reading` that come from the observation: the ready sample, the fitting
notes, the tours over the written tickets and the paid disk. The remaining
inputs are fixed at issue, or are measured on the actual day and passed on
unchanged. The program comparison is the one of the prepared page itself.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice DigitWindows LimitStates
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Matrix MarkedCharts MovingGates MumfordTate.Spec ArchSlice Wire.Letters RootedSweep
open scoped Grid Alphabet UpperHalfPlane

local instance preparedPairInterpolationSystem : InterpolationSystem := recovery.sky
local instance preparedPairOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance preparedPairArenaFacts : Arena.Facts := Arena.Facts.holds

universe u

variable {B : Type} [Fintype B] {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {n : Λ → FI} (r : SourceRecipe Λ)
    (b : CentralBand) (w i : ℕ) (D : FI)
    (seats : ∀ l, LeafSeat I R (fun _ : ℕ => b.preimage w) (n l))
    {Uf : Ultrafilter ℕ} {τ : ℕ → ℕ} {A : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample ((w ^ 2 : ℕ) : ℝ) Uf τ A} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (shift : a.c.fuel.SynchronizedShift a.c.fuel.A) (reg : Regime)
    (W : GridW (retained a) GridInputs.cap)
    {U : Type} (g gC : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
    (ℓ : PrescribedBranch ℂ) (C ε κ : ℝ)
    {N det : ℕ} (F : ∀ j, FrameCover (cols I j) N det)
    {φ : Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
      (Band.regionWire (b.preimage w) D).X}
    {y : ℂ → a.c.fuel.A (Band.regionWire (b.band w) D).X}
    [Tangent.Current]

local notation "pages₀" => fun l => LeafSeat.page (seats l) i
local notation "k₀" => ((w ^ 2 : ℕ) : ℝ)
local notation "page₀" => r.page (b.preimage w) (pages₀)

set_option maxHeartbeats 400000 in
/-- **The paired reading on the prepared page** (trchoice 348–425,
trmark 189–220, 298–318). The page prepared at issue time on the ticket table
`s` is paid at the prescribed pattern and disk (`paid_prepared`). Its notes,
tours and disk are the inputs of `pair_reading`, so the moving program of the
pair is that page and both chart maps survive. The remaining premises are
the issue-time format bounds and the measured inputs, unchanged. -/
theorem prepared_pair {H : ℝ} {L : ℕ} {X : Type} [AddCommGroup X]
    (pt : a.c.fuel.A X) (eM : X ≃+ (Band.regionWire (b.band w) D).X)
    (he : 0 < ε)
    (raw : AdmitsUsing r (pages₀) b w D W gC ℓ C ε κ (run eM.toEquiv pt) φ y)
    (pick : ∀ j, R j (b.preimage w).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (fitsHome : ∀ ν j θ,
      let x := g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N)
    (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
    (budget : Budget (cols I) m GridInputs.cap.width J
      (wireAmplitude (cols I) m J GridInputs.cap) ε)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ) {σ : qbar →+* ℂ}
    (s : TicketTable F q ℓ σ)
    (ready : Ready k₀ (Moving.ofPage budget b w D page₀ q φ probe t s.rows).m q)
    (bound : √(Nat.card (Moving.ofPage budget b w D page₀ q φ probe t s.rows).m.src.J : ℝ) *
      (4 * Real.exp (-k₀/4)) ≤ ε/32 * √(Real.log k₀))
    (d₀ d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
    (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
    (rows : ∀ j l h, RegisteredRow q F s.wire s.point s.ticket W H L
      ((Moving.ofPage budget b w D page₀ q φ probe t s.rows).marks
        (homeFlags b w g pick ν q) (rootAngle ℓ)) j l h (d₀ j l h) (d j l h) (paid j l h))
    (same : ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (rootAngle ℓ),
      ∀ l, let j := (seats l).block
        ∀ h : Occupied q j ⟨b.preimage w, pick j⟩,
          recenter (gC ν j (b.preimage w) (pick j) z α) W (b.preimage w) =
            recenter (placed (d₀ j ⟨b.preimage w, pick j⟩ h)
              (g ν j (b.preimage w) (pick j) z α)) W (b.preimage w))
    {e η G err ρ Hc : ℝ} {M rank : ℕ}
    {D₀ H₀ u₀ t₀ C₀ : ℝ} {m₀ n₀ jets h : ℕ}
    (hJ : 0 ≤ J) (power : ℓ.S true = k₀ ^ e) (exponent : e ≤ reg.βmax)
    (inner : ∀ β ≤ reg.βmax, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-reg.C * k₀) → s ∈ specDom (k₀ ^ β))
    (span : Lengths.span ((m : ℝ) * m) GridInputs.cap.width J (ε / 4) ≤ reg.L)
    (rate : 0 < ρ)
    (small : GridInputs.cap.width * (2 * wireBound (cols I) m J + GridInputs.cap.width) *
        (2 * √(wireBound (cols I) m J) * ρ) ≤
      (((Moving.ofPage budget b w D page₀ q φ probe t s.rows).bill L H M).e / 2) ^ 2)
    (price : Paired.PricedEntry (cols I) ((Moving.ofPage budget b w D page₀ q φ probe t
        s.rows).bill L H M) η G (wireAmplitude (cols I) m J GridInputs.cap)
      (J + GridInputs.cap.width) err D₀ H₀ u₀ t₀ C₀ m₀ n₀ jets h
      (Wire.formatRows (cols I) det) a.c.fuel)
    (grades : AllGrades (cols I) W N budget.η)
    (card : ∀ j, Fintype.card (cols I j) ≤ rank)
    (pair : ∀ c : TensorBand, Fintype.card c.n ≤ rank →
      ∀ A : Pairing c.n, A.L < N → PairingBounds c A W H (err * η) h)
    (large : H ≤ Hc)
    (grid : OnGrid (cols I) m W J ((Moving.ofPage budget b w D page₀ q φ probe t
        s.rows).bill L H M).e ρ
      (Located (ι := cols I) (fun j : Σ c, (F c).Tag => (F j.1).G.chart)
        (fun j : Σ c, (F c).Tag => (F j.1).V j.2) Hc k₀))
    (issue : ∀ j l occ, (s.written j l occ).Issued k₀ D₀ H₀ u₀ t₀ C₀ m₀ n₀ jets)
    (card₀ : ∀ j l occ, (s.written j l occ).S.C.holes.card ≤ h)
    (deep : ∀ j l occ, Moving.firstJets ≤ (s.written j l occ).C)
    {c : ℕ} {ξ : ℝ} (lower : ((c + 3 : ℕ) : ℝ) ≤ C) (upper : C ≤ reg.C)
    (cost : κ ≤ ξ / 512 * ScaleCap.width)
    (η' : ℝ) (scalar : Program k₀ η' J ε)
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ j, Fintype (scalar.ι j)] [∀ j, DecidableEq (scalar.ι j)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ j r g, (f j r g).m = (x θ j r g).m)
    (close : ∀ θ j r g, dist ((f j r g).roll ω) ((x θ j r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k₀))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k₀))
    (fixed : scalar.Calibration (retained a) shift (fun θ => HodgeState.states ω (x θ)))
    (movingWidth : GridInputs.cap.width ≤ ScaleCap.width)
    (scalarWidth : scalar.temp.width ≤ ScaleCap.width)
    {X' : Type} [AddCommGroup X'] (eA : X' ≃+ scalar.Y)
    (original : EntryPrograms k₀ J ε)
    (read : entryPrograms (s.prepared budget b w D page₀ φ probe t) scalar = original)
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ j, Finite (ι' j)]
    (blocks : B = B') (columns : HEq (cols I) ι') :
    ∃ q' : ArchSlice.Paired a ι' shift reg η J ε e G M,
      entryPrograms q'.moving q'.scalar = original ∧
      ∃ (j : X ≃+ q'.moving.Y) (j' : X' ≃+ q'.scalar.Y),
        HEq j eM ∧ HEq j' eA ∧
        q'.moving.temp.width ≤ ScaleCap.width ∧ q'.scalar.temp.width ≤ ScaleCap.width ∧
        dist (q'.y 0) (run j.toEquiv pt) ≤
          ξ / 512 * (ScaleCap.width * √(Real.log k₀)) := by
  obtain ⟨root, main⟩ := paid_prepared r b w i D seats W g ℓ C ε κ (run eM.toEquiv pt) F gC
    (H := H) (L := L) he raw pick chosen fitsHome
  obtain ⟨prep, notes, ready', _, fits, tours, spec⟩ :=
    main ν q budget probe t s ready bound d₀ d paid rows same
  obtain ⟨q', programs, -, charts⟩ :=
    pair_reading ((Moving.ofPage budget b w D page₀ q φ probe t s.rows).reframe
        ((Moving.ofPage budget b w D page₀ q φ probe t s.rows).binShift d))
      shift W notes (rootAngle ℓ) reg (e := e) (η := η) (G := G) (err := err) (ρ := ρ)
      (H := Hc) (D₁ := H) (M := M) (rank := rank) (N₀ := N) (h := h) (det := det) (L := L)
      (D₀ := D₀) (H₀ := H₀) (u := u₀) (t₀ := t₀) (C₀ := C₀) (m := m₀) (n₀ := n₀)
      (jets := jets)
      ready' he hJ power exponent inner span rate
      small price grades fits card pair (fun j : Σ c, (F c).Tag => (F j.1).G.chart)
      (fun j : Σ c, (F c).Tag => (F j.1).V j.2)
      large grid s.written s.letters rfl issue card₀ deep tours y (c := c) (C' := C) (κ := κ)
      (ξ := ξ) lower upper spec pt eM
      root cost η' scalar paths cusp ω x f hd mark close room height still fixed movingWidth
      scalarWidth eA original (by rw [prep]; exact read) blocks columns
  exact ⟨q', programs, charts⟩

end SectionConjecture.LogBound.SeedEstimates.M5
