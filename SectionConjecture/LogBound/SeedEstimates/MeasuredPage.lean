import SectionConjecture.LogBound.BoundaryCosts.PaidGrades

/-!
# The moving disk and the visits at a common price

Trcal 62–63, 114–189 and 193–312. Retain the chart and the visits on
each issued wire when installing the disk. The full defect and the
selected traversals use the same moving family at every angle.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open MarkedCharts MovingGates MumfordTate.Spec ArchSlice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

section
variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)]
    [∀ b, DecidableEq (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {a : ThermalData k} (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW a v.temp) (φ : ℂ → ℝ → HodgeState.Flags ι v.R)
    (arg : Spin → ℝ) (reg : Regime)

local notation "notes" => v.marks φ arg
local notation "bound" => wireBound ι v.N J

/-- The full marked family on the generating line installs one moving disk.
At every selected grade keep the location, the shifted visits and
the traversal for the same letters, angles and labels. -/
theorem moving_on_line {e η G err ρ H D₁ : ℝ} {M rank N₀ h det L : ℕ}
    {D₀ H₀ u t₀ C₀ : ℝ} {m n₀ jets : ℕ}
    (ready : Ready k v.m v.p) (he : 0 < ε) (hJ : 0 ≤ J)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ reg.βmax)
    (inner : ∀ β ≤ reg.βmax, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-reg.C * k) → s ∈ specDom (k ^ β))
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ reg.L)
    (rate : 0 < ρ)
    (small : v.temp.width * (2 * bound + v.temp.width) * (2 * √bound * ρ) ≤
      ((v.bill L D₁ M).e / 2) ^ 2)
    (price : Paired.PricedEntry ι (v.bill L D₁ M) η G v.A
      (J + v.temp.width) err D₀ H₀ u t₀ C₀ m n₀ jets h
      (Wire.formatRows ι det) a.c.fuel)
    (grades : AllGrades ι W N₀ v.budget.η)
    (fits : ∀ θ b K q, let x := (notes) θ b K q
      x.Regular ∧ x.B.L < N₀)
    (card : ∀ b, Fintype.card (ι b) ≤ rank)
    (pair : ∀ b : TensorBand, Fintype.card b.n ≤ rank →
      ∀ A : Pairing b.n, A.L < N₀ → PairingBounds b A W D₁ (err * η) h)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j)) (large : D₁ ≤ H)
    (grid : OnGrid ι v.N W J (v.bill L D₁ M).e ρ
      (Located (ι := ι) E V H k))
    (issued : ∀ z, (v.r z).Issued k D₀ H₀ u t₀ C₀ m n₀ jets)
    (holes : ∀ z, (v.r z).S.C.holes.card ≤ h)
    (letters : ∀ z, (v.r z).Letters)
    (first : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
      Moving.firstJets ≤ (v.r z).C)
    (walk : ∀ z (wet : (v.r z).Wet),
      let x := selected v.p (notes) z
      (letters z).TourAt wet k v.temp.width D₁ L det N₀
        (fun θ => inBand (band ι v.p z) (x θ))
        (fun θ => (labels (x θ) (v.p.bin z).r).toEquiv)
        (fun θ => ChartStart (ι := ι) E V z.1 (x θ)))
    (y : ℂ → a.c.fuel.A v.Y) {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    (spec : SpecAt v.temp.width k (v.ℓ.S true) reg.C (ε / 16)
      (fun s u => v.m.sample v.temp.width (v.reads W φ s u)) y sector) :
    (∀ θ, (songs W (notes) θ).Still v.temp.width (v.budget.η * Real.log k)) ∧
    ∃ cal : v.Calibration a I (songs W (notes)) η G M,
      cal.L = L ∧ cal.D = D₁ ∧ cal.δ = err ∧
      (∀ z θ, let wet := (v.r z).wet_of_room (cal.price.room z)
        let x := selected v.p (notes) z θ
        Located (ι := ι) E V H k z.1 x ∧
        Nonempty (ShiftedBandVisits (letters z) wet θ (labels x (v.p.bin z).r).toEquiv W
          (inBand (band ι v.p z) x) D₁ (err * η) L) ∧
        Nonempty (ArchSlice.Traversal W (notes) ρ η L D₁ err z (v.r z) wet θ)) ∧
      ∀ᶠ b in I.season.L, Nonempty (SeedEstimates.Disk v.ℓ (RingHom.id ℂ) cal.gates
        v.prep v.q J v.t I y reg.L reg.C ε b) := by
  have defect : ∀ θ, (songs W (notes) θ).Still v.temp.width
      (v.budget.η * Real.log k) := by
    apply grades
    intro θ b K q
    exact ⟨(fits θ b K q).1, (fits θ b K q).2.le⟩
  have tests := price.2 v.r issued holes
  have both (z : B × Fin v.N) (wet : (v.r z).Wet) :=
    (letters z).located_tour wet (ι := ι) (E := E) (V := V) (i := z.1)
      (zero_le_one.trans ready.one) large (holes z) (fun θ =>
        inBand_pairing _ _ pair (card z.1) (fits θ z.1 (v.p.bin z).r (v.p.bin z).g).2)
      (walk z wet)
  obtain ⟨banked, traverse⟩ := grid v.p ready.plan
  have trips (z : B × Fin v.N) (θ : Spin) (wet : (v.r z).Wet) :
      Nonempty (ArchSlice.Traversal W (notes) ρ η L D₁ err z (v.r z) wet θ) := by
    obtain ⟨trip⟩ := (both z wet).2.1 θ
    exact traverse _ z θ ((both z wet).1 θ) (letters z) trip
  have rows := Wire.reduces_formatRows ι det
  let cal := Moving.Calibration.of_issued_paths v I W (notes) hJ ready tests price.1 rate.le
    small banked (fun z θ => trips z θ _) (fun z hz =>
      ⟨first z hz, (both z _).2.2.vertical IsVertex.zero_arc_support ((rows z.1).band rfl)⟩)
  refine ⟨defect, cal, rfl, rfl, rfl, ?_, ?_⟩
  · intro z θ wet
    exact ⟨(both z wet).1 θ, (both z wet).2.1 θ, trips z θ wet⟩
  · exact v.budget.moving (state := v.reads W φ) (arg := arg)
      he hJ v.temp.width_nonneg ready cal.paid.room power exponent inner cal.verified.1
      defect cal.verified.2 angles spec span

end

variable [Tangent.Current] {B : Type} [Fintype B] {n : B → Type} [∀ b, Fintype (n b)]
    [∀ b, DecidableEq (n b)] {k J ε : ℝ} (v : Moving (fun b => n b × n b) k J ε)
    {a : ThermalData k} (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW a v.temp) (g : ∀ b (K : Region), v.R b K.len → Displaced.Grade (n b))
    (arg : Spin → ℝ) (reg : Regime)

local notation "notes" => v.marks (v.pairedNotes g) arg
local notation "bound" => wireBound (fun b => n b × n b) v.N J

/-- The actual circle of the paired grades installs one moving disk.
At every selected grade keep the location, the shifted visits and
the traversal for the same letters, angles and labels. -/
theorem moving {e η G err ρ H D₁ : ℝ} {M rank N₀ h det L : ℕ}
    {D₀ H₀ u t₀ C₀ : ℝ} {m n₀ jets : ℕ}
    (ready : Ready k v.m v.p) (he : 0 < ε) (hJ : 0 ≤ J)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ reg.βmax)
    (inner : ∀ β ≤ reg.βmax, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-reg.C * k) → s ∈ specDom (k ^ β))
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ reg.L)
    (rate : 0 < ρ)
    (small : v.temp.width * (2 * bound + v.temp.width) * (2 * √bound * ρ) ≤
      ((v.bill L D₁ M).e / 2) ^ 2)
    (price : Paired.PricedEntry (fun b => n b × n b) (v.bill L D₁ M) η G v.A
      (J + v.temp.width) err D₀ H₀ u t₀ C₀ m n₀ jets h
      (Wire.formatRows (fun b => n b × n b) det) a.c.fuel)
    (grades : AllGrades (fun b => n b × n b) W N₀ v.budget.η)
    (fits : ∀ b K q, (g b K q).Fits N₀ (v.ℓ.S true) arg)
    (card : ∀ b, Fintype.card (n b) * Fintype.card (n b) ≤ rank)
    (pair : ∀ b : TensorBand, Fintype.card b.n ≤ rank →
      ∀ A : Pairing b.n, A.L < N₀ → PairingBounds b A W D₁ (err * η) h)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) ((fun b => n b × n b) j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j)) (large : D₁ ≤ H)
    (grid : OnGrid (fun b => n b × n b) v.N W J (v.bill L D₁ M).e ρ
      (Located (ι := fun b => n b × n b) E V H k))
    (issued : ∀ z, (v.r z).Issued k D₀ H₀ u t₀ C₀ m n₀ jets)
    (holes : ∀ z, (v.r z).S.C.holes.card ≤ h)
    (letters : ∀ z, (v.r z).Letters)
    (first : ∀ z, Adapter.volume (band (fun b => n b × n b) v.p z) J v.temp.width k ≠ 0 →
      Moving.firstJets ≤ (v.r z).C)
    (walk : ∀ z (wet : (v.r z).Wet),
      let x := selected v.p (notes) z
      (letters z).TourAt wet k v.temp.width D₁ L det N₀
        (fun θ => inBand (band (fun b => n b × n b) v.p z) (x θ))
        (fun θ => (labels (x θ) (v.p.bin z).r).toEquiv)
        (fun θ => ChartStart (ι := fun b => n b × n b) E V z.1 (x θ)))
    (y : ℂ → a.c.fuel.A v.Y) {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    (spec : SpecAt v.temp.width k (v.ℓ.S true) reg.C (ε / 16)
      (fun s u => v.m.sample v.temp.width (v.reads W (v.pairedNotes g) s u)) y sector) :
    (∀ θ, (songs W (notes) θ).Still v.temp.width (v.budget.η * Real.log k)) ∧
    ∃ cal : v.Calibration a I (songs W (notes)) η G M,
      cal.L = L ∧ cal.D = D₁ ∧ cal.δ = err ∧
      (∀ z θ, let wet := (v.r z).wet_of_room (cal.price.room z)
        let x := selected v.p (notes) z θ
        Located (ι := fun b => n b × n b) E V H k z.1 x ∧
        Nonempty (ShiftedBandVisits (letters z) wet θ (labels x (v.p.bin z).r).toEquiv W
          (inBand (band (fun b => n b × n b) v.p z) x) D₁ (err * η) L) ∧
        Nonempty (ArchSlice.Traversal W (notes) ρ η L D₁ err z (v.r z) wet θ)) ∧
      ∀ᶠ b in I.season.L, Nonempty (SeedEstimates.Disk v.ℓ (RingHom.id ℂ) cal.gates
        v.prep v.q J v.t I y reg.L reg.C ε b) := by
  apply moving_on_line v I W (v.pairedNotes g) arg reg ready he hJ power exponent inner span
    rate small price grades _ _ pair E V large grid issued holes letters first walk y angles spec
  · intro θ b K q
    exact (g b K q).regular (fits b K q) θ
  · intro b
    rw [Fintype.card_prod]
    exact card b

end SectionConjecture.LogBound.SeedEstimates.M5
