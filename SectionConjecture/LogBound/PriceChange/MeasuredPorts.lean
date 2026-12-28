import SectionConjecture.LogBound.PriceChange.RegisteredPorts
import SectionConjecture.LogBound.SeedEstimates.MeasuredPage
import SectionConjecture.LogBound.SeedEstimates.PaidNotes

/-!
# The measured page at the installed ports

Trcal 114–189 and trmark 164–220. Use the original preimage reading and the
paid notes at the same root. Change the frame once per grade, with one
calibration and one set of visits before the cast. At each late cast the
same disk works for both rotations and every occurrence of a wire.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

section
variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, DecidableEq (ι z)] [∀ z, Fintype (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

open LeafGates PriceChange LeafPlacement LeafTemplates PriceBounds BoundaryCosts.Physical
open FullRows ProductDisks
attribute [local instance] mask_full Sampling.full WindowErrors.Arch.nonzero

variable
    (moving : Moving ι k J ε) (η' : ℝ) (scalar : Program k η' J ε)
    (power : moving.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((moving.N : ℝ) * moving.N) moving.temp.width J (ε / 4) ≤ w.L)
    (W : GridW (retained a) moving.temp)
    (notes : ℂ → ℝ → ∀ b (K : Region), moving.R b K.len → Smooth (ι b))
    (arg : Spin → ℝ)
    (installed : ℂ → ℝ → a.c.fuel.A moving.Y)
    (samePage : ∀ z u, moving.m.sample moving.temp.width (moving.reads W notes z u) =
      installed z u)
    (y : ℂ → a.c.fuel.A moving.Y)
    {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    (spec : SpecAt moving.temp.width k (moving.ℓ.S true) w.C (ε / 16) installed y sector)
    (defect : ∀ θ, (songs W (moving.marks notes arg) θ).Still moving.temp.width
      (moving.budget.η * Real.log k))
    (cal : moving.Calibration (retained a) I (songs W (moving.marks notes arg)) η G M)
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ)))

local notation "v₀" => of_calibration moving η' scalar power exponent span W notes arg
  installed samePage y angles spec defect cal paths cusp ω x f hd mark close room height still fixed

variable (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (clock : WindowCalendar w k e) {r d₀ : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d₀) (z : UnitAddTorus (Fin d₀))
    {m m' : Menu} (hm : moving.prep.meal.menu = m) (hm' : scalar.prep.meal.menu = m')
    (D : Disk moving.ℓ (RingHom.id ℂ) cal.gates moving.prep moving.q J moving.t I y
      w.L w.C ε b)

local notation "info" => ArchSlice.Paired.sampling v₀ he inner
local notation "obj₀" => SamplingData.sample info clock r b hb φ
local notation "chart₀" => Seeds.Realized.chart (obj₀) D
local notation "θ₀" => (fun u => BoundaryCosts.angles φ.u φ.j (z, u))
local notation "θ₁" => BoundaryCosts.angles φ.u' φ.j' (z, φ.θ)
local notation "src₀" => seedSource (a := a) (s := ArchSlice.Paired.seed v₀ he inner)
  (b := b) hm (Paired.rates v₀ b.n) (Paired.gateModulus v₀)
local notation "slot₀" => atSlot moving.prep.meal (same moving.prep.meal hm)
local notation "slot₁" => atSlot scalar.prep.meal (same scalar.prep.meal hm')
local notation "actual₀" => (fun l i => collect (counter k (melodies k η) b.n) i
  (fun j => cal.gates b.n j i) ((slot₀) l))
local notation "g₁" => (fun l i => collect (counter k (melodies k η') b.n) i
  (fun j => scalar.gates b.n j i) ((slot₁) l))

set_option maxHeartbeats 400000 in
/-- The conclusion at the specified disk and phases in `calibrated_ports`. -/
def PortReadings : Prop :=
    (v₀).move.gates = cal.gates ∧ (v₀).moving.prep = moving.prep ∧
    (v₀).y = y ∧
    ∀ᶠ i in (chart₀).F.W.U,
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (g : ∀ j, (moving.r j).A ↪ V) (p : Port V qbar .arch) (js jc : V),
        p.σ = moving.σ →
        (∀ j, p.z ∘ g j = (moving.r j).palette (θ₀ ((chart₀).angles z i))) →
        (∀ j, g j ((moving.r j).axis true) = js) →
        ∀ l,
          let A : Air V qbar ((chart₀).X i) := (v₀).fullUnit g b.n i (slot₀ l)
          let B : Air Bool ℂ ((chart₀).X i) := actual₀ l i
          let q := moving.ℓ.port (RingHom.id ℂ) (θ₀ ((chart₀).angles z i))
          ReadsBelt chart₀ (src₀ l) θ₀ z i js jc p A ∧
            ∀ (N : ℕ) (u : Fin N), (LeafLinks.samplePort N js jc p u).evalM A.val =
              (LeafLinks.samplePort N true false q u).evalM B.val) ∧
      (∀ l, LeafGates.Reads (X := (chart₀).Y i)
        (scalar.ℓ.port scalar.place θ₁) (g₁ l i)
        ((scalarGate (scalar_rates scalar fixed b.n) θ₁ (slot₁ l)).mat i)
        ((scalarGate (scalar_rates scalar fixed b.n) θ₁ (slot₁ l)).back i))

end Paired
end

open MarkedCharts MovingGates MumfordTate.Spec Matrix
open LeafGates PriceChange LeafPlacement LeafTemplates PriceBounds BoundaryCosts.Physical
open ProductDisks
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)]
    [∀ b, DecidableEq (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {temps : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ temps} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW (retained a) v.temp)
    (shift : ∀ b (K : Region), v.R b K.len → GL (ι b) ℤ_[2])
    (direct : ℂ → ℝ → HodgeState.Flags ι v.R)
    (paid : Spin → HodgeState.Flags ι v.R)
    (arg : Spin → ℝ) (reg : Regime)

local notation "v₁" => v.reframe shift
local notation "placedFlags" =>
  (fun θ b K q => Wire.Letters.placed (shift b K q) (paid θ b K q))
local notation "bound" => wireBound ι v.N J

set_option maxHeartbeats 400000 in
/-- Use the original price and the two ε/32 comparisons on the same
centre. Every copy of a grade sees the same change of frame. The disk
uses the invoice for that frame, before selecting either phase. -/
theorem measured_ports {e η G err ρ H D₁ : ℝ} {M rank N₀ h det L : ℕ}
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
    (fits : ∀ θ b K q, let x := paid θ b K q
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
      let x := selected v.p placedFlags z
      (letters z).TourAt wet k v.temp.width D₁ L det N₀
        (fun θ => inBand (band ι v.p z) (x θ))
        (fun θ => (labels (x θ) (v.p.bin z).r).toEquiv)
        (fun θ => ChartStart (ι := ι) E V z.1 (x θ)))
    (angle : ∀ θ, arg θ = (v.ℓ.d : ℕ) * Complex.arg (θ false))
    (y : ℂ → a.c.fuel.A v.Y)
    (directSpec : SpecAt v.temp.width k (v.ℓ.S true) reg.C (ε / 32)
      (fun s u => v.m.sample v.temp.width (v.reads W direct s u)) y (Set.range arg))
    (budget : √(Nat.card v.m.src.J : ℝ) * (4 * Real.exp (-k/4)) ≤ ε/32 * √(Real.log k))
    (cost : ∀ θ b K q, dist (recenter (direct (swirl (v.ℓ.S true) θ) (arg θ) b K q) W K)
      (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4))
    (η' : ℝ) (scalar : Program k η' J ε)
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ))) :
    ∃ recipe : (v₁).prep.recipe = v.prep.recipe,
    ∃ φ : ℂ → ℝ → HodgeState.Flags ι v.R, (v₁).marks φ arg = placedFlags ∧
    ∃ spec : SpecAt v.temp.width k (v.ℓ.S true) reg.C (ε / 16)
      (fun s u => (v₁).m.sample v.temp.width ((v₁).reads W φ s u)) y (Set.range arg),
    ∃ defect : (∀ θ, (songs W ((v₁).marks φ arg) θ).Still v.temp.width (v.budget.η * Real.log k)),
    ∃ cal : (v₁).Calibration (retained a) I (songs W ((v₁).marks φ arg)) η G M,
      cal.L = L ∧ cal.D = D₁ ∧ cal.δ = err ∧
      (∀ z θ, let wet := (v.r z).wet_of_room (cal.price.room z)
        let x := selected v.p ((v₁).marks φ arg) z θ
        Located (ι := ι) E V H k z.1 x ∧
        Nonempty (ShiftedBandVisits (letters z) wet θ (labels x (v.p.bin z).r).toEquiv W
          (inBand (band ι v.p z) x) D₁ (err * η) L) ∧
        Nonempty (ArchSlice.Traversal W ((v₁).marks φ arg) ρ η L D₁ err z (v.r z) wet θ)) ∧
      ∀ᶠ c in I.season.L,
        ∃ disk : SeedEstimates.Disk v.ℓ (RingHom.id ℂ) cal.gates (v₁).prep v.q J v.t I y
          reg.L reg.C ε c,
        ∀ (clock : WindowCalendar reg k e) {depth d : ℕ} (hc : c.n = depth + 3)
          (ψ : Phases d) (z : UnitAddTorus (Fin d)) {menu menu' : Menu}
          (hm : v.prep.meal.menu = menu) (hm' : scalar.prep.meal.menu = menu'),
          (∀ x x', ψ.u.shift x ψ.j = ψ.u.shift x' ψ.j) →
          Paired.PortReadings (a := a) (I := I) (w := reg) (b := c)
            (sector := Set.range arg) v₁ η' scalar
            power exponent span W φ arg (fun s u => (v₁).m.sample v.temp.width ((v₁).reads W φ s u))
            (fun _ _ => rfl)
            y (fun θ => ⟨θ, rfl⟩) spec defect cal paths cusp ω x f hd mark close room
            height still fixed
            he inner clock hc ψ z ((congrArg Recipe.menu recipe).trans hm) hm' disk := by
  obtain ⟨ready₁, φ, flags, fits₁, spec⟩ := v.paid_notes W shift he ready direct paid arg
    angle y directSpec budget cost fits
  have recipe : (v₁).prep.recipe = v.prep.recipe :=
    (v.budget.issued.sign _ _ _ ready₁).1.trans (v.budget.issued.sign _ _ _ ready).1.symm
  refine ⟨recipe, φ, flags, spec, ?_⟩
  rw [← flags] at walk
  have angles : ∀ θ, arg θ ∈ Set.range arg := fun θ => ⟨θ, rfl⟩
  obtain ⟨defect, cal, hL, hD, herr, visits, disks⟩ :=
    M5.moving_on_line (a := retained a) v₁ I W φ arg reg ready₁ he hJ power exponent
      inner span rate small price grades fits₁ card pair E V large grid issued holes letters
      first walk y angles spec
  refine ⟨defect, cal, hL, hD, herr, visits, ?_⟩
  filter_upwards [disks] with c hDisk
  obtain ⟨disk⟩ := hDisk
  refine ⟨disk, ?_⟩
  intro clock depth d hc ψ z menu menu' hm hm' fixedAngle
  exact Paired.calibrated_ports (a := a) (I := I) (w := reg) (b := c) v₁ η' scalar
    power exponent span W φ arg (fun s u => (v₁).m.sample v.temp.width ((v₁).reads W φ s u))
    (fun _ _ => rfl)
    y angles spec defect cal paths cusp ω x f hd mark close room height still fixed
    he inner clock hc ψ z ((congrArg Recipe.menu recipe).trans hm) hm' disk fixedAngle

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
