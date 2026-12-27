import SectionConjecture.LogBound.SeedEstimates.MeasuredPage
import SectionConjecture.LogBound.BoundaryCosts.AllResets

/-!
# A common moving and scalar cast on the paid line

Fix the regime before choosing the page. The disk bought on this page
retains its centre, its phase table and the traversal on each issued
wire. Pair it with the private scalar data before taking any of the
markings that reindex the moving output.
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

local instance pairedLineInterpolationSystem : InterpolationSystem := recovery.sky
local instance pairedLineOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance pairedLineArenaFacts : Arena.Facts := Arena.Facts.holds

section
variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)]
    [∀ b, DecidableEq (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {A : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ A} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW (retained a) v.temp) (φ : ℂ → ℝ → HodgeState.Flags ι v.R)
    (arg : Spin → ℝ) (reg : Regime)

local notation "notes" => v.marks φ arg
local notation "bound" => wireBound ι v.N J

open Grid

set_option maxHeartbeats 400000 in
/-- Apply the paid moving comparison and keep the calibration that
witnesses the traversals. On one season event every reset uses this
calibration, the original scalar preparation and the same root bound. -/
theorem paired_on_line {e η G err ρ H D₁ : ℝ} {M rank N₀ h det L : ℕ}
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
    (y : ℂ → a.c.fuel.A v.Y)
    {c : ℕ} {C' κ ξ : ℝ} (lower : ((c + 3 : ℕ) : ℝ) ≤ C') (upper : C' ≤ reg.C)
    (paid : SpecAt v.temp.width k (v.ℓ.S true) C' (ε / 16)
      (fun s u => v.m.sample v.temp.width (v.reads W φ s u)) y (Set.range arg))
    (Pt : a.c.fuel.A v.Y) (root : dist (y 0) Pt ≤ κ * √(Real.log k))
    (cost : κ ≤ ξ / 512 * ScaleCap.width)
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
    ((c + 3 : ℕ) : ℝ) ≤ reg.C ∧
    ∃ geom : SpecAt v.temp.width k (v.ℓ.S true) reg.C (ε / 16)
      (fun s u => v.m.sample v.temp.width (v.reads W φ s u)) y (Set.range arg),
    ∃ defect : ∀ θ, (songs W (notes) θ).Still v.temp.width (v.budget.η * Real.log k),
    ∃ cal : v.Calibration (retained a) I (songs W (notes)) η G M,
      cal.L = L ∧ cal.D = D₁ ∧ cal.δ = err ∧
      (∀ z θ, let wet := (v.r z).wet_of_room (cal.price.room z)
        let x := selected v.p (notes) z θ
        Located (ι := ι) E V H k z.1 x ∧
        Nonempty (ShiftedBandVisits (letters z) wet θ (labels x (v.p.bin z).r).toEquiv W
          (inBand (band ι v.p z) x) D₁ (err * η) L) ∧
        Nonempty (ArchSlice.Traversal W (notes) ρ η L D₁ err z (v.r z) wet θ)) ∧
      let p := ArchSlice.Paired.assemble (a := a) (I := I) (w := reg)
        v η' scalar power exponent span (v.reads W φ) arg y geom defect cal
        paths cusp ω x f hd mark close room height still fixed
      (∀ᶠ b in I.season.L, p.AllResets he inner b) ∧
      ∀ r : AddAut v.Y,
        (p.post r).move.gates = cal.gates ∧
        (p.post r).scalar.prep = scalar.prep ∧
        dist ((p.post r).y 0) (run r.toEquiv Pt) ≤
          ξ / 512 * (ScaleCap.width * √(Real.log k)) := by
  have geom := paid.weaken (mul_le_mul_of_nonneg_right upper (zero_le_one.trans ready.one))
    le_rfl (Set.Subset.refl _)
  obtain ⟨defect, cal, hL, hD, herr, visits, _⟩ := moving_on_line v I W φ arg reg
    ready he hJ power exponent inner span rate small price grades fits card pair E V large
    grid issued holes letters first walk y (fun θ => Set.mem_range_self θ) geom
  refine ⟨lower.trans upper, geom, defect, cal, hL, hD, herr, visits, ?_⟩
  intro p
  refine ⟨p.all_resets he inner, fun r => ?_⟩
  exact ⟨p.post_gates r, (p.post_order r).2.1, p.centre_after Pt root cost r⟩

end
end SectionConjecture.LogBound.SeedEstimates.M5
