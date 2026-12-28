import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.SeedEstimates.PathPrograms
import SectionConjecture.LogBound.SeedEstimates.CalibrateShift
import SectionConjecture.LogBound.SeedEstimates.AllGrades
import SectionConjecture.LogBound.SeedEstimates.SampledFlags
import SectionConjecture.LogBound.SeedEstimates.CommonField

/-!
# The two scalar estimates of an issued reading

Trchoice 348–425 and trcal 114–189. Seat the scalar page once. At the
measured embedding, apply the tests of the reserved grid and the field
of the same scalar pool, with the two prescribed depths. The marked
tours and the lower comparison are geometric inputs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet

local instance instSeatedScalarSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instSeatedScalarArena : Arena.Facts := Arena.Facts.holds



namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)

open Grid DigitWindows BoundaryCosts.Physical


open GridEstimates

local notation "eps₀" => Book.accuracy
  (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)

variable (len : s.Z → ℕ) (depth : s.Z → ℝ) (M : s.Z → ℕ)
    (z : s.Z) [∀ j, DecidableEq (s.ι z j)] [∀ j, Fintype (s.ι z j)]
    {k η C β : ℝ} {a : ThermalData k} {N : ℕ} {r : ℝ}

/-- Use the very block and grade types of the issued program. The
page count is taken before selecting the pattern, its scalar marks and
the measured place. The new place changes neither the plan nor the mesh. -/
theorem seated_scalar (hk : 1 ≤ k)
    {K : (s.page z).J → Region} (lengths : ∀ i, ((K i).len : ℝ) ≤ L * Real.log k)
    {G : s.B z → ℕ → Type} (empty : ∀ x, Nonempty (G x 0))
    (blocks : ∀ i, SamplePages.Block (s.ι z) G ((s.page z).W i) (K i))
    (shift : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW a (s.temp z)) (grades : AllGrades (s.ι z) W N (p.bill z).η)
    (banked : ∀ plan : Plan G R.count, ∀ j,
      bank (band (s.ι z) plan j) W R.J ≤ (p.cost len depth M z).e / 5 * √(Real.log k))
    (hr : 0 ≤ r)
    (small : let H := wireBound (s.ι z) R.count R.J
      (s.temp z).width * (2 * H + (s.temp z).width) * (2 * √H * r) ≤
        ((p.cost len depth M z).e / 2) ^ 2)
    {δ₀ : ℝ} (paid : (p.cost len depth M z).Paid a.c.fuel η δ₀)
    {ε₀ : ℝ} (room : √(Nat.card (s.page z).J : ℝ) * ε₀ ≤ eps₀ / 16 * √(Real.log k)) :
    ∃ plan : Plan G R.count,
      ∀ {Y : Type} [AddCommGroup Y] [PeriodBounds.Alphabet Y]
        (pattern : Pattern (∀ i, panel ((s.page z).W i) (K i)) Y) (q : Probe Y) (t : ℝ)
        {E : Type} [Field E] [NumberField E] (φ : E →+* qbar) (σ σ' : qbar →+* ℂ)
        (P : Pool) (o : Extras) (d₀ : ℕ) (br : BranchData P o φ)
        (paths : ∀ j, CuspPath.Family P o d₀ (band (s.ι z) plan j))
        (marks : Marks (s.ι z) G),
        let S := pitch k C β
        let m := SamplePages.sample blocks pattern
        let u := Program.ofPaths k η plan m q t (s.temp z) _
          (p.bill z) (br.branch S) φ σ P o d₀ (fun j => CuspPath.paths (paths j))
        let v : Program k η R.J eps₀ := { u with σ := σ' }
        (∀ θ b K q, (marks θ b K q).Regular ∧ (marks θ b K q).B.L ≤ N) →
        P.TestedData o d₀ k η σ' φ (br.branch S) (M z) →
        (∀ j, MarkedPath.Converges (CuspPath.paths (paths j)) σ' S) →
        (∀ j θ, Nonempty (Rendered (p := plan) W marks r η (len z) (depth z) δ₀ j
          (CuspPath.signal (paths j) σ' S) θ)) →
        ∀ (route : s.B z × Fin R.count → CuspRoute Unit)
          (ρ : ∀ j l i, (route j).M.G →* Equiv.Perm ((band (s.ι z) plan j).area l i))
          (g : ∀ j l i, Fin ((route j).r.n + 1) → Equiv.Perm ((band (s.ι z) plan j).area l i)),
          (∀ j l i, (paths j l i).toCuspRoute = (route j).labels (ρ j l i) (g j l i)) →
          (∀ j, Adapter.volume (band (s.ι z) plan j) R.J (s.temp z).width k ≠ 0 →
            let w := band (s.ι z) plan j
            let f := route j
            CuspRoute.firstJets ≤ f.C ∧ ∃ d : ℕ,
              Nonempty (f.Rim P S σ' (ρ j) (g j) d) ∧
              SeedEstimates.allowance w.rank (Transit.glass w d) (6 * (100 * f.C)) v.A
                (R.J + (s.temp z).width) ((f.S.C.holes.card + 1 : ℝ) * (2 * C)) k η (C * k) ≤
                2 * (4 * (v.A + 1) * (p.cost len depth M z).e)) →
          v.mesh = tateMesh paths ∧
          √(Nat.card v.m.src.J : ℝ) * ε₀ ≤ eps₀ / 16 * √(Real.log k) ∧
          0 ≤ v.ℓ.S true ∧
          (∀ θ, (HodgeState.states (ι := s.ι z) (R := G) W (marks θ)).Still v.temp.width (v.budget.η * Real.log k)) ∧
          Nonempty (v.Calibration a shift (fun θ => HodgeState.states (ι := s.ι z) (R := G) W (marks θ))) := by
  obtain ⟨plan, all⟩ := p.seats z k hk lengths empty blocks
  refine ⟨plan, ?_⟩
  intro Y _ _ pattern q t E _ _ φ σ σ' P o d₀ br paths marks S m u v
    reg test wet walk route ρ g labels rim
  refine ⟨rfl, room, Real.rpow_nonneg (zero_le_one.trans hk) β, grades marks reg, ⟨?_⟩⟩
  letI : ∀ b, Fintype (v.ι b) := inferInstanceAs (∀ j, Fintype (s.ι z j))
  letI : ∀ b, DecidableEq (v.ι b) := inferInstanceAs (∀ j, DecidableEq (s.ι z j))
  exact v.calibrated_shifts (L := len z) (M := M z) (D := depth z) (δ := δ₀)
    le_rfl R.nonneg (all pattern).1 paid test paths rfl wet W marks
    (banked plan) hr small walk route ρ g labels (C := C) le_rfl rim

end TourFormats.ScalarBills
end
end SectionConjecture.LogBound.SeedEstimates
