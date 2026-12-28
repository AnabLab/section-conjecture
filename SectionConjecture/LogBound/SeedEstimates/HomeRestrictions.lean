import SectionConjecture.LogBound.SeedEstimates.HomeFeeds
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets

/-!
# Reading a prescribed home on the visible seed torsor

Trmark 189–220 and trwindow 92–116. Compare formal sections only on
the subalgebra coming from the visible level of the issued tower. One
complex fibre detects the action on that level. No choice of a lift of
the measured change occurs in the comparison of sections.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames GeneratingLine
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Wire Wire.ReferenceFeet Wire.Letters HodgeState

local instance homeDigit : Digit := ⟨2, Nat.prime_two⟩

private theorem push_injective {R G : Type} [CommRing R] [Group G]
    (T : Torsor R G) (y : T →+* ℂ) : Function.Injective (fun g => T.push g y) := by
  let s : Sol (y.comp (algebraMap R T.A)) T := ⟨y, fun _ => rfl⟩
  intro g h eq
  apply (T.bijective_pushSol s).injective
  exact Sol.ext fun a => RingHom.congr_fun eq a

variable {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ} {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)

local notation "T₁" => F.G.levels a.n
local notation "T₀" => F.G.levels K.len
local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- The actual tag-preserving projection of this ledger tower, also
at visible length zero. -/
abbrev TablePoint.visibleLevel :
    TorsorMap (LevelTorsors.reduce a.size) (T₁) (T₀) :=
  F.toSeedFrames.tower.lower a.size

private theorem read_push (g : w.M.G) (z : w.M.F.A →+* ℂ) :
    (w.M.F.push g z).comp a.table.read.symm.toRingHom =
      (T₁).push (a.table.deck.symm g) (z.comp a.table.read.symm.toRingHom) := by
  have inv : (z.comp a.table.read.symm.toRingHom).comp a.table.read.toRingHom = z :=
    RingHom.ext fun u => congrArg z (a.table.read.symm_apply_apply u)
  have eq := a.table.push (a.table.deck.symm g) (z.comp a.table.read.symm.toRingHom)
  rw [a.table.deck.apply_symm_apply, inv] at eq
  refine RingHom.ext fun u => (RingHom.congr_fun eq (a.table.read.symm u)).trans ?_
  exact congrArg ((T₁).push (a.table.deck.symm g) (z.comp a.table.read.symm.toRingHom))
    (a.table.read.apply_symm_apply u)

variable (i : Wire.Ticket (wire₀)) (fixed : GL I ℤ_[2])

/-- Evaluate both formal sections on the same restricted functions.
The prescribed home is expressed in the full frame of the ledger. -/
def TablePoint.HomeOnLevel (χ : w.M.F.A →+* Puiseux w.U.Var qbar) : Prop :=
  let π := a.visibleLevel (F := F)
  let u := ArithmeticSystem.toDigitRing a.n fixed
  ∀ f : (T₀), i.central.1 (a.table.read.symm ((T₁).act u⁻¹ (π.ψ f))) =
    χ (a.table.read.symm (π.ψ f))

set_option maxHeartbeats 400000 in
/-- Evaluate at one pair of angles. The readout is equivariant over
the complex numbers, so no equivariance on Puiseux points is required. -/
theorem TablePoint.home_product (wet : w.Wet) (shift : w.M.G)
    {χ : w.M.F.A →+* Puiseux w.U.Var qbar} (src : w.M.F.push shift (w.γ 0).1 = χ)
    (home : a.HomeOnLevel (F := F) i fixed χ) :
    reduceP K fixed * i.matrix (prog₀) = a.rows.down shift := by
  let π := a.visibleLevel (F := F)
  let u := ArithmeticSystem.toDigitRing a.n fixed
  let z := Wire.lift wet 1 1 0
  have eq :
      ((T₁).push u ((w.M.F.push i.step z).comp a.table.read.symm.toRingHom)).comp π.ψ =
        ((w.M.F.push shift z).comp a.table.read.symm.toRingHom).comp π.ψ := by
    refine RingHom.ext fun f => ?_
    have hf := home f
    rw [← i.carries, ← src] at hf
    exact congrArg (fun q => eval σ (w.palette (DiagramBounds.pair 1 1)) (w.s.run q)) hf
  rw [read_push (F := F) a, read_push (F := F) a, ← Torsor.push_mul,
    π.push_comp, π.push_comp] at eq
  have low : LevelTorsors.reduce a.size u = reduceP K fixed :=
    ArithmeticSystem.toSpool_low a.size fixed
  have same := push_injective (T₀) ((z.comp a.table.read.symm.toRingHom).comp π.ψ) eq
  rw [map_mul, low] at same
  exact same

variable [Tangent.Current] {a} {wet : w.Wet} {k : ℝ} {fuel : ThermalData k}
    {temp : Therm} {W : GridW fuel temp} {D : ℝ} {diag : Spin → Smooth I}

open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric
open SectionConjecture.LogBound.LegendreBlock

/-- Retain the nomination that supplied this very product. -/
def FrameCover.Crossing.ProjectsProduct (x : FrameCover.Crossing a wet W D diag)
    (shift : w.M.G) (total : GL I ℤ_[2]) : Prop :=
  Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
    (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
    a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ)
    (x.atEnd.χ.comp x.atEnd.ev) shift ∧ reduceP K total = a.rows.down shift

end SectionConjecture.LogBound.SeedEstimates.RootedSweep

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters RootedSweep
open MarkedCharts Puiseux MovingGates
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    (home : SampleProduct ι v.R v.Y)
    (fixed d₀ : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    [Tangent.Current] {N det L : ℕ} {D : ℝ}
    {F : ∀ b, FrameCover (ι b) N det} (t : TicketTable F v.p v.ℓ v.σ)
    {a : ThermalData k} (W : GridW a v.temp)
    (diag : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    {d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2]}
    {y : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b)}

set_option maxHeartbeats 400000 in
/-- First retain a nomination from each measured row. Only the
restrictions of these sections on occupied home feeds have to agree
with the proposed home. -/
theorem registered_home_of_restrictions
    (issued : v.m = M5.FrameReset.sample (v.binShift fixed) home)
    (rows : ∀ b g h, RegisteredRow v.p F t.wire t.point t.ticket W D L
      (v.marks diag arg) b g h (d₀ b g h) (d b g h) (y b g h)) :
    ∃ shift : ∀ b g h, (t.wire b g h).M.G,
      (∀ b g h, ∃ (wet : (t.wire b g h).Wet)
        (x : FrameCover.Crossing (t.point b g h) wet W D (fun θ => v.marks diag arg θ b g.r g.g)),
        x.ProjectsProduct (shift b g h) (d₀ b g h * d b g h)) ∧
      ((∀ b (g : Bin v.R b) (h : Occupied v.p b g), v.ReadsBin home b g →
        let w := t.wire b g h
        (t.point b g h).HomeOnLevel (F := F b) (t.ticket b g h) (fixed b g h)
          (w.M.F.push (shift b g h) (w.γ 0).1)) →
        v.m = M5.FrameReset.sample (v.binShift d₀) home ∧
        ∀ s α, v.m.sample v.temp.width (v.reads W (v.central diag d₀) s α) =
          home.sample v.temp.width (v.reads W diag s α)) := by
  have one (b) (g : Bin v.R b) (h : Occupied v.p b g) :
      ∃ (u : (t.wire b g h).M.G) (wet : (t.wire b g h).Wet)
        (x : FrameCover.Crossing (t.point b g h) wet W D (fun θ => v.marks diag arg θ b g.r g.g)),
        x.ProjectsProduct u (d₀ b g h * d b g h) := by
    obtain ⟨wet, x, u, nom, _, product, _⟩ := (rows b g h).1
    exact ⟨u, wet, x, nom, product⟩
  choose shift wet x src using one
  refine ⟨shift, fun b g h => ⟨wet b g h, x b g h, src b g h⟩, ?_⟩
  intro sections
  apply v.registered_home home fixed d₀ t W diag arg issued rows
  intro b g h used
  have eq := (t.point b g h).home_product (F := F b) (t.ticket b g h) (fixed b g h)
    (wet b g h) (shift b g h) rfl (sections b g h used)
  exact eq.trans (src b g h).2.symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
