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

/-- Choose the functions before choosing a point of the torsor.
The two pushes already agree on the base, so module generators suffice. -/
private theorem finite_push_test {R G : Type} [CommRing R] [Group G] (T : Torsor R G) :
    ∃ S : Finset T, ∀ (y : T →+* ℂ) (g h : G),
      (∀ f ∈ S, T.push g y f = T.push h y f) ↔ g = h := by
  obtain ⟨S, span⟩ := Module.Finite.fg_top (R := R) (M := T.A)
  refine ⟨S, fun y g h => ⟨fun agree => push_injective T y ?_, ?_⟩⟩
  · refine RingHom.ext fun f => ?_
    have hf : f ∈ Submodule.span R (S : Set T.A) := span ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem a ha => exact agree a ha
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ ha =>
      have base : T.push g y (algebraMap R T.A c) = T.push h y (algebraMap R T.A c) := by
        rw [Torsor.push_apply, Torsor.push_apply, AlgEquiv.commutes, AlgEquiv.commutes]
      rw [Algebra.smul_def, map_mul, map_mul, base, ha]
  · rintro rfl f _
    rfl

/-- Test two points of the upper torsor on the lower generators, after
one more push on the first point. The order is the order of composition. -/
private theorem projected_push_test {R G H : Type} [CommRing R] [Group G] [Group H]
    {ρ : G →* H} {T : Torsor R G} {U : Torsor R H} (π : TorsorMap ρ T U) :
    ∃ S : Finset U, ∀ (z x y : T →+* ℂ) (u g h : G) (v : H),
      x = T.push g z → y = T.push h z → ρ u = v →
      ((∀ f ∈ S, x (T.act u⁻¹ (π.ψ f)) = y (π.ψ f)) ↔ v * ρ g = ρ h) := by
  obtain ⟨S, test⟩ := finite_push_test U
  refine ⟨S, ?_⟩
  intro z x y u g h v hx hy hv
  subst x y v
  change (∀ f ∈ S, ((T.push u (T.push g z)).comp π.ψ) f =
    ((T.push h z).comp π.ψ) f) ↔ _
  rw [← T.push_mul u g z, π.push_comp (u * g) z, π.push_comp h z, test, map_mul]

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

set_option maxHeartbeats 400000 in
/-- Transport the two pushes through the table before evaluating a ticket. -/
private theorem table_push_test :
    ∃ S : Finset (T₀), ∀ (g h : w.M.G) (u₀ : GL I ℤ_[2]) (z : w.M.F.A →+* ℂ),
      let π := a.visibleLevel (F := F)
      let u := ArithmeticSystem.toDigitRing a.n u₀
      (∀ f ∈ S, w.M.F.push g z (a.table.read.symm ((T₁).act u⁻¹ (π.ψ f))) =
        w.M.F.push h z (a.table.read.symm (π.ψ f))) ↔
        reduceP K u₀ * a.rows.down g = a.rows.down h := by
  obtain ⟨S, test⟩ := projected_push_test (a.visibleLevel (F := F))
  refine ⟨S, ?_⟩
  intro g h u₀ z π u
  have low : LevelTorsors.reduce a.size u = reduceP K u₀ :=
    ArithmeticSystem.toSpool_low a.size u₀
  exact test (z.comp a.table.read.symm.toRingHom)
    ((w.M.F.push g z).comp a.table.read.symm.toRingHom)
    ((w.M.F.push h z).comp a.table.read.symm.toRingHom)
    u (a.table.deck.symm g) (a.table.deck.symm h) (reduceP K u₀)
    (read_push (F := F) a g z) (read_push (F := F) a h z) low

set_option maxHeartbeats 400000 in
/-- A finite set of functions of the visible level works for every ticket,
prescribed home, shift, and pair of angles. Test on one complex fibre. -/
theorem TablePoint.finite_home_test :
    ∃ S : Finset (T₀), ∀ (j : Wire.Ticket (wire₀)) (u₀ : GL I ℤ_[2])
      (_wet : w.Wet) (shift : w.M.G) (x θ : Circle),
      let π := a.visibleLevel (F := F)
      let u := ArithmeticSystem.toDigitRing a.n u₀
      (∀ f ∈ S,
        eval σ (w.palette (DiagramBounds.pair x θ))
          (w.s.run (j.central.1 (a.table.read.symm ((T₁).act u⁻¹ (π.ψ f))))) =
        eval σ (w.palette (DiagramBounds.pair x θ))
          (w.s.run ((w.M.F.push shift (w.γ 0).1) (a.table.read.symm (π.ψ f))))) ↔
        reduceP K u₀ * j.matrix (prog₀) = a.rows.down shift := by
  obtain ⟨S, test⟩ := table_push_test (F := F) a
  refine ⟨S, ?_⟩
  intro j u₀ wet shift x θ π u
  rw [← j.carries]
  exact test j.step shift u₀ (Wire.lift wet x θ 0)

/-- Evaluate both formal sections on the same restricted functions.
The prescribed home is expressed in the full frame of the ledger. -/
def TablePoint.HomeOnLevel (i : Wire.Ticket (wire₀)) (fixed : GL I ℤ_[2])
    (χ : w.M.F.A →+* Puiseux w.U.Var qbar) : Prop :=
  let π := a.visibleLevel (F := F)
  let u := ArithmeticSystem.toDigitRing a.n fixed
  ∀ f : (T₀), i.central.1 (a.table.read.symm ((T₁).act u⁻¹ (π.ψ f))) =
    χ (a.table.read.symm (π.ψ f))

set_option maxHeartbeats 400000 in
/-- Evaluate at one pair of angles. The readout is equivariant over
the complex numbers, so no equivariance on Puiseux points is required. -/
theorem TablePoint.home_product (i : Wire.Ticket (wire₀)) (fixed : GL I ℤ_[2])
    (wet : w.Wet) (shift : w.M.G)
    {χ : w.M.F.A →+* Puiseux w.U.Var qbar} (src : w.M.F.push shift (w.γ 0).1 = χ)
    (home : a.HomeOnLevel (F := F) i fixed χ) :
    reduceP K fixed * i.matrix (prog₀) = a.rows.down shift := by
  obtain ⟨S, test⟩ := a.finite_home_test (F := F)
  apply (test i fixed wet shift 1 1).mp
  intro f _
  have hf := home f
  rw [← src] at hf
  exact congrArg (fun q => eval σ (w.palette (DiagramBounds.pair 1 1)) (w.s.run q)) hf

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
