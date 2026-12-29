import SectionConjecture.LogBound.TraceCharts.DisplayWord
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The displayed coordinates of an occupied H seat

The hot comparison uses the base of the very table that supplies the
letter columns. At a fixed level the map on the finite cover determines
the punctured line map, and restriction at the auxiliary point determines
the base. Thus the comparison holds for the existing table point.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.TraceCharts

section
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MarkedCharts HodgeBounds PuiseuxBounds
open Matrix

/-- A comparison of the full frame readings retains the coordinates of
the punctured line and its base. Both tables use the same named tower. -/
theorem DisplayLine.coordinates {J : Hall} {C : Cage J} {I : Type}
    [Fintype I] [DecidableEq I] (F : ∀ n : ℕ, Torsor C.B (GL I (ZMod (2 ^ n))))
    {S : Bottom} {M : MarkedChart S} {n n' : ℕ}
    (p : TableLevel M C (F n)) (q : TableLevel M C (F n'))
    (hn : n = n') (hp : ∀ r, HEq (p.read r) r) (hq : ∀ r, HEq (q.read r) r) :
    (∀ r, p.base r = q.base r) ∧ (∀ r, p.line r = q.line r) := by
  subst n'
  have : Nontrivial (F n).A :=
    ((F n).nonempty (J.a.toRingHom.comp C.retraction)).some.toRingHom.domain_nontrivial
  have line (r : S.C.B) : p.line r = q.line r := by
    apply FaithfulSMul.algebraMap_injective C.B (F n).A
    refine (RingHom.congr_fun p.on_line r).symm.trans (Eq.trans ?_ (RingHom.congr_fun q.on_line r))
    exact eq_of_heq ((hp (algebraMap S.C.B M.F.A r)).trans (hq _).symm)
  refine ⟨fun r => ?_, line⟩
  have h := line (algebraMap S.A S.C.B r)
  rw [p.line_base, q.line_base] at h
  exact (C.retraction_base _).symm.trans ((congrArg C.retraction h).trans (C.retraction_base _))

end

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

open SeedEstimates SeedEstimates.ArchSlice
open RootedSweep MarkedSystems HodgeState PeriodCalibration

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {K₀ : Region}
    (x : a.BeltSource F levels b₀ ⟨Groups.FI.of I₀, K₀⟩)
    (a₁ : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (δ : a.TicketShift F levels e₀ he₀)

local notation "wire₀" =>
  BeltSource.wire (BeltSource.translate x (δ.raw u)) a₁ σ₁ depth hs₁ hc₁ phase

variable {N₀ bound : ℕ} (Q : FrameCover I₀ N₀ bound)

local notation "seed₀" => SeedLines.line a x.i

open Wire Wire.ReferenceFeet

set_option maxHeartbeats 400000 in
/-- The original seat of `table_of_word` at its full ledger level, with
the base and punctured line required at the hot opening. In particular no
new seat is chosen to obtain the base equality. -/
theorem table_of_word_full {m : ℕ} (o : ExcursionOrder (fun _ : I₀ => m + 2) x.l)
    (pr : Vertex I₀ m → J x.i) (z₀ : Vertex I₀ m → Q.J.A)
    (same : (⟨(seed₀).hall, (seed₀).cage, F x.i, (seed₀).M.cusp, (seed₀).M.centre ∘ pr⟩ :
        DisplayLine (Vertex I₀ m)) = ⟨Q.J, Q.C, Q.toSeedFrames, 0, z₀⟩)
    (path : ∀ j, x.pr j = pr (word o j))
    (size : K₀.len ≤ levels x.i)
    (start : z₀ cusp = 0) (aux : z₀ tip = Q.C.aux)
    (clear : ∀ j, j ≠ 0 → j ≠ Fin.last x.l → z₀ (word o j) ∉ Q.C.holes) :
    ∃ d : TablePoint Q.G (wire₀), d.n = levels x.i ∧ d.pos = o.pos ∧
      (∀ r, HEq (d.table.base r) r) ∧ (∀ r, HEq (d.table.line r) r) ∧
      (∀ r, HEq (d.table.read r) r) ∧ (∀ g, HEq (d.table.deck.symm g) g) := by
  obtain ⟨d, hn, pos, read, deck⟩ :=
    x.table_of_word a₁ σ₁ depth hs₁ hc₁ phase δ Q o pr z₀ same path size start aux clear
  obtain ⟨t, _, _, _, base, line, idRead, _⟩ :=
    (seed₀).displayed_table (he₀ x.i) h₀ x.hi Q pr z₀ same
      ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase x.i))
  obtain ⟨hb, hl⟩ :=
    DisplayLine.coordinates (J := Q.J) (C := Q.C) Q.G.levels d.table t hn read idRead
  exact ⟨d, hn, pos, fun r => (heq_of_eq (hb r)).trans (base r),
    fun r => (heq_of_eq (hl r)).trans (line r), read, deck⟩

end BeltSource
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
