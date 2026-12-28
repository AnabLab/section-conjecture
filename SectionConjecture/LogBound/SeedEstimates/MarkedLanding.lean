import SectionConjecture.LogBound.SeedEstimates.WindowSource
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTests
import SectionConjecture.LogBound.JointPlan.Centres.LongBlocks

/-!
# Original moving blocks at a nominated landing

A landing is tested at the given mark before the raw list is restricted.
For `LivePlan` use `D = s.table π onto` and `p = ρ i`, including the Betti mark.
The two actual display matrices need not be in the original block order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open SectionConjecture.LogBound.JointPlan.Centres
open SectionConjecture.LogBound.JointPlan.ProbeProducts
open Restriction MeasuredFlags WireSide
open scoped Alphabet

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    (win : D.Window d) {I X O : FI} {h t r : ℕ} {p : P}

local notation "Z₀" => systems D.root.n h t r I X O
local notation "Table" => WireSide.Matrices D.root.n I X O h t r

/-- Only the full moving flags are tested. No constraint on the scalar bases,
markers, allowances or the eventual ordering of the two full bases. -/
structure Lands (p : P) (A G : Tape ℂ D.root.n) : Prop where
  inside : p ∈ win.W
  active : A = push (win.b.val * (D.root.shot p).P.val) (D.atZero p)
  dormant : G = push win.b.val (quiescent (D.root.shot p).H)

/-- Permit independent changes in the two full bases. The witness Q below
can differ from any intermediate bases that were used in the physical selector. -/
theorem source_of_tapes {M N : Table} (s : win.Source p M)
    (left : N.first.tape = M.first.tape) (right : N.second.tape = M.second.tape) :
    win.Source p N := by
  obtain ⟨hp, Q, g, pr, hd, ha, hg, hv⟩ := s
  obtain ⟨a, b⟩ := (FlagMatrix.tape_eq_iff N.first Q.first).mp
    (left.trans ((FlagMatrix.tape_eq_iff M.first Q.first).mpr ⟨pr.activeTo, pr.activeFrom⟩))
  obtain ⟨c, e⟩ := (FlagMatrix.tape_eq_iff N.second Q.second).mp
    (right.trans ((FlagMatrix.tape_eq_iff M.second Q.second).mpr ⟨pr.dormantTo, pr.dormantFrom⟩))
  exact ⟨hp, Q, g, ⟨a, b, c, e⟩, hd, ha, hg, hv⟩

/-- Direct route when Q comes from win.makeSource. No specialization
comparison is needed to pass the source through physical selection. -/
theorem source_of_presents {Q : BlockBases Z₀} {M : Table}
    {μ : D.root.n.α → ℝ} {δ : ℝ} (s : win.Source p (Q.matrices μ δ))
    (pr : Q.Presents M) : win.Source p M :=
  win.source_of_tapes s
    ((FlagMatrix.tape_eq_iff M.first Q.first).mpr ⟨pr.activeTo, pr.activeFrom⟩)
    ((FlagMatrix.tape_eq_iff M.second Q.second).mpr ⟨pr.dormantTo, pr.dormantFrom⟩)

theorem source_of_changes {Q : BlockBases Z₀} (T : Q.Changes)
    (μ : D.root.n.α → ℝ) (δ : ℝ) (s : win.Source p (Q.matrices μ δ)) :
    win.Source p (T.matrices μ δ) :=
  win.source_of_presents s (T.presents μ δ)

omit [Tangent.Current] in
private theorem uncut_injective (Z : Systems) : Function.Injective (WireSide.uncut Z) := by
  intro F G e
  funext j
  apply Submodule.ext
  intro v
  have h : v ∘ listOrder Z ∈ WireSide.uncut Z F j ↔ v ∘ listOrder Z ∈ WireSide.uncut Z G j := by
    rw [e]
  change (v ∘ listOrder Z) ∘ (listOrder Z).symm ∈ F j ↔
    (v ∘ listOrder Z) ∘ (listOrder Z).symm ∈ G j at h
  simpa [Function.comp_def] using h

omit [Tangent.Current] in
/-- The independent scalar tape always has a basis, even when only
the already adapted full matrix and its raw splitting were saved. -/
private theorem scalar_frame (Z : Systems) (U : FlagMatrix Z.shape)
    {A : Tape ℂ Z.moving.α} {S : Tape ℂ (LongScalar Z)}
    (e : WireSide.uncut Z U.tape = ModuleFlag.plus A S) :
    ∃ F : BlockFrame (LongScalar Z), F.tape = S := by
  obtain ⟨N, hN⟩ := inScale_some U.degree
  have re : ReindexesFlags (listOrder Z) (ModuleFlag.plus A S) U.tape := by
    intro t x
    rw [← e]
    rfl
  exact BlockFrame.exists_of_finite (LongBlocks.fits_blocks re ((U.fits_iff N).mpr hN)).2.finite

/-- Both prescribed scalar bases can be fixed before choosing the two moving ones.
Use this witness as the Q or Q' field when assembling BlockInput. -/
theorem choose_landing (hs : win.Specializes) (hp : p ∈ win.W)
    (A G : BlockFrame (LongScalar Z₀)) :
    ∃ Q : BlockBases Z₀, Q.scalar = A ∧ Q.dormantScalar = G ∧
      win.Lands p Q.moving.tape Q.dormantMoving.tape := by
  obtain ⟨Q, qa, qg, src⟩ := win.makeSource (I := I) (X := X) (O := O)
    (h := h) (t := t) (r := r) p hp A G 0 0
  obtain ⟨_, _, ha, hd, _⟩ := win.ordinary hs src (Q.raw_matrices 0 0)
  exact ⟨Q, qa, qg, hp, ha, hd⟩

/-- Exact criterion on an already selected display. The reverse implication
constructs the special bases first, then proves equality of the two full flags. -/
theorem source_iff_lands (hs : win.Specializes) {M : Table} (raw : RawBlocks M) :
    win.Source p M ↔ win.Lands p raw.activeMoving raw.dormantMoving := by
  constructor
  · intro src
    obtain ⟨hp, _, ha, hd, _⟩ := win.ordinary hs src raw
    exact ⟨hp, ha, hd⟩
  · intro hL
    obtain ⟨A, hA⟩ := scalar_frame Z₀ M.first raw.active
    obtain ⟨G, hG⟩ := scalar_frame Z₀ M.second raw.dormant
    obtain ⟨Q, qa, qg, src⟩ := win.makeSource (I := I) (X := X) (O := O)
      (h := h) (t := t) (r := r) p hL.inside A G M.moving M.allowance
    obtain ⟨_, _, ha, hd, _⟩ := win.ordinary hs src (Q.raw_matrices M.moving M.allowance)
    have ea : raw.activeMoving = Q.moving.tape := hL.active.trans ha.symm
    have ed : raw.dormantMoving = Q.dormantMoving.tape := hL.dormant.trans hd.symm
    apply win.source_of_tapes src
    · apply uncut_injective Z₀
      change WireSide.uncut Z₀ M.first.tape =
        WireSide.uncut Z₀ (blockMatrix Z₀ Q.moving Q.scalar).tape
      rw [raw.active, blockMatrix_uncut, ea, qa, hA]
    · apply uncut_injective Z₀
      change WireSide.uncut Z₀ M.second.tape =
        WireSide.uncut Z₀ (blockMatrix Z₀ Q.dormantMoving Q.dormantScalar).tape
      rw [raw.dormant, blockMatrix_uncut, ed, qg, hG]

/-- This is the exact retained-source premise of LivePlan.IssuedOn.
No assumption is made on the marks or tapes outside the retained set. -/
theorem source_on_retained (hs : win.Specializes) (ρ : ℕ → P) (retained : Set ℕ)
    {M : ℕ → Table} (raw : ∀ i, RawBlocks (M i))
    (landing : ∀ i ∈ retained, win.Lands (ρ i) (raw i).activeMoving (raw i).dormantMoving) :
    ∀ i ∈ retained, win.Source (ρ i) (M i) :=
  fun i hi => (win.source_iff_lands hs (raw i)).mpr (landing i hi)

section Physical

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {b : CentralBand} {c a : WireSide D.root.n h t r b}
    {B : Scales.Band} {energy : ℝ} {v : ℕ → K →+* ℂ}
    {w u : ℕ → ℕ} {σ : ℕ → ℝ} {C : ℝ} {n : ℕ} {H : Ranks.Hodge h t r} {i : ℕ}
    {wb wa : D.Window d} {pb pa : P}
    {s : LiftPairing.BlockInput c a B energy v w u σ C n H I X O i}
    {z : LiftMatrices D.root.n I X O h t r} {q : z.Nomination c a B energy (w i) (u i)}

/-- A witness for `PhysicalLayer.centres_of_cuts` with `pb` and `pa`
the prescribed full Betti marks at the original lift. -/
structure AtBoth (wb wa : D.Window d) (pb pa : P)
    (s : LiftPairing.BlockInput c a B energy v w u σ C n H I X O i) : Prop where
  common : wb.Lands pb s.Q.moving.tape s.Q.dormantMoving.tape
  arc : wa.Lands pa s.Q'.moving.tape s.Q'.dormantMoving.tape

/-- The same p and the same raw witnesses are retained by physical selection.
This result is independent of any later shifts, distances or probes. -/
theorem AtBoth.sources (landing : AtBoth wb wa pb pa s)
    (hb : wb.Specializes) (ha : wa.Specializes) (m : s.Matches z q) :
    wb.Source pb z.common ∧ wa.Source pa z.arc := by
  constructor
  · apply (wb.source_iff_lands hb q.common).mpr
    rw [m.common]
    exact landing.common
  · apply (wa.source_iff_lands ha q.arc).mpr
    rw [m.other]
    exact landing.arc

/-- Alternative when both bases were chosen literally by makeSource.
The two presentations in Matches then suffice on their own. -/
theorem literal_sources
    (left : wb.Source pb (s.Q.matrices s.μ s.D))
    (right : wa.Source pa (s.Q'.matrices s.ν s.D')) (m : s.Matches z q) :
    wb.Source pb z.common ∧ wa.Source pa z.arc :=
  ⟨wb.source_of_presents left m.first, wa.source_of_presents right m.second⟩

end Physical

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
