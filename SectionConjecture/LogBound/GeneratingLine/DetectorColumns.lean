import SectionConjecture.LogBound.GeneratingLine.DetectorChart
import SectionConjecture.LogBound.SeedEstimates.AuxiliarySheet

/-!
# Arithmetic columns on the projected marked line

Trmark 155–220 and trcal 193–258. The notes are chosen at the
algebraic point before the embeddings. The auxiliary sheet uses
the original formal marking at the assigned position. The same
columns work for each final point of a retained foot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration RootedSweep MarkedCharts HallFrames
open SectionConjecture.LogBound.LegendreBlock

local instance detectorColumnsDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {Y : Availability.HodgeEstimate I} {m : ℕ} {J : Hall}
    {L : IntermediateField ℚ ℂ} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {Q : Formula e v} {C : Cage J} {hF : L ≤ J.E}
    {b : Option Y.ι ⊕ Option Y.ι → J.A} (d : Projections Y.B C Q b hF)
    (span : d.Everywhere Y.V.toArithmeticSystem) (good : Y.Good m)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (p : Placement C P (fun t => (π t).toRingHom))
    {integral : (Diagonal.system Y.V d.left d.right).Integral}
    {levels : ∀ n : ℕ, Torsor C.W.A (GL (I × I) (ZMod (2 ^ n)))}
    (tower : ∀ n, LevelTorsors.IsFrameTorsor integral.onAnchorZ n (levels n))
    (cusp : C.cusp) (large : C.large)

local notation "A" => diagonal_of_section p good.periodVariation d.agree
local notation "B" => Diagonal.marked (A) (And.right (And.right (span p)))
local notation "G" => Diagonal.chart (A) (And.right (And.right (span p)))
local notation "M" => p.block (chosen tower) (B) cusp large
local notation "fr" => p.frames (chosen tower) (B) cusp large

open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet

local notation "L₀" => (fun K => TensorBand.mk (FI.of (I × I)) K)

set_option maxHeartbeats 400000 in
/-- For each embedding, use these notes on the original sheets. -/
theorem detector_columns (cov : IsCoveringMap π) (β : J.A →+* qbar) :
    ∃ v : (M).Notes, ∀ {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
      {w : Wire (L₀ K) ℓ σ} {u : w.Letters} (α : u.Program) {n : ℕ}
      (e : w.M.F.A ≃+* levels n) (deck : GL (I × I) (ZMod (2 ^ n)) →* w.M.G)
      (base : w.S.A ≃+* J.A),
      β.comp base.toRingHom = w.M.q →
      (∀ f, e (Jet.origin w.S.C w.M.F f) = (M).baseMap n (base f)) →
      e (Jet.coord w.S.C w.M.F) = (M).coord n →
      (∀ g (y : levels n →+* ℂ),
        w.M.F.push (deck g) (y.comp e.toRingHom) = ((levels n).push g y).comp e.toRingHom) →
      ∀ (size : K.len ≤ n), α.down.comp deck = LevelTorsors.reduce size →
      ∀ (zero : ∀ i, w.r.arc (α.pos i).succ = 0),
      (∀ i, base (w.r.centre (α.pos i).succ) = C.aux) →
      ∀ (name : I × I → (B).gen.Name),
      (∀ i, α.col i = fun j =>
        ZMod.castHom (pow_dvd_pow 2 size) (Word K)
          (v n (Wire.levelSheet (M) e (zero i)) (name i) j)) →
      ∀ (wet : w.Wet) (x : Circle) (t : T),
      (π t).toRingHom.comp base.toRingHom = Wire.foot wet x →
      ∃ F : u.Frames wet α x (B) t,
        F.fr = (fun y => ((chosen tower).frame n (p.mark y)).toRingHom.comp e.toRingHom) ∧
        u.Columns wet F name := by
  obtain ⟨shown, v, sound⟩ := detector_table d span good p tower cusp large β
  refine ⟨v, ?_⟩
  intro ℓ σ K w u α n e deck base origin hb hc push size down zero aux name col wet x t foot
  exact Wire.Letters.columns_at_foot p tower (B) cusp large wet α x name cov shown
    e.toRingHom deck base origin (sound σ) hb hc push size down zero aux
    (fun i => Wire.levelSheet (M) e (zero i))
    (fun i => Wire.levelSheet_lies (M) base e (zero i) origin (aux i) hb hc)
    (fun i => Wire.levelSheet_marked (M) e (zero i)) col t foot

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
