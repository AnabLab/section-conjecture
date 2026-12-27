import SectionConjecture.LogBound.GeneratingLine.DetectorColumns
import SectionConjecture.LogBound.SeedEstimates.LetterTable
import SectionConjecture.LogBound.MarkedCharts.TableLevel

/-!
# Write the issued auxiliary columns in the selected level

Trmark 155–220 and trcal 193–258. The original formal marking
determines each row at the finite level. Reduce after reading that
marking. The pairing has a single section name, so different orders
of the same visits cannot require different tables of names.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration RootedSweep MarkedCharts HallFrames
open SectionConjecture.LogBound.LegendreBlock

local instance tableColumnsDigit : Digit := ⟨2, Nat.prime_two⟩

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
local notation "M" => p.block (chosen tower) (B) cusp large

open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet

section Write

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    (w : Wire ⟨FI.of (I × I), K⟩ ℓ σ) {n : ℕ} {F : Torsor C.B (GL (I × I) (ZMod (2 ^ n)))}
    (a : TableLevel w.M C F) (size : K.len ≤ n)
    (pos : I × I ↪ Fin w.r.n) (zero : ∀ i, w.r.arc (pos i).succ = 0)
    (notes : (F.A →+* qbar) → Unit → I × I → DigitRing n)

/-- Read the full level first. Retain the columns in the original
order of the assigned positions. -/
def table : LetterTable ⟨FI.of (I × I), K⟩ w.M.G w.r.n where
  down := a.down size
  pos := pos
  col i j := ZMod.castHom (pow_dvd_pow 2 size) (Word K)
    (notes ((Wire.auxiliarySheet (zero i)).comp a.read.symm.toRingHom) () j)

end Write

open LetterTable

set_option maxHeartbeats 400000 in
/-- The notes are chosen once. For each position list the resulting
letters give the columns at every mark over the selected endpoint. -/
theorem table_columns (cov : IsCoveringMap π) (β : J.A →+* qbar) :
    ∃ v : (M).Notes, ∀ {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
      (w : Wire ⟨FI.of (I × I), K⟩ ℓ σ) {n : ℕ} (a : TableLevel w.M C (levels n))
      (size : K.len ≤ n) (pos : I × I ↪ Fin w.r.n) (zero : ∀ i, w.r.arc (pos i).succ = 0),
      β.comp a.base.toRingHom = w.M.q →
      (∀ i, a.base (w.r.centre (pos i).succ) = C.aux) →
      let r := table w a size pos zero (v n)
      ∀ (wet : w.Wet) (x : Circle) (t : T),
      (π t).toRingHom.comp a.base.toRingHom = Wire.foot wet x →
      ∃ F : (letters w r).Frames wet (program w r) x (B) t,
        F.fr = (fun y => ((chosen tower).frame n (p.mark y)).toRingHom.comp a.read.toRingHom) ∧
        ∀ (name : I × I → (B).gen.Name), (letters w r).Columns wet F name := by
  obtain ⟨v, assess⟩ := detector_columns d span good p tower cusp large cov β
  refine ⟨v, ?_⟩
  intro ℓ σ K w n a size pos zero origin aux r wet x t foot
  obtain ⟨F, hF, read⟩ := assess (program w r) a.read a.deck.toMonoidHom a.base
    origin a.origin a.axis a.push size (a.reduce size) zero aux (fun _ => ())
    (fun _ => rfl) wet x t foot
  refine ⟨F, hF, ?_⟩
  intro name
  have same : name = fun _ => () :=
    funext fun i => @Subsingleton.elim Unit _ (name i) ()
  rw [same]
  exact read

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
