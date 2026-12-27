import SectionConjecture.LogBound.GeneratingLine.TableColumns
import SectionConjecture.LogBound.SeedEstimates.CompositeLine

/-!
# The same named columns on every marked lift

Trmark 155–220. The names now form an indexed family. Fix the
column name before reading a sheet. Different references can have
different paths to the landing but must use those same names.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration RootedSweep MarkedCharts HallFrames
open SectionConjecture.LogBound.LegendreBlock

local instance tupleColumnsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (p : Placement C P (fun t => (π t).toRingHom))
    {levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n)))}
    (tower : ∀ n, LevelTorsors.IsFrameTorsor (composite_integral A f).onAnchorZ n (levels n))
    (cusp : C.cusp) (large : C.large)
    (B : MarkedBlock P I) (name : I → B.gen.Name)

local notation "M" => p.block (chosen tower) B cusp large

open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet

section Write

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    (w : Wire ⟨FI.of I, K⟩ ℓ σ) {n : ℕ} {F : Torsor C.B (GL I (ZMod (2 ^ n)))}
    (a : TableLevel w.M C F) (size : K.len ≤ n)
    (pos : I ↪ Fin w.r.n) (zero : ∀ i, w.r.arc (pos i).succ = 0)
    (notes : (F.A →+* qbar) → B.gen.Name → I → DigitRing n)

/-- Read the full level first. Retain the columns in the original
order of the assigned positions. -/
def tupleTable : LetterTable ⟨FI.of I, K⟩ w.M.G w.r.n where
  down := a.down size
  pos := pos
  col i j := ZMod.castHom (pow_dvd_pow 2 size) (Word K)
    (notes ((Wire.auxiliarySheet (zero i)).comp a.read.symm.toRingHom) (name i) j)

end Write

open LetterTable

set_option maxHeartbeats 400000 in
/-- The notes are chosen once. For each position list the resulting
letters give the columns at every mark over the selected endpoint. -/
theorem tuple_columns (cov : IsCoveringMap π) (β : J.A →+* qbar)
    (change : ∀ x y h, B.change x y h = A.shift (compositeMark_same (placed p) f x y h))
    (v : (M).Notes) (sound : ∀ (σ : qbar →+* ℂ) (t : T), (π t).toRingHom = σ.comp β →
      (M).MatchesFrame v β σ t (p.frames (chosen tower) B cusp large)) :
    ∀ {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
      (w : Wire ⟨FI.of I, K⟩ ℓ σ) {n : ℕ} (a : TableLevel w.M C (levels n))
      (size : K.len ≤ n) (pos : I ↪ Fin w.r.n) (zero : ∀ i, w.r.arc (pos i).succ = 0),
      β.comp a.base.toRingHom = w.M.q →
      (∀ i, a.base (w.r.centre (pos i).succ) = C.aux) →
      let r := tupleTable B name w a size pos zero (v n)
      ∀ (wet : w.Wet) (x : Circle) (t : T),
      (π t).toRingHom.comp a.base.toRingHom = Wire.foot wet x →
      ∃ F : (letters w r).Frames wet (program w r) x B t,
        F.fr = (fun y => ((chosen tower).frame n (p.mark y)).toRingHom.comp a.read.toRingHom) ∧
        (letters w r).Columns wet F name := by
  have shown : (M).ShownOn Set.univ (fun t => (π t).toRingHom)
      (p.frames (chosen tower) B cusp large) := by
    apply p.shownOn
    intro x y h
    rw [change]
    rfl
  intro ℓ σ K w n a size pos zero origin aux r wet x t foot
  refine Wire.Letters.columns_at_foot (w := write w r) (u := letters w r) (level := n)
    (β := β) (v := v) p tower B cusp large wet (program w r) x name cov shown
    a.read.toRingHom a.deck.toMonoidHom a.base origin (sound σ) a.origin a.axis a.push size
    (a.reduce size) zero aux
    (fun i => Wire.levelSheet (M) a.read (zero i))
    (fun i => Wire.levelSheet_lies (M) a.base a.read (zero i) origin (aux i) a.origin a.axis)
    ?_ ?_ t foot
  · exact fun i => Wire.levelSheet_marked (M) a.read (zero i)
  · exact fun _ => rfl

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
