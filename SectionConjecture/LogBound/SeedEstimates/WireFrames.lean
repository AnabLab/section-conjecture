import SectionConjecture.LogBound.SeedEstimates.MeasuredPage
import SectionConjecture.LogBound.SeedEstimates.BandTour
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTransfer

/-!
# A frame at the initial lift and arithmetic columns at the tips

Trmark 164–220, trcal 193–258. Compare the actual sheets and marked
Betti frames in the fibre of the wire. The reference mark is at
displacement one. The initial mark is at the moving coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : w.Letters) (wet : w.Wet)

/-- Fixed before both circle angles. The projection is allowed to
forget higher digits. Rows are written in the actual finite frames. -/
structure Program where
  down : w.M.G →* GL b.n (Word b.R)
  main (g) : u.main g = DigitWindows.ccontra _ (down g)
  pos : b.n ↪ Fin w.r.n
  col : b.n → b.n → Word b.R
  row (i) : u.row (pos i).succ = (b.rack.hit false () false i (col i))⁻¹
  skip (i) : i ∉ Set.range pos → u.row i.succ = 1

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P b.n} {Z : Type} {c : ShearRoutes B.gen Z}
    {Ddet : ℕ} {D₀ r : ℝ}

/-- The change and evaluation laws of ShownOn at the specified fibre.
The rows are the given vectors in the corresponding auxiliary sheets.
No action on a half-plane or horizontal path is supplied. -/
structure Frames (a : u.Program) (x : Circle) (B : MarkedBlock P b.n) (t : T) where
  fr : P.Y → w.M.F.A →+* ℂ
  turn : GL b.n ℤ →* w.M.G
  reduce (g) : a.down (turn g) = GeneralLinearGroup.map (Int.castRingHom _) g
  base (y) : P.base y = t → (fr y).comp (Jet.origin w.S.C w.M.F) = foot wet x
  coord (y) : P.base y = t → fr y (Jet.coord w.S.C w.M.F) = P.z y
  cont (p) : ContinuousOn (fun y => fr y p) (P.fiber t)
  change (y z : P.Y) (h : P.co y = P.co z) : P.base y = t →
    w.M.F.push (turn (B.change y z h)) (fr y) = fr z

/-- Auxiliary sections in the given arithmetic frames. The comparison
takes place after pushing the actual lift to a Betti sheet. -/
def Columns {a : u.Program} {x : Circle} {t : T} (F : u.Frames wet a x B t)
    (name : b.n → B.gen.Name) : Prop :=
  ∀ i y, P.base y = t → y ∈ P.landing → ∀ g,
    w.M.F.push g (lift wet x 1 (a.pos i).succ) = F.fr y →
    (a.down g).val *ᵥ a.col i = fun j => (B.gen.note (name i) y j : Word b.R)

/-- One marking of the paired period chart. The integral return is
given before restriction to the band or passing to characters. -/
def Return (shift : w.M.G) {a : u.Program} {x : Circle} {t : T} (F : u.Frames wet a x B t)
    (E : ArchChart B) (θ : Circle) (v : Smooth b.n) : Prop :=
  ∃ (p : P.Y) (g : w.M.G) (T₀ : GL b.n ℤ_[2]), P.base p = t ∧
    w.M.F.push g (w.M.F.push shift (lift wet x θ 0)) = F.fr p ∧
    GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) T₀ = v.m ∧
    a.down g = reduceP b.R T₀ ∧ E.B p = v.B ∧ E.F p = v.F

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) b.n}
    {Z : J → Type} {c : ∀ j, ShearRoutes (B j).gen (Z j)}
    (E : ∀ j, ArchChart (B j)) (v : Spin → Smooth b.n) (V : ∀ j, Set (T j))

/-- Use one arithmetic program even when the chart changes with angle.
The itinerary is the one on the issued letters. -/
def Actual (a : u.Program) (shift : w.M.G) (Ddet : ℕ) (D₀ r : ℝ) : Prop :=
  ∀ x θ : Circle,
    ∃ (j : J) (y : (P j).Y) (f : Z j → ℂ)
      (o : ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
      (F : u.Frames wet a x (B j) ((P j).base y)),
      o.pos = a.pos ∧ o.AtStops w.S (foot wet x) f y Ddet D₀ r ∧
      (∀ z : ℂ, z ∈ (P j).U ((P j).base y) ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last w.r.n →
        foot wet x (w.r.centre i) = o.coord ((P j).z y) ((P j).aux ((P j).base y)) f i) ∧
      (P j).base y ∈ V j ∧ u.Columns wet F (c j).name ∧ u.Return wet shift F (E j) θ (v (pair x θ))

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
