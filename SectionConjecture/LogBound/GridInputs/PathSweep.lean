import SectionConjecture.LogBound.GridInputs.SliceBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Conjugation

/-!
# Sweeping along sliced paths

[A, §G.6, lines 13041–13051], with Section G.2 (`sec:G2`, line 12266)
and (G3) (`eq:G3`, line 12758). Consecutive interior slices of kept
representatives meet the hypotheses of the sweep theorem, and
conjugate reversal keeps a pair sweepable. Along two paths whose
steps are sweepable, (G3) carries the shifted defect between the
nodes at one position to the next position.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags SweepEstimates

private local instance : Arena.Facts := Arena.Facts.holds
private local instance : StateLaws := StateLaws.holds
private local instance : Kinetic := Kinetic.holds
private local instance : Compass := Compass.holds
private local instance : Vec.Meter := Vec.Meter.holds
private local instance : Vec.Laws := Kinetic.laws

/-- The interior interval of a core has width at most one. -/
theorem core_width_le (c : Core) : c.t.width ≤ 1 := by
  show c.t.u - c.t.l ≤ 1
  linarith [c.lower, c.upper]

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]

section InSitu

variable {K : LogScale B.U} {C : ℝ} {a : Activation B} {c : Core}
  {x : ℤ → ComplexBandFamily B c.t Unit}

/-- [A, lines 13033–13036] with the clamped speeds of Section G.5
(`sec:G5`, line 12779). Any two interior slices of kept
representatives of a path form an edge: both are Maxwell and their
pair has a locally Lipschitz orbit. -/
theorem inSitu_edge (hk : ∀ i, 1 ≤ K.height i) (hx : InSitu (Oven.mk K C) Vec.gauge a c x)
    (j j' : ℤ) (i : α) : Vec.Edge (x j i) (x j' i) := by
  obtain ⟨b, hb⟩ := inSitu_bounds C
  obtain ⟨hcl, hmx, hsh, -⟩ := hb hk hx
  refine ⟨hmx j i, hmx j' i, _, product_bound (C := C) (hk i) (core_width_le c)
    (x := pick (x j i) (x j' i)) ?_ ?_ ?_⟩
  · rintro (_ | _)
    exacts [hmx j i, hmx j' i]
  · rintro (_ | _)
    exacts [tame (hcl j i), tame (hcl j' i)]
  · rintro (_ | _) (_ | _)
    exacts [hsh j j i, hsh j j' i, hsh j' j i, hsh j' j' i]

/-- [A, lines 13033–13036 and 13259–13270]. Consecutive interior
slices of kept representatives satisfy `Sweepable`, openai/math's
form of the hypotheses of the sweep theorem (`thm:sweep`, line 12561)
at scale `K`: one bond localizes every node, each pair has a
Lipschitz orbit, and the elliptic energy is `o(log K / K)`. -/
theorem inSitu_sweepable (hk : ∀ i, 1 ≤ K.height i)
    (hx : InSitu (Oven.mk K C) Vec.gauge a c x) (j : ℤ) :
    Sweepable Vec.gauge B.U K.height (x j) (x (j + 1)) := by
  obtain ⟨b, hb⟩ := inSitu_bounds C
  obtain ⟨hcl, hmx, -, hco⟩ := hb hk hx
  exact ⟨⟨b, .of_forall fun i => ⟨hmx j i, hcl j i⟩⟩,
    ⟨b, .of_forall fun i => ⟨hmx (j + 1) i, hcl (j + 1) i⟩⟩,
    .of_forall fun i => (inSitu_edge hk hx j (j + 1) i).2.2, hco j⟩

end InSitu

/-- [A, Lemma `lem:homogeneous-pairs`, line 12294, and lines
13048–13050]. On an interval of width at most one, conjugate reversal
keeps a pair sweepable: conjugation keeps a node Maxwell and
localized, turns an edge into an edge, and keeps the elliptic energy,
`H(a,b) = H(b̄,ā)`. -/
theorem sweepable_turn {P : PairGauge} (hP : Vec.Matches P) {k : α → ℝ} {t : Therm}
    (ht : t.width ≤ 1) {x y : ComplexBandFamily B t Unit} (h : Sweepable P B.U k x y) :
    Sweepable P B.U k y.conj x.conj := by
  have nest {z : ComplexBandFamily B t Unit} (hz : Nest B.U k z) : Nest B.U k z.conj := by
    obtain ⟨b, hb⟩ := hz
    obtain ⟨b', hb'⟩ := StateSpace.conj_close (I := Unit) 1 b
    exact ⟨b', hb.mono fun i h => ⟨StateSpace.Maxwell.conj h.1, hb' ht h.2⟩⟩
  refine ⟨nest h.right, nest h.left, h.edge.mono fun i e =>
      ((Vec.Laws.domains (A := B.arena i) (t := t)).edge.turn e).2.2,
    h.cost.congr' (h.edge.mono fun i e => ?_)⟩
  exact congrArg (fun r => k i / Real.log (k i) * r)
    ((Vec.Laws.atA (A := B.arena i) (t := t) hP).turn
      ((Vec.Meter.formulas (A := B.arena i) (t := t)).arc_of e)).symm

/-- [A, lines 13048–13050]. The conjugate reversal `j ↦ conj (x (1 - j))`
of a path of interior slices of kept representatives has sweepable
steps. -/
theorem inSitu_sweepable_turn {K : LogScale B.U} {C : ℝ} {a : Activation B} {c : Core}
    {x : ℤ → ComplexBandFamily B c.t Unit} (hk : ∀ i, 1 ≤ K.height i)
    (hx : InSitu (Oven.mk K C) Vec.gauge a c x) (j : ℤ) :
    Sweepable Vec.gauge B.U K.height (x (1 - j)).conj (x (1 - (j + 1))).conj := by
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  rw [show (1 : ℤ) - (j + 1) = -j by ring, show (1 : ℤ) - j = -j + 1 by ring]
  exact sweepable_turn hP (core_width_le c) (inSitu_sweepable hk hx (-j))

/-- (G3) (Corollary `cor:sweep`, `eq:G3`, line 12758) along two paths,
as in [A, lines 13041–13051]. When the steps of both paths are sweepable, the shifted
defect from a node of one path to the node of the other at the same
position does not depend on the position. -/
theorem Dshift_along {P : PairGauge} (hP : Vec.Matches P) {k : α → ℝ} (hk : Soil B k)
    {t : Therm} {x y : ℤ → ComplexBandFamily B t Unit}
    (hx : ∀ j, Sweepable P B.U k (x j) (x (j + 1)))
    (hy : ∀ j, Sweepable P B.U k (y j) (y (j + 1))) {s : ℝ} (hs : 0 ≤ s) (j : ℤ) :
    (x j).obj.Dshift s (y j).obj = (x 0).obj.Dshift s (y 0).obj := by
  have step (j : ℤ) := (hx j).Dshift hP hk (hy j) hs
  induction j with
  | zero => rfl
  | succ n ih => exact (step n).symm.trans ih
  | pred n ih => rw [step (-n - 1), sub_add_cancel]; exact ih

end

end SectionConjecture.LogBound.GridInputs
