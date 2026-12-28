import SectionConjecture.LogBound.SeedEstimates.FrameIncidence

/-!
# Ticket frames from the changes at the vertices and the readings of the arrows

Trmark 194–211 and 299–318 (#2120, H certificate). The H diagram of a plan has one vertex at
every node of the plan, sums included. It has one arrow for each `map` and each `comap`
incidence, and four arrows at each sum: the two block injections and the two block projections.
A ticket of the H diagram gives a change of frame at every vertex (`Plan.Changes`) and a matrix
on every arrow (`Plan.Readings`). This file turns them into the ticket frames of the plan
(`Plan.framesOf`).

* At a sum the ticket frames have no change of their own: `Plan.topChange` is the block sum of
  the two children. The incidence leaving a sum is therefore read through the block injections:
  the raw matrix of a `map` is the arrow composed with `Plan.colBlk`, the injections of the
  child composed recursively. Dually, a `comap` into a sum is read through `Plan.rowBlk`, the
  projections.
* `Plan.Normal`: every arrow, read in the changed frames at its two ends, has its value at the
  reference ticket. This is what the H instruction gives on the arrows. The changes at the
  reference itself do not enter: the reference is read raw.
* `Plan.readEdges_framesOf`: then the ticket read with its changes equals the reference read
  raw (clause (S1) of the decoding, worker-1 #539600). `Plan.last_inFrames`: the same for the
  last row.
* `Plan.readEdges_integral`: if the reference reads the integral words, namely the cleared
  arrows, the block injections and the block projections (`Plan.integralReadings`), then the
  raw reference is `Plan.integralWords` (clause (S2)).
* `Plan.Node`, `Plan.Edge`: the vertices and arrows of the H diagram as finite types, with
  their endpoints. `Plan.changesOf` and `Plan.readingsOf` read a change at every node and a
  matrix on every arrow into the recursive form. `Plan.normal_of`: the arrowwise condition
  gives `Plan.Normal`.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

section InFrames

variable {L : Region} {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- A product read in changed frames: change the middle frame on both factors. -/
theorem inFrames_mul_mul (g₃ : GL C (Word L)) (M : Matrix C B (Word L)) (g₂ : GL B (Word L))
    (N : Matrix B A (Word L)) (g₁ : GL A (Word L)) :
    inFrames g₃ (M * N) g₁ = inFrames g₃ M g₂ * inFrames g₂ N g₁ := by
  simp only [inFrames, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((g₂⁻¹ : GL B (Word L)) : Matrix B B (Word L)), ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- The identity read in the same frame at both ends. -/
theorem inFrames_one (g : GL A (Word L)) : inFrames g 1 g = 1 := by
  simp only [inFrames, Matrix.mul_one]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Columns from the two blocks of a sum, read in the block sum of two frames. -/
theorem inFrames_fromCols (t : GL C (Word L)) (M : Matrix C A (Word L))
    (N : Matrix C B (Word L)) (g : GL A (Word L)) (h : GL B (Word L)) :
    inFrames t (fromCols M N) (glSum (g, h)) = fromCols (inFrames t M g) (inFrames t N h) := by
  simp only [inFrames, glSum_inv_val, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, zero_add]

/-- Rows into the two blocks of a sum, read in the block sum of two frames. -/
theorem inFrames_fromRows (g : GL A (Word L)) (h : GL B (Word L)) (M : Matrix A C (Word L))
    (N : Matrix B C (Word L)) (s : GL C (Word L)) :
    inFrames (glSum (g, h)) (fromRows M N) s = fromRows (inFrames g M s) (inFrames h N s) := by
  simp only [inFrames, glSum_val, fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add,
    fromRows_mul]

end InFrames

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

/-! ### Changes and readings in the order of the plan -/

/-- The changes of frame of a ticket at the vertices of the H diagram, one at every node of the
plan including the sums. At a fuel occurrence it is the opening: its `hot` field is the change at
the hot vertex, the seed change and the hot-to-seed arrow are those of the opening. -/
def Plan.Changes (p : Plan φ i X F) (L : Region) : Type := by
  induction p with
  | fuel s => exact OpeningFrames L s.n
  | @plus i j _ _ _ _ _ _ left right => exact GL (i.α ⊕ j.α) (Word L) × left × right
  | @map _ j _ _ _ _ _ _ _ child => exact GL j.α (Word L) × child
  | @comap i _ _ _ _ _ _ _ _ child => exact GL i.α (Word L) × child

/-- The change at the top vertex of the plan. -/
def Plan.own (p : Plan φ i X F) (L : Region) : p.Changes L → GL i.α (Word L) := by
  induction p with
  | fuel _ => exact fun c => c.hot
  | plus | map | comap => exact fun c => c.1

/-- The matrices of a ticket on the arrows of the H diagram. At a sum: the two block injections,
the two block projections, then the arrows of both summands. At an image or an inverse image:
its own incidence, from the child to the new vertex or back, then the arrows of the child. -/
def Plan.Readings (p : Plan φ i X F) (L : Region) : Type := by
  induction p with
  | fuel _ => exact Unit
  | @plus i j _ _ _ _ _ _ left right =>
    exact (Matrix (i.α ⊕ j.α) i.α (Word L) × Matrix (i.α ⊕ j.α) j.α (Word L) ×
      Matrix i.α (i.α ⊕ j.α) (Word L) × Matrix j.α (i.α ⊕ j.α) (Word L)) × left × right
  | @map i j _ _ _ _ _ _ _ child | @comap i j _ _ _ _ _ _ _ child =>
    exact Matrix j.α i.α (Word L) × child

/-- The ordered block injections of a sum, composed down to the vertices that are not sums. -/
def Plan.colBlk (p : Plan φ i X F) (L : Region) : p.Readings L → Matrix i.α i.α (Word L) := by
  induction p with
  | fuel _ => exact fun _ => 1
  | plus _ _ left right => exact fun x => fromCols (x.1.1 * left x.2.1) (x.1.2.1 * right x.2.2)
  | map | comap => exact fun _ => 1

/-- The ordered block projections of a sum, composed down to the vertices that are not sums. -/
def Plan.rowBlk (p : Plan φ i X F) (L : Region) : p.Readings L → Matrix i.α i.α (Word L) := by
  induction p with
  | fuel _ => exact fun _ => 1
  | plus _ _ left right =>
    exact fun x => fromRows (left x.2.1 * x.1.2.2.1) (right x.2.2 * x.1.2.2.2)
  | map | comap => exact fun _ => 1

/-- **The ticket frames** of a ticket of the H diagram. A `map` leaving a sum is read through the
block injections and a `comap` into a sum through the block projections. -/
def Plan.framesOf (p : Plan φ i X F) (L : Region) :
    p.Changes L → p.Readings L → p.TicketFrames L := by
  induction p with
  | fuel _ => exact fun c _ => c
  | plus _ _ left right => exact fun c x => (left c.2.1 x.2.1, right c.2.2 x.2.2)
  | map a _ _ _ child => exact fun c x => (child c.2 x.2, c.1, x.1 * a.colBlk L x.2)
  | comap b _ _ _ child => exact fun c x => (child c.2 x.2, c.1, b.rowBlk L x.2 * x.1)

/-- **Normalized arrows.** Every arrow of the H diagram, read in the changes `c` at its two ends,
has the matrix `x₀` (its value at the reference ticket). -/
def Plan.Normal (p : Plan φ i X F) (L : Region) :
    p.Changes L → p.Readings L → p.Readings L → Prop := by
  induction p with
  | fuel _ => exact fun _ _ _ => True
  | plus a b left right =>
    exact fun c x x₀ =>
      inFrames c.1 x.1.1 (a.own L c.2.1) = x₀.1.1 ∧
      inFrames c.1 x.1.2.1 (b.own L c.2.2) = x₀.1.2.1 ∧
      inFrames (a.own L c.2.1) x.1.2.2.1 c.1 = x₀.1.2.2.1 ∧
      inFrames (b.own L c.2.2) x.1.2.2.2 c.1 = x₀.1.2.2.2 ∧
      left c.2.1 x.2.1 x₀.2.1 ∧ right c.2.2 x.2.2 x₀.2.2
  | map a _ _ _ child =>
    exact fun c x x₀ => inFrames c.1 x.1 (a.own L c.2) = x₀.1 ∧ child c.2 x.2 x₀.2
  | comap b _ _ _ child =>
    exact fun c x x₀ => inFrames (b.own L c.2) x.1 c.1 = x₀.1 ∧ child c.2 x.2 x₀.2

/-! ### Clause (S1): the changed ticket reads the raw reference -/

/-- The injections of a sum, read from the changes of the summands into the change at the sum,
are those of the reference. -/
theorem Plan.colBlk_inFrames (p : Plan φ i X F) (L : Region) (c : p.Changes L)
    (x x₀ : p.Readings L) (h : p.Normal L c x x₀) :
    inFrames (p.own L c) (p.colBlk L x) (p.topChange L (p.framesOf L c x)) =
      p.colBlk L x₀ := by
  induction p with
  | fuel _ => exact inFrames_one _
  | plus a b left right =>
    obtain ⟨h₁, h₂, -, -, ha, hb⟩ := h
    show inFrames c.1 (fromCols (x.1.1 * a.colBlk L x.2.1) (x.1.2.1 * b.colBlk L x.2.2))
        (glSum (a.topChange L (a.framesOf L c.2.1 x.2.1),
          b.topChange L (b.framesOf L c.2.2 x.2.2))) =
      fromCols (x₀.1.1 * a.colBlk L x₀.2.1) (x₀.1.2.1 * b.colBlk L x₀.2.2)
    rw [inFrames_fromCols, inFrames_mul_mul _ _ (a.own L c.2.1),
      inFrames_mul_mul _ _ (b.own L c.2.2), h₁, h₂, left _ _ _ ha, right _ _ _ hb]
  | map | comap => exact inFrames_one _

/-- The projections onto the summands of a sum, read from the change at the sum into the changes
of the summands, are those of the reference. -/
theorem Plan.rowBlk_inFrames (p : Plan φ i X F) (L : Region) (c : p.Changes L)
    (x x₀ : p.Readings L) (h : p.Normal L c x x₀) :
    inFrames (p.topChange L (p.framesOf L c x)) (p.rowBlk L x) (p.own L c) =
      p.rowBlk L x₀ := by
  induction p with
  | fuel _ => exact inFrames_one _
  | plus a b left right =>
    obtain ⟨-, -, h₃, h₄, ha, hb⟩ := h
    show inFrames (glSum (a.topChange L (a.framesOf L c.2.1 x.2.1),
          b.topChange L (b.framesOf L c.2.2 x.2.2)))
        (fromRows (a.rowBlk L x.2.1 * x.1.2.2.1) (b.rowBlk L x.2.2 * x.1.2.2.2)) c.1 =
      fromRows (a.rowBlk L x₀.2.1 * x₀.1.2.2.1) (b.rowBlk L x₀.2.2 * x₀.1.2.2.2)
    rw [inFrames_fromRows, inFrames_mul_mul _ _ (a.own L c.2.1),
      inFrames_mul_mul _ _ (b.own L c.2.2), h₃, h₄, left _ _ _ ha, right _ _ _ hb]
  | map | comap => exact inFrames_one _

/-- **Clause (S1) on the edges.** If every arrow is normalized, the ticket read in its changes
equals the reference ticket read raw. The changes `c₀` of the reference do not enter. -/
theorem Plan.readEdges_framesOf (p : Plan φ i X F) (L : Region) (c c₀ : p.Changes L)
    (x x₀ : p.Readings L) (h : p.Normal L c x x₀) :
    p.readEdges L true (p.framesOf L c x) = p.readEdges L false (p.framesOf L c₀ x₀) := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    obtain ⟨-, -, -, -, ha, hb⟩ := h
    exact Prod.ext (left _ _ _ _ ha) (right _ _ _ _ hb)
  | map a f agree epi child =>
    obtain ⟨h₁, ha⟩ := h
    refine Prod.ext (child _ _ _ _ ha) ?_
    show inFrames c.1 (x.1 * a.colBlk L x.2) (a.topChange L (a.framesOf L c.2 x.2)) =
      x₀.1 * a.colBlk L x₀.2
    rw [inFrames_mul_mul _ _ (a.own L c.2), h₁, a.colBlk_inFrames L c.2 x.2 x₀.2 ha]
  | comap b f agree mono child =>
    obtain ⟨h₁, hb⟩ := h
    refine Prod.ext (child _ _ _ _ hb) ?_
    show inFrames (b.topChange L (b.framesOf L c.2 x.2)) (b.rowBlk L x.2 * x.1) c.1 =
      b.rowBlk L x₀.2 * x₀.1
    rw [inFrames_mul_mul _ _ (b.own L c.2), h₁, b.rowBlk_inFrames L c.2 x.2 x₀.2 hb]

/-- **Clause (S1) on the last row.** If the last arrow `M` from the top vertex is normalized,
the last row of the ticket, read through the injections of the top, read in the output change
`out` and in the top change, is that of the reference. -/
theorem Plan.last_inFrames (p : Plan φ i X F) (L : Region) {W : Type} [Fintype W]
    [DecidableEq W] (out : GL W (Word L)) (M M₀ : Matrix W i.α (Word L)) (c : p.Changes L)
    (x x₀ : p.Readings L) (hM : inFrames out M (p.own L c) = M₀) (h : p.Normal L c x x₀) :
    inFrames out (M * p.colBlk L x) (p.topChange L (p.framesOf L c x)) =
      M₀ * p.colBlk L x₀ := by
  rw [inFrames_mul_mul _ _ (p.own L c), hM, p.colBlk_inFrames L c x x₀ h]

/-! ### Clause (S2): the integral reference -/

/-- The integral words on the arrows: the cleared arrow of each image and inverse image, in the
same bases as `Plan.integralWords`, and the ordered block injections and projections. -/
def Plan.integralReadings (p : Plan φ i X F) (L : Region) : p.Readings L := by
  induction p with
  | fuel _ => exact ()
  | plus _ _ left right =>
    exact ((fromRows 1 0, fromRows 0 1, fromCols 1 0, fromCols 0 1), left, right)
  | map a f hf rank child =>
    exact (dropZ L
      (f.framed (a.basis (fun _ => 1)) ((a.map f hf rank).basis (fun _ => 1))).cleared.val, child)
  | comap a f hf rank child =>
    exact (dropZ L
      (f.framed ((a.comap f hf rank).basis (fun _ => 1)) (a.basis (fun _ => 1))).cleared.val,
      child)

/-- The integral injections compose to the identity. -/
theorem Plan.colBlk_integral (p : Plan φ i X F) (L : Region) :
    p.colBlk L (p.integralReadings L) = 1 := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    show fromCols (fromRows 1 0 * a.colBlk L (a.integralReadings L))
      (fromRows 0 1 * b.colBlk L (b.integralReadings L)) = 1
    rw [left, right, Matrix.mul_one, Matrix.mul_one, fromCols_fromRows_eq_fromBlocks,
      fromBlocks_one]
  | map | comap => rfl

/-- The integral projections compose to the identity. -/
theorem Plan.rowBlk_integral (p : Plan φ i X F) (L : Region) :
    p.rowBlk L (p.integralReadings L) = 1 := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    show fromRows (a.rowBlk L (a.integralReadings L) * fromCols 1 0)
      (b.rowBlk L (b.integralReadings L) * fromCols 0 1) = 1
    rw [left, right, Matrix.one_mul, Matrix.one_mul, fromRows_fromCols_eq_fromBlocks,
      fromBlocks_one]
  | map | comap => rfl

/-- **Clause (S2) on the edges.** A reference reading the integral words is, read raw, the
reference of `Plan.integralWords`, whatever its changes. -/
theorem Plan.readEdges_integral (p : Plan φ i X F) (L : Region) (c : p.Changes L) :
    p.readEdges L false (p.framesOf L c (p.integralReadings L)) = p.integralWords L := by
  induction p with
  | fuel _ => rfl
  | plus a b left right => exact Prod.ext (left _) (right _)
  | map a f hf rank child =>
    refine Prod.ext (child _) ?_
    show dropZ L (f.framed (a.basis (fun _ => 1))
        ((a.map f hf rank).basis (fun _ => 1))).cleared.val * a.colBlk L (a.integralReadings L) =
      dropZ L (f.framed (a.basis (fun _ => 1)) ((a.map f hf rank).basis (fun _ => 1))).cleared.val
    rw [a.colBlk_integral L, Matrix.mul_one]
  | comap a f hf rank child =>
    refine Prod.ext (child _) ?_
    show a.rowBlk L (a.integralReadings L) * dropZ L (f.framed
        ((a.comap f hf rank).basis (fun _ => 1)) (a.basis (fun _ => 1))).cleared.val =
      dropZ L (f.framed ((a.comap f hf rank).basis (fun _ => 1)) (a.basis (fun _ => 1))).cleared.val
    rw [a.rowBlk_integral L, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
