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
  their endpoints. Each vertex carries its subplan (`Plan.nodeSub`), and with it its index,
  its comparisons and, given the inputs, its integral vertex. `Plan.changesOf` and
  `Plan.readingsOf` read a change at every node and a matrix on every arrow into the recursive
  form. `Plan.normal_of`: the arrowwise condition gives `Plan.Normal`. `Plan.edgeInt`: the
  integer matrix of each arrow, whose reductions are the integral words
  (`Plan.readingsOf_edgeInt`).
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

section Blocks

variable (L : Region) (I J : Type)

/-- The block injection of the first summand. -/
def blockInl [DecidableEq I] : Matrix (I ⊕ J) I ℤ :=
  fromRows 1 0

/-- The block injection of the second summand. -/
def blockInr [DecidableEq J] : Matrix (I ⊕ J) J ℤ :=
  fromRows 0 1

/-- The block projection onto the first summand. -/
def blockFst [DecidableEq I] : Matrix I (I ⊕ J) ℤ :=
  fromCols 1 0

/-- The block projection onto the second summand. -/
def blockSnd [DecidableEq J] : Matrix J (I ⊕ J) ℤ :=
  fromCols 0 1

/-- The block injection of the first summand, reduced to a word. -/
theorem dropZ_blockInl [DecidableEq I] : dropZ L (blockInl I J) = fromRows 1 0 := by
  rw [dropZ, blockInl, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]

/-- The block injection of the second summand, reduced to a word. -/
theorem dropZ_blockInr [DecidableEq J] : dropZ L (blockInr I J) = fromRows 0 1 := by
  rw [dropZ, blockInr, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]

/-- The block projection onto the first summand, reduced to a word. -/
theorem dropZ_blockFst [DecidableEq I] : dropZ L (blockFst I J) = fromCols 1 0 := by
  rw [dropZ, blockFst, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]

/-- The block projection onto the second summand, reduced to a word. -/
theorem dropZ_blockSnd [DecidableEq J] : dropZ L (blockSnd I J) = fromCols 0 1 := by
  rw [dropZ, blockSnd, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]

end Blocks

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

/-! ### The vertices and arrows of the H diagram as finite types -/

/-- The nodes strictly below the top of a plan: for a sum, the nodes of both summands; for an
image or an inverse image, those of the child. -/
def Plan.Below (p : Plan φ i X F) : Type := by
  induction p with
  | fuel _ => exact Empty
  | plus _ _ left right => exact (Unit ⊕ left) ⊕ (Unit ⊕ right)
  | map _ _ _ _ child | comap _ _ _ _ child => exact Unit ⊕ child

/-- The vertices of the H diagram of a plan: its top (`Sum.inl ()`) and the nodes below it,
sums included. -/
abbrev Plan.Node (p : Plan φ i X F) : Type := Unit ⊕ p.Below

instance Plan.instFintypeBelow (p : Plan φ i X F) : Fintype p.Below := by
  induction p with
  | fuel _ => exact inferInstanceAs (Fintype Empty)
  | plus a b left right =>
    letI := left
    letI := right
    exact inferInstanceAs (Fintype ((Unit ⊕ a.Below) ⊕ (Unit ⊕ b.Below)))
  | map a _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype (Unit ⊕ a.Below))
  | comap b _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype (Unit ⊕ b.Below))

instance Plan.instDecidableEqBelow (p : Plan φ i X F) : DecidableEq p.Below := by
  induction p with
  | fuel _ => exact inferInstanceAs (DecidableEq Empty)
  | plus a b left right =>
    letI := left
    letI := right
    exact inferInstanceAs (DecidableEq ((Unit ⊕ a.Below) ⊕ (Unit ⊕ b.Below)))
  | map a _ _ _ child =>
    letI := child
    exact inferInstanceAs (DecidableEq (Unit ⊕ a.Below))
  | comap b _ _ _ child =>
    letI := child
    exact inferInstanceAs (DecidableEq (Unit ⊕ b.Below))

variable (φ) in
/-- A plan at some index, such as the subplan at a node of a plan. -/
structure SubPlan : Type 1 where
  /-- The index. -/
  n : FI
  /-- The comparisons. -/
  X : P → PointComparison n
  /-- The flags. -/
  F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n
  /-- The plan. -/
  plan : Plan φ n X F

/-- The subplan at each node strictly below the top. -/
def Plan.belowSub (p : Plan φ i X F) : p.Below → SubPlan φ := by
  induction p with
  | fuel _ => exact fun e => Empty.elim e
  | plus a b left right =>
    exact Sum.elim (Sum.elim (fun _ => ⟨_, _, _, a⟩) left) (Sum.elim (fun _ => ⟨_, _, _, b⟩) right)
  | map a _ _ _ child => exact Sum.elim (fun _ => ⟨_, _, _, a⟩) child
  | comap b _ _ _ child => exact Sum.elim (fun _ => ⟨_, _, _, b⟩) child

/-- The subplan at each vertex of the H diagram: the plan itself at the top. -/
def Plan.nodeSub (p : Plan φ i X F) : p.Node → SubPlan φ :=
  Sum.elim (fun _ => ⟨i, X, F, p⟩) p.belowSub

/-- The index of each vertex of the H diagram. -/
abbrev Plan.nodeIx (p : Plan φ i X F) (n : p.Node) : FI := (p.nodeSub n).n

/-- The inputs of the subplan at a vertex are inputs of the plan. -/
theorem Plan.nodeSub_inputs (p : Plan φ i X F) (n : p.Node) {s : Input R P}
    (hs : s ∈ (p.nodeSub n).plan.inputs) : s ∈ p.inputs := by
  induction p with
  | fuel _ =>
    rcases n with _ | e
    · exact hs
    · exact Empty.elim e
  | plus a b left right =>
    rcases n with _ | (m | m)
    · exact hs
    · exact List.mem_append_left _ (left m hs)
    · exact List.mem_append_right _ (right m hs)
  | map a _ _ _ child | comap a _ _ _ child =>
    rcases n with _ | m
    · exact hs
    · exact child m hs

/-- The arrows of the H diagram. At a sum: the two block injections and the two block
projections, `((inl, inr), (fst, snd))`, then the arrows of both summands. At an image or an
inverse image: its own incidence, then the arrows of the child. -/
def Plan.Edge (p : Plan φ i X F) : Type := by
  induction p with
  | fuel _ => exact Empty
  | plus _ _ left right => exact ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ (left ⊕ right)
  | map _ _ _ _ child | comap _ _ _ _ child => exact Unit ⊕ child

instance Plan.instFintypeEdge (p : Plan φ i X F) : Fintype p.Edge := by
  induction p with
  | fuel _ => exact inferInstanceAs (Fintype Empty)
  | plus a b left right =>
    letI := left
    letI := right
    exact inferInstanceAs (Fintype (((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ (a.Edge ⊕ b.Edge)))
  | map a _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype (Unit ⊕ a.Edge))
  | comap b _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype (Unit ⊕ b.Edge))

/-- The source of each arrow: the summand for an injection, the sum for a projection, the child
for an image and the new vertex for an inverse image. -/
def Plan.edgeSrc (p : Plan φ i X F) : p.Edge → p.Node := by
  induction p with
  | fuel _ => exact fun e => Empty.elim e
  | plus _ _ left right =>
    exact Sum.elim
      (Sum.elim (Sum.elim (fun _ => Sum.inr (Sum.inl (Sum.inl ())))
          (fun _ => Sum.inr (Sum.inr (Sum.inl ()))))
        (fun _ => Sum.inl ()))
      (Sum.elim (fun e => Sum.inr (Sum.inl (left e))) (fun e => Sum.inr (Sum.inr (right e))))
  | map _ _ _ _ child =>
    exact Sum.elim (fun _ => Sum.inr (Sum.inl ())) (fun e => Sum.inr (child e))
  | comap _ _ _ _ child => exact Sum.elim (fun _ => Sum.inl ()) (fun e => Sum.inr (child e))

/-- The target of each arrow. -/
def Plan.edgeTgt (p : Plan φ i X F) : p.Edge → p.Node := by
  induction p with
  | fuel _ => exact fun e => Empty.elim e
  | plus _ _ left right =>
    exact Sum.elim
      (Sum.elim (fun _ => Sum.inl ())
        (Sum.elim (fun _ => Sum.inr (Sum.inl (Sum.inl ())))
          (fun _ => Sum.inr (Sum.inr (Sum.inl ())))))
      (Sum.elim (fun e => Sum.inr (Sum.inl (left e))) (fun e => Sum.inr (Sum.inr (right e))))
  | map _ _ _ _ child => exact Sum.elim (fun _ => Sum.inl ()) (fun e => Sum.inr (child e))
  | comap _ _ _ _ child =>
    exact Sum.elim (fun _ => Sum.inr (Sum.inl ())) (fun e => Sum.inr (child e))

/-- A change of frame at every vertex. -/
abbrev Plan.NodeChanges (p : Plan φ i X F) (L : Region) : Type :=
  ∀ n : p.Node, GL (p.nodeIx n).α (Word L)

/-- A matrix on every arrow, from its source to its target. -/
abbrev Plan.EdgeMatrices (p : Plan φ i X F) (L : Region) : Type :=
  ∀ e : p.Edge, Matrix (p.nodeIx (p.edgeTgt e)).α (p.nodeIx (p.edgeSrc e)).α (Word L)

/-- The changes at the vertices in the order of the plan. At a fuel occurrence the hot change is
the change at its vertex; the seed change and the hot-to-seed arrow are read from `o`. -/
def Plan.changesOf (p : Plan φ i X F) (L : Region) :
    p.NodeChanges L → (∀ n : p.Node, OpeningFrames L (p.nodeIx n)) → p.Changes L := by
  induction p with
  | fuel _ => exact fun g o => ⟨g (Sum.inl ()), (o (Sum.inl ())).seed, (o (Sum.inl ())).arrow⟩
  | plus _ _ left right =>
    exact fun g o => (g (Sum.inl ()),
      left (fun n => g (Sum.inr (Sum.inl n))) (fun n => o (Sum.inr (Sum.inl n))),
      right (fun n => g (Sum.inr (Sum.inr n))) (fun n => o (Sum.inr (Sum.inr n))))
  | map _ _ _ _ child | comap _ _ _ _ child =>
    exact fun g o => (g (Sum.inl ()), child (fun n => g (Sum.inr n)) (fun n => o (Sum.inr n)))

/-- The matrices on the arrows in the order of the plan. -/
def Plan.readingsOf (p : Plan φ i X F) (L : Region) : p.EdgeMatrices L → p.Readings L := by
  induction p with
  | fuel _ => exact fun _ => ()
  | plus _ _ left right =>
    exact fun M => ((M (Sum.inl (Sum.inl (Sum.inl ()))), M (Sum.inl (Sum.inl (Sum.inr ()))),
        M (Sum.inl (Sum.inr (Sum.inl ()))), M (Sum.inl (Sum.inr (Sum.inr ())))),
      left (fun e => M (Sum.inr (Sum.inl e))), right (fun e => M (Sum.inr (Sum.inr e))))
  | map _ _ _ _ child | comap _ _ _ _ child =>
    exact fun M => (M (Sum.inl ()), child (fun e => M (Sum.inr e)))

/-- The change at the top is the change at the top vertex. -/
theorem Plan.own_changesOf (p : Plan φ i X F) (L : Region) (g : p.NodeChanges L)
    (o : ∀ n : p.Node, OpeningFrames L (p.nodeIx n)) :
    p.own L (p.changesOf L g o) = g (Sum.inl ()) := by
  induction p with
  | fuel _ | plus | map | comap => rfl

/-- **Arrowwise normalization.** If every arrow, read in the changes at its two ends, has its
value at the reference, the readings are normalized. -/
theorem Plan.normal_of (p : Plan φ i X F) (L : Region) (g : p.NodeChanges L)
    (o : ∀ n : p.Node, OpeningFrames L (p.nodeIx n)) (M M₀ : p.EdgeMatrices L)
    (h : ∀ e, inFrames (g (p.edgeTgt e)) (M e) (g (p.edgeSrc e)) = M₀ e) :
    p.Normal L (p.changesOf L g o) (p.readingsOf L M) (p.readingsOf L M₀) := by
  induction p with
  | fuel _ => trivial
  | plus a b left right =>
    have ea := a.own_changesOf L (fun n => g (Sum.inr (Sum.inl n)))
      (fun n => o (Sum.inr (Sum.inl n)))
    have eb := b.own_changesOf L (fun n => g (Sum.inr (Sum.inr n)))
      (fun n => o (Sum.inr (Sum.inr n)))
    refine ⟨?_, ?_, ?_, ?_, left _ _ _ _ (fun e => h (Sum.inr (Sum.inl e))),
      right _ _ _ _ (fun e => h (Sum.inr (Sum.inr e)))⟩
    · exact (congrArg (inFrames _ _) ea).trans (h (Sum.inl (Sum.inl (Sum.inl ()))))
    · exact (congrArg (inFrames _ _) eb).trans (h (Sum.inl (Sum.inl (Sum.inr ()))))
    · exact (congrArg (fun t => inFrames t _ _) ea).trans (h (Sum.inl (Sum.inr (Sum.inl ()))))
    · exact (congrArg (fun t => inFrames t _ _) eb).trans (h (Sum.inl (Sum.inr (Sum.inr ()))))
  | map a _ _ _ child =>
    have ea := a.own_changesOf L (fun n => g (Sum.inr n)) (fun n => o (Sum.inr n))
    exact ⟨(congrArg (inFrames _ _) ea).trans (h (Sum.inl ())),
      child _ _ _ _ (fun e => h (Sum.inr e))⟩
  | comap b _ _ _ child =>
    have eb := b.own_changesOf L (fun n => g (Sum.inr n)) (fun n => o (Sum.inr n))
    exact ⟨(congrArg (fun t => inFrames t _ _) eb).trans (h (Sum.inl ())),
      child _ _ _ _ (fun e => h (Sum.inr e))⟩

/-! ### The integer matrices of the arrows -/


/-- The integer matrix of each arrow at the integral bases: the block injections and projections
at a sum, the cleared arrow of each image and inverse image. -/
def Plan.edgeInt (p : Plan φ i X F) :
    ∀ e : p.Edge, Matrix (p.nodeIx (p.edgeTgt e)).α (p.nodeIx (p.edgeSrc e)).α ℤ := by
  induction p with
  | fuel _ => exact fun e => Empty.elim e
  | plus _ _ left right =>
    intro e
    rcases e with ((_ | _) | (_ | _)) | (e | e)
    · exact blockInl _ _
    · exact blockInr _ _
    · exact blockFst _ _
    · exact blockSnd _ _
    · exact left e
    · exact right e
  | map a f hf rank child =>
    intro e
    rcases e with _ | e
    · exact (f.framed (a.basis (fun _ => 1)) ((a.map f hf rank).basis (fun _ => 1))).cleared.val
    · exact child e
  | comap a f hf rank child =>
    intro e
    rcases e with _ | e
    · exact (f.framed ((a.comap f hf rank).basis (fun _ => 1)) (a.basis (fun _ => 1))).cleared.val
    · exact child e

/-- The integral words are the reductions of the integer matrices of the arrows. -/
theorem Plan.readingsOf_edgeInt (p : Plan φ i X F) (L : Region) :
    p.readingsOf L (fun e => dropZ L (p.edgeInt e)) = p.integralReadings L := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    exact Prod.ext (Prod.ext (dropZ_blockInl L _ _) (Prod.ext (dropZ_blockInr L _ _)
      (Prod.ext (dropZ_blockFst L _ _) (dropZ_blockSnd L _ _)))) (Prod.ext left right)
  | map _ _ _ _ child | comap _ _ _ _ child => exact Prod.ext rfl child

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
