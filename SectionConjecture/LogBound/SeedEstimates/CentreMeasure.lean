import SectionConjecture.LogBound.SeedEstimates.NoteReadings
import SectionConjecture.LogBound.SeedEstimates.VertexFrames

/-!
# Read the dormant flag at the displaced centre

For #2721 and #3672, trcal 113–131 and 349–369. The active flags, spins,
gauges, source addresses and rational maps belong to the original evaluation.
One Betti matrix is specified at each vertex and centre, before choosing the
sampling phase or marking. Its quiescent flag supplies the dormant flag.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe u v z

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {System : Type u} {T : OrdinaryTree System} {Ctr : Type z}

/-- The displaced grading at one address, indexed by centre and original family. -/
abbrev CentreMatrix (S : Transport.Scale) (Ctr : Type z) :=
  Ctr → ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J → GL J (★ℂ)

/-- A grading at each address, with distinct entries for repeated leaves. -/
abbrev CentreMatrices (T : OrdinaryTree System) (S : Transport.Scale) (Ctr : Type z) :=
  T.Vertex → CentreMatrix S Ctr

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- The new snapshot is used only for measurement. No new de Rham morphism is asserted. -/
def atCentre (X : ComparisonFamily S.diagram I) (H : GL I (★ℂ)) : ComparisonFamily S.diagram I :=
  { X with H := fun _ => H }

/-- A single cost exponent before the centre, radius or phase is specified. -/
def centreCosts (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr) (Z : CentreMatrix S Ctr)
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I)
    (D : S.Pick → GL I (★ℝ)) (m : ℕ) : Prop :=
  ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
    (bettiCase (atCentre X (Z c X)) (Φ c X F D u.s) D ⟨pk c, β, w, u⟩).Costs S.k m

/-- Use the original transport with the local dormant flag and original active flag. -/
abbrev centreReads (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr) (Z : CentreMatrix S Ctr)
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band)
    (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
    {B : Wire} (x : L → B.Register a) {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) : Prop :=
  Reads b x (fun j => untwist (X.across (pk c) (ph j).turn (pk c) 0)
    (d.run K (bettiCase (atCentre X (Z c X)) (Φ c X F D (ph j).s) D ⟨pk c, β, w, ph j⟩)))

/-- At a diagonal return the move is relative to the initial turn.
This changes no ratio of moves at this pick. -/
def diagonalAt (X : ComparisonFamily S.diagram I) (H : GL I (★ℂ)) : ComparisonFamily S.diagram I :=
  { atCentre X H with move := fun p n => X.across p n p 0 }

/-- The same right factor cancels even when neither turn is the initial one. -/
theorem diagonalAt_across (X : ComparisonFamily S.diagram I) (H : GL I (★ℂ))
    (p : S.Pick) (n k : S.diagram.Turn) :
    (diagonalAt X H).across p n p k = X.across p n p k := by
  simp [ComparisonFamily.across, diagonalAt, mul_assoc]

/-- Only the readings and moves are local. Keep the tag, original flag and gauge. -/
def diagonalNode {Tag : Type u} (ν : FuelNode S Tag) (H : GL ν.J (★ℂ)) : FuelNode S Tag :=
  { ν with Y := diagonalAt ν.Y H }

/-- The displaced dormant flag retains the same cost exponent. -/
theorem centre_cost {pk : Ctr → S.Pick} {Φ : NodeFrames S Ctr} {m : ℕ}
    {Z : CentreMatrix S Ctr} (co : FramedCosts pk Φ X F D m)
    (b : ∀ c, Casts (Z c X) m ∧ Both (Poly S.k) (Z c X)) : centreCosts pk Φ Z X F D m := by
  intro c β w u
  exact ⟨(co c w u).active, (b c).1.fits.push (Units.isUnit _), (co c w u).gauge⟩

/-- Change the dormant grading while keeping the spin and measured transports. -/
theorem centre_node {H : GL I (★ℂ)} {m : ℕ} {p : S.Pick}
    (a : BettiNode X p) (b : Casts H m ∧ Both (Poly S.k) H) : BettiNode (atCentre X H) p :=
  ⟨⟨_, b.1⟩, b.2, a.spin, a.across⟩

/-- A displaced square with the same Betti arrow gives the required edge. -/
theorem centre_edge {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {H : GL I (★ℂ)} {H' : GL J (★ℂ)}
    {g : Matrix J I ℚ} {p : S.Pick} (e : BettiEdge X Y p g)
    (hh : g.map (Rat.castHom (★ℂ)) * H.val = H'.val * g.map (Rat.castHom (★ℂ))) :
    BettiEdge (atCentre X H) (atCentre Y H') p g :=
  ⟨hh, e.spin, e.across⟩

/-- The case of the displaced sum is the ordered sum of the two displaced cases. -/
theorem centre_sum {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {E : S.Pick → GL J (★ℝ)}
    {H : GL I (★ℂ)} {H' : GL J (★ℂ)} {m : ℕ} (s : Casts H m) (r : Casts H' m)
    (q : S.Visitor) (A : ModuleFlag (★ℂ) I) (B : ModuleFlag (★ℂ) J) :
    bettiCase (atCentre (X.sum Y) (glSum (H, H'))) (A.plus B) (fun t => glSum (D t, E t)) q =
      (bettiCase (atCentre X H) A D q).sum (bettiCase (atCentre Y H') B E q) := by
  simp only [bettiCase, atCentre, Case.sum, ComparisonFamily.sum, glSum_val, s.read_sum r]
  have eq : @ModuleFlag.plus (★ℂ) _ I J = pairTape := rfl
  erw [eq]
  rw [push_pair, push_pair]

namespace Evaluation

variable [Tangent.Current] {realizes : Realizes S System} [FrameIx I]

/-- Ordinary arrows must carry the displaced grading in the same Betti frames.
These identities refer to the matrices, without asserting a bound on motion
from the algebraic reference point. -/
def CentreEdges (pk : Ctr → S.Pick) (ev : Evaluation realizes T X F D) :
    T.CentreMatrices S Ctr → Prop := by
  induction ev with
  | fuel => exact fun _ => True
  | @plus r s _ _ _ _ _ _ _ _ X Y _ _ _ _ _ _ hr hs =>
    exact fun Z =>
      hr (fun v => Z (some (.inl v))) ∧ hs (fun v => Z (some (.inr v))) ∧
      ∀ c, Z none c (X.sum Y) = glSum (Z (some (.inl r.top)) c X, Z (some (.inr s.top)) c Y)
  | @map r _ _ _ _ _ _ _ _ _ X Y f _ _ _ _ _ _ _ _ hr =>
    exact fun Z => hr (fun v => Z (some v)) ∧ ∀ c,
      let g := (X.rat Y f (pk c)).map (Rat.castHom (★ℂ))
      g * (Z (some r.top) c X).val = (Z none c Y).val * g
  | @comap r _ _ _ _ _ _ _ _ _ X Y f _ _ _ _ _ _ _ _ hr =>
    exact fun Z => hr (fun v => Z (some v)) ∧ ∀ c,
      let g := (X.rat Y f (pk c)).map (Rat.castHom (★ℂ))
      g * (Z none c X).val = (Z (some r.top) c Y).val * g
  | @reframe r _ _ _ _ _ _ X _ _ _ _ hr =>
    exact fun Z => hr (fun v => Z (some v)) ∧ ∀ c, Z none c X = Z (some r.top) c X

/-- The prescribed exponent and scale bound hold for every displaced grading. -/
def CentreBounds (ev : Evaluation realizes T X F D) (Z : T.CentreMatrices S Ctr) (m : ℕ) : Prop :=
  ev.AtVertices fun i {_} _ _ Y _ _ =>
    ∀ c, Casts (Z i c Y) m ∧ Both (Poly S.k) (Z i c Y)

/-- Specialize the uniform bounds to the output of this subtree. -/
theorem CentreBounds.root {ev : Evaluation realizes T X F D} {Z : T.CentreMatrices S Ctr}
    {m : ℕ} (h : ev.CentreBounds Z m) :
    ∀ c, Casts (Z T.top c X) m ∧ Both (Poly S.k) (Z T.top c X) := by
  cases ev with
  | fuel => exact h
  | plus | map | comap | reframe => exact h.1

/-- Extract the displaced cost of the exact leaf requested by the source code.
Repeated occurrences retain their own positions. -/
theorem CentreBounds.leaf_costs {ev : Evaluation realizes T X F D}
    {Z : T.CentreMatrices S Ctr} {m : ℕ} (h : ev.CentreBounds Z m)
    {pk : Ctr → S.Pick} {Φ : T.VertexFrames S Ctr} (co : ev.VertexCosts pk Φ m) (i : T.Code) :
    let ν := ev.node i
    centreCosts pk (Φ (T.leafVertex i)) (Z (T.leafVertex i)) ν.Y ν.G ν.E m := by
  induction ev with
  | fuel => exact centre_cost (Z := Z ()) co h
  | plus _ _ left right =>
    cases i with
    | inl x => exact left h.2.1 co.2.1 x
    | inr x => exact right h.2.2 co.2.2 x
  | map _ _ _ _ _ child | comap _ _ _ _ _ child | reframe _ _ child =>
    exact child h.2 co.2 i

/-- The exponent m, active flags and addresses are unchanged. The two
measurements at a leaf and the root both use their own displaced dormant flag. -/
theorem centre_reads_at (ev : Evaluation realizes T X F D) [Giant S.k]
    (sector : ∀ {β : ★ℝ} (u : S.Phase β), Holds (Poly S.k) u.sector)
    (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (laws : ev.VertexLaws pk Φ)
    {m : ℕ} (cost : ev.VertexCosts pk Φ m) (Z : T.CentreMatrices S Ctr)
    (edges : ev.CentreEdges pk Z) (bounds : ev.CentreBounds Z m) :
    centreCosts pk (Φ T.top) (Z T.top) X F D m ∧
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
        (ph : L → S.Phase β) {Λ : Type v} (node : T.Code → Λ) (lw : Λ → Wire)
        (x : ∀ ν, L → (lw ν).Register a),
      (∀ i, let ν := ev.node i
        centreReads pk (Φ (T.leafVertex i)) (Z (T.leafVertex i)) b d K c w ph (x (node i)) ν.Y ν.G ν.E) →
      centreReads pk (Φ T.top) (Z T.top) b d K c w ph
        (fun j => (T.compile node).src a t K lw (fun ν => x ν j)) X F D := by
  induction ev with
  | fuel ν _ _ _ =>
    refine ⟨centre_cost (Z := Z ()) cost bounds, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaf
    exact leaf ()
  | @plus r s i _ _ _ j _ _ _ X Y F G D E g g' ih ih' =>
    obtain ⟨co, cr, cs⟩ := cost
    have br : g.CentreBounds (fun v => Z (some (.inl v))) m := bounds.2.1
    have bs : g'.CentreBounds (fun v => Z (some (.inr v))) m := bounds.2.2
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some (.inl v))) laws.1 cr _ edges.1 br
    obtain ⟨cy, ry⟩ := ih' (fun v => Φ (some (.inr v))) laws.2.1 cs _ edges.2.1 bs
    have add := laws.2.2
    have ax := g.betti_sound
    have ay := g'.betti_sound
    refine ⟨centre_cost (Z := Z none) co bounds.1, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have rs := Reads.sum wide.1 (fun j => (cx c w (ph j)).good) (fun j => (cy c w (ph j)).good)
      (fun j => ax.across ..) (fun j => ay.across ..)
      (rx b d K wide c w ph (node ∘ Sum.inl) lw x (fun i => leaves (.inl i)))
      (ry b d K wide c w ph (node ∘ Sum.inr) lw x (fun i => leaves (.inr i)))
    exact rs.congr fun j => by
      rw [top, add c w (ph j), edges.2.2 c,
        centre_sum (br.root c).1 (bs.root c).1, ComparisonFamily.across_sum]
  | @map r n i _ _ _ j _ _ _ X Y f F D E g anchor hf hs dg ih =>
    obtain ⟨cy, child⟩ := cost
    have br : g.CentreBounds (fun v => Z (some v)) m := bounds.2
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some v)) laws.1 child _ edges.1 br
    have split := laws.2.1
    have cy := centre_cost (Z := Z none) cy bounds.1
    refine ⟨cy, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have nx := centre_node (g.betti_node (pk c)) (br.root c)
    have ny := centre_node ((g.map anchor hf hs dg).betti_node (pk c)) (bounds.1 c)
    have e := centre_edge (bettiEdge_of_goodMap hf (pk c)) (edges.2 c)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.onto (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase (atCentre X (Z (some r.top) c X))
        (Φ (some r.top) c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase (atCentre Y (Z none c Y))
        (Φ none c Y (F.map (castL f)) E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_onto_of_gap (q := ⟨pk c, β, w, ph l⟩) d.gap nx ny e
        ((hf.msurj _).mpr hs)
        (dg _) (sector _) (split c w (ph l))) (rx b d K wide c w ph node lw x leaves)
  | @comap r n i _ _ _ j _ _ _ X Y f G D E g anchor hf hi dg ih =>
    obtain ⟨cx, child⟩ := cost
    have br : g.CentreBounds (fun v => Z (some v)) m := bounds.2
    obtain ⟨cy, ry⟩ := ih (fun v => Φ (some v)) laws.1 child _ edges.1 br
    have split := laws.2.1
    have cx := centre_cost (Z := Z none) cx bounds.1
    refine ⟨cx, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have ny := centre_node (g.betti_node (pk c)) (br.root c)
    have nx := centre_node ((g.comap anchor hf hi dg).betti_node (pk c)) (bounds.1 c)
    have e := centre_edge (bettiEdge_of_goodMap hf (pk c)) (edges.2 c)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.into (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase (atCentre X (Z none c X))
        (Φ none c X (G.comap (castL f)) D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase (atCentre Y (Z (some r.top) c Y))
        (Φ (some r.top) c Y G E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_into_of_gap (q := ⟨pk c, β, w, ph l⟩) d.gap nx ny e
        ((hf.minj _).mpr hi)
        (dg _) (sector _) (split c w (ph l))) (ry b d K wide c w ph node lw x leaves)
  | @reframe r n i _ _ orig fr X F D g anchor ih =>
    obtain ⟨co, child⟩ := cost
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some v)) laws.1 child _ edges.1 bounds.2
    have same := laws.2
    refine ⟨centre_cost (Z := Z none) co bounds.1, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have ax := (by let _ := orig; exact g.betti_sound :
      X.Sound (fun _ => True) (Poly S.k) Limited)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    have rs := Reads.reframe_of_gap (b := b) (d := d) (K := K)
      (U := fun l => bettiCase (atCentre X (Z (some r.top) c X))
        (Φ (some r.top) c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      d.gap fr orig (fun _ => ax.across ..) wide (fun l => cx c w (ph l))
      (rx b d K wide c w ph node lw x leaves)
    exact rs.congr fun j => by rw [top, same c w (ph j), edges.2 c]

end Evaluation

omit M [Arith M] [BandRules M] [AutWorld M] in
/-- Use diagonal notes for one centre. The active flag is still evaluated on the
original node, and the right-hand reset cancels for all labels simultaneously. -/
theorem NoteAt.centre_reads : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale},
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : NodeFrames S Ctr} {Z : CentreMatrix S Ctr} {d q m : ℕ},
      q ≤ m → centreCosts pk Φ Z ν.Y ν.G ν.E m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (x : L → Scale.Sm (ixOf ν.J)),
      BettiNode ν.Y (pk c) →
      (∀ j, ∃ A, NoteAt pk (diagonalNode ν (Z c ν.Y)) (fun y => Φ y ν.Y ν.G ν.E)
        d q c w (ph j) (x j) A) →
      centreReads pk Φ Z (o.toRegisterModel.recast t width) o.meter K c w ph
        (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j))) ν.Y ν.G ν.E := by
  eventually M =>
  intro _ _ S Ctr Tag pk ν Φ Z d q m hm co a t β o width K lo warm wide c w L ph x h notes
  have reset (j : L) :
      (diagonalNode ν (Z c ν.Y)).Y.across (pk c) (ph j).turn (pk c) 0 =
        ν.Y.across (pk c) (ph j).turn (pk c) 0 :=
    diagonalAt_across ν.Y (Z c ν.Y) (pk c) (ph j).turn 0
  have reads := ‡NoteAt.reads_selected (ν := diagonalNode ν (Z c ν.Y))
    (pk := pk) (Φ := fun y => Φ y ν.Y ν.G ν.E) hm o width lo warm wide c w ph x notes
    (fun j => co c w (ph j)) (fun j => by rw [reset j]; exact h.across _ _)
  exact reads.congr fun j => congrArg (fun g => untwist g
    (o.meter.run K (bettiCase (atCentre ν.Y (Z c ν.Y)) (Φ c ν.Y ν.G ν.E (ph j).s)
      ν.E ⟨pk c, β, w, ph j⟩))) (reset j)

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
