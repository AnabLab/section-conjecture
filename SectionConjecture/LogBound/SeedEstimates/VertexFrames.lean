import SectionConjecture.LogBound.SeedEstimates.MeasuredSound

/-!
# Moving flags at individual vertices of the ordinary diagram

For #2721, doubt 3 of #3672. The analytic frame of a vertex comes
from its subtree (Addendum, "Disk conditions for a generated flag", (D4)–(D5)).
Two continuations at a displaced centre can come from different analytic families
even when their comparison, Laurent flag and gauge coincide at the reference.

The vertices are fixed with the ordinary tree, including the output of each unary step.
At a vertex only its own typed data are used to evaluate the local `NodeFrames`.
`Evaluation.SingleValued` spells out the extra compatibility needed to use a single
global assignment as in #3839. `vertexCircleReads` does not require it.

All tests refer to the same undisplaced pick `pk c` at a given centre. The conclusion
uses the same labels and song throughout that centre. Identification of the value at
the centre of the disk, and analytic saturation there, remain separate.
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

universe u v w z

variable {System : Type u}

/-- A new vertex at every operation. The ordered subtrees below a sum are disjoint. -/
abbrev vertexFI : OrdinaryTree System → FI :=
  OrdinaryTree.rec (motive := fun _ => FI) (fun _ _ => FI.of Unit)
    (fun _ _ i j => FI.of (Option (i.α ⊕ j.α)))
    (fun _ _ i => FI.of (Option i.α)) (fun _ _ i => FI.of (Option i.α))
    (fun _ _ i => FI.of (Option i.α))

/-- All positions of the ordinary diagram, including internal vertices and the root. -/
abbrev Vertex (T : OrdinaryTree System) := T.vertexFI.α

/-- The address of the output of this tree. -/
def top : (T : OrdinaryTree System) → T.Vertex
  | .fuel _ _ => ()
  | .plus _ _ | .map _ _ | .comap _ _ | .reframe _ _ => none

/-- The address of each existing fuel occurrence. A unary operation changes the address
even though it leaves the set of fuel codes unchanged. -/
def leafVertex : (T : OrdinaryTree System) → T.Code → T.Vertex
  | .fuel _ _ => fun _ => ()
  | .plus r s => Sum.elim (some ∘ Sum.inl ∘ r.leafVertex) (some ∘ Sum.inr ∘ s.leafVertex)
  | .map r _ | .comap _ r | .reframe _ r => some ∘ r.leafVertex

section Stage

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
  {T : OrdinaryTree System} {Ctr : Type z}

/-- Each occurrence has its own function. The value used at a vertex of index type `I`
can be supplied by a single family `Ctr → ★ℂ → ModuleFlag (★ℂ) I`. -/
abbrev VertexFrames (T : OrdinaryTree System) (S : Transport.Scale) (Ctr : Type z) :=
  T.Vertex → NodeFrames S Ctr

/-- Use a prescribed analytic family on the index type of one vertex. The extension to
other types is unused since the vertex is queried only at its own data. -/
def atIndex {I : Type} (A : Ctr → ★ℂ → ModuleFlag (★ℂ) I) : NodeFrames S Ctr := by
  classical
  intro c J _ _ _ _ _ t
  exact if h : I = J then (congrArg (ModuleFlag (★ℂ)) h).mp (A c t) else fun _ => ⊥

/-- Restriction for the labelled leaf interface, separately for every fuel code. -/
abbrev leafFlags (T : OrdinaryTree System) (Φ : T.VertexFrames S Ctr)
    (node : T.Code → FuelNode S T.Code) (i : T.Code) (c : Ctr) :
    ★ℂ → ModuleFlag (★ℂ) (node i).J :=
  Φ (T.leafVertex i) c (node i).Y (node i).G (node i).E

namespace Evaluation

variable [Tangent.Current] {realizes : Realizes S System}
  {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
  {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- Test a predicate at the actual comparison, Laurent flag and gauge of each vertex. -/
def AtVertices (ev : Evaluation realizes T X F D) :
    (T.Vertex → ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J →
      ModuleFlag S.K⸨X⸩ J → (S.Pick → GL J (★ℝ)) → Prop) → Prop := by
  induction ev with
  | fuel ν _ _ _ => exact fun Q => Q () ν.Y ν.G ν.E
  | @plus _ _ _ _ _ _ _ _ _ _ X Y F G D E _ _ hr hs =>
    exact fun Q => Q none (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) ∧
      hr (fun v => Q (some (.inl v))) ∧ hs (fun v => Q (some (.inr v)))
  | @map _ _ _ _ _ _ _ _ _ _ _ Y f F _ E _ _ _ _ _ hr =>
    exact fun Q => Q none Y (F.map (castL f)) E ∧ hr (fun v => Q (some v))
  | @comap _ _ _ _ _ _ _ _ _ _ X _ f G D _ _ _ _ _ _ hr =>
    exact fun Q => Q none X (G.comap (castL f)) D ∧ hr (fun v => Q (some v))
  | @reframe _ _ _ _ _ _ _ X F D _ _ hr =>
    exact fun Q => Q none X F D ∧ hr (fun v => Q (some v))

/-- Precisely the extra compatibility for using a global function on typed node data.
Only agreement on the sampling circles is necessary. At the reference the common
disc view is a candidate for this function. -/
def SingleValued (ev : Evaluation realizes T X F D) (Φ : T.VertexFrames S Ctr) : Prop :=
  ∃ Ψ : NodeFrames S Ctr, ev.AtVertices fun v {_} _ _ Y G E =>
    ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ u : S.Phase β,
      Φ v c Y G E u.s = Ψ c Y G E u.s

/-- Per-vertex version of `FrameLaws`. A cost bound at a leaf or subquotient precedes
all choices of centre and phase. Sums inherit their costs from their children. At
a reframing the moving flag is unchanged on the circles and the frame index changes
as recorded in the evaluation, so the child cost and the hot anchor suffice. -/
def VertexLaws (pk : Ctr → S.Pick) (ev : Evaluation realizes T X F D) :
    T.VertexFrames S Ctr → Prop := by
  induction ev with
  | fuel ν _ _ _ => exact fun Φ => ∃ m, FramedCosts pk (Φ ()) ν.Y ν.G ν.E m
  | @plus r s _ _ _ _ _ _ _ _ X Y F G D E _ _ hr hs =>
    exact fun Φ =>
      hr (fun v => Φ (some (.inl v))) ∧ hs (fun v => Φ (some (.inr v))) ∧
      ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        Φ none c (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) u.s =
          (Φ (some (.inl r.top)) c X F D u.s).plus (Φ (some (.inr s.top)) c Y G E u.s)
  | @map r _ _ _ _ _ _ _ _ _ X Y f F D E _ _ _ _ _ hr =>
    exact fun Φ => hr (fun v => Φ (some v)) ∧
      (∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitEpi (Poly (S.puff β))
          (Φ (some r.top) c X F D u.s) (Φ none c Y (F.map (castL f)) E u.s)
          ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ)))) ∧
      ∃ m, FramedCosts pk (Φ none) Y (F.map (castL f)) E m
  | @comap r _ _ _ _ _ _ _ _ _ X Y f G D E _ _ _ _ _ hr =>
    exact fun Φ => hr (fun v => Φ (some v)) ∧
      (∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitMono (Poly (S.puff β))
          (Φ none c X (G.comap (castL f)) D u.s) (Φ (some r.top) c Y G E u.s)
          ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ)))) ∧
      ∃ m, FramedCosts pk (Φ none) X (G.comap (castL f)) D m
  | @reframe r _ _ _ _ _ _ X F D _ _ hr =>
    exact fun Φ => hr (fun v => Φ (some v)) ∧
      ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        Φ none c X F D u.s = Φ (some r.top) c X F D u.s

omit [Tangent.Current] [FrameIx I] in
private theorem vertex_sum {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {E : S.Pick → GL J (★ℝ)}
    (a : X.Sound (fun _ => True) (Poly S.k) Limited)
    (b : Y.Sound (fun _ => True) (Poly S.k) Limited) (q : S.Visitor)
    (A : ModuleFlag (★ℂ) I) (B : ModuleFlag (★ℂ) J) :
    bettiCase (X.sum Y) (A.plus B) (fun t => glSum (D t, E t)) q =
      (bettiCase X A D q).sum (bettiCase Y B E q) := by
  obtain ⟨_, s⟩ := a.casts
  obtain ⟨_, r⟩ := b.casts
  simp only [bettiCase, Case.sum, ComparisonFamily.sum, glSum_val, (s _).read_sum (r _)]
  have eq : @ModuleFlag.plus (★ℂ) _ I J = pairTape := rfl
  erw [eq]
  rw [push_pair, push_pair]

/-- A prescribed bound in the actual frame at every vertex. -/
def VertexCosts (pk : Ctr → S.Pick) (ev : Evaluation realizes T X F D)
    (Φ : T.VertexFrames S Ctr) (m : ℕ) : Prop :=
  ev.AtVertices fun v {_} _ _ Y G E => FramedCosts pk (Φ v) Y G E m

/-- The finite maximum incurs no new cost at a sum or a change of frame. -/
theorem vertex_costs (ev : Evaluation realizes T X F D) [Giant S.k]
    (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (laws : ev.VertexLaws pk Φ) :
    ∃ P : ℕ, ∀ m, P ≤ m → FramedCosts pk (Φ T.top) X F D m ∧ ev.VertexCosts pk Φ m := by
  induction ev with
  | fuel ν _ _ _ =>
    obtain ⟨P, co⟩ := laws
    refine ⟨P, fun m hm => ?_⟩
    have c : FramedCosts pk (Φ ()) ν.Y ν.G ν.E m := fun c _ w u => (co c w u).mono hm
    exact ⟨c, c⟩
  | @plus r s i _ _ _ j _ _ _ X Y F G D E g g' ih ih' =>
    obtain ⟨P, hr⟩ := ih (fun v => Φ (some (.inl v))) laws.1
    obtain ⟨Q, ht⟩ := ih' (fun v => Φ (some (.inr v))) laws.2.1
    refine ⟨max P Q, fun m hm => ?_⟩
    obtain ⟨cx, rx⟩ := hr m (le_trans (le_max_left ..) hm)
    obtain ⟨cy, ry⟩ := ht m (le_trans (le_max_right ..) hm)
    have co : FramedCosts pk (Φ none) (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) m := by
      intro c β w u
      rw [laws.2.2 c w u, vertex_sum g.betti_sound g'.betti_sound]
      exact (cx c w u).sum (cy c w u)
    exact ⟨co, co, rx, ry⟩
  | @map r _ _ _ _ _ _ _ _ _ X Y f F D E _ _ _ _ _ ih =>
    obtain ⟨P, hr⟩ := ih (fun v => Φ (some v)) laws.1
    obtain ⟨Q, co⟩ := laws.2.2
    refine ⟨max P Q, fun m hm => ?_⟩
    have cy : FramedCosts pk (Φ none) Y (F.map (castL f)) E m :=
      fun c _ w u => (co c w u).mono (le_trans (le_max_right ..) hm)
    exact ⟨cy, cy, (hr m (le_trans (le_max_left ..) hm)).2⟩
  | @comap r _ _ _ _ _ _ _ _ _ X Y f G D E _ _ _ _ _ ih =>
    obtain ⟨P, hr⟩ := ih (fun v => Φ (some v)) laws.1
    obtain ⟨Q, co⟩ := laws.2.2
    refine ⟨max P Q, fun m hm => ?_⟩
    have cx : FramedCosts pk (Φ none) X (G.comap (castL f)) D m :=
      fun c _ w u => (co c w u).mono (le_trans (le_max_right ..) hm)
    exact ⟨cx, cx, (hr m (le_trans (le_max_left ..) hm)).2⟩
  | @reframe r _ _ _ _ _ _ X F D _ _ ih =>
    obtain ⟨P, hr⟩ := ih (fun v => Φ (some v)) laws.1
    refine ⟨P, fun m hm => ?_⟩
    obtain ⟨cx, rx⟩ := hr m hm
    have co : FramedCosts pk (Φ none) X F D m := by
      intro c β w u
      rw [laws.2 c w u]
      exact cx c w u
    exact ⟨co, co, rx⟩

/-- Compile each subtree with its addresses in the full tree. The two children
of a sum inherit disjoint addresses and separate frame assignments. At a unary
step the source address is unchanged, while the output has its own frame.

The maximum is independent of the centre, the radius and the set of labels.
Each centre uses one reading on the common family of labels. -/
theorem vertex_reads_at (ev : Evaluation realizes T X F D) [Giant S.k]
    (sector : ∀ {β : ★ℝ} (u : S.Phase β), Holds (Poly S.k) u.sector)
    (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (laws : ev.VertexLaws pk Φ)
    {m : ℕ} (cost : ev.VertexCosts pk Φ m) :
    FramedCosts pk (Φ T.top) X F D m ∧
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
        (ph : L → S.Phase β) {Λ : Type v} (node : T.Code → Λ) (lw : Λ → Wire)
        (x : ∀ ν, L → (lw ν).Register a),
      (∀ i, let ν := ev.node i
        FramedReads pk (Φ (T.leafVertex i)) b d K c w ph (x (node i)) ν.Y ν.G ν.E) →
      FramedReads pk (Φ T.top) b d K c w ph
        (fun j => (T.compile node).src a t K lw (fun ν => x ν j)) X F D := by
  induction ev with
  | fuel ν _ _ _ =>
    refine ⟨cost, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaf
    exact leaf ()
  | @plus r s i _ _ _ j _ _ _ X Y F G D E g g' ih ih' =>
    obtain ⟨co, cr, cs⟩ := cost
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some (.inl v))) laws.1 cr
    obtain ⟨cy, ry⟩ := ih' (fun v => Φ (some (.inr v))) laws.2.1 cs
    have add := laws.2.2
    have ax := g.betti_sound
    have ay := g'.betti_sound
    refine ⟨co, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have rs := Reads.sum wide.1 (fun j => (cx c w (ph j)).good) (fun j => (cy c w (ph j)).good)
      (fun j => ax.across ..) (fun j => ay.across ..)
      (rx b d K wide c w ph (node ∘ Sum.inl) lw x (fun i => leaves (.inl i)))
      (ry b d K wide c w ph (node ∘ Sum.inr) lw x (fun i => leaves (.inr i)))
    exact rs.congr fun j => by
      rw [top, add c w (ph j), vertex_sum ax ay, ComparisonFamily.across_sum]
  | @map r n i _ _ _ j _ _ _ X Y f F D E g anchor hf hs dg ih =>
    obtain ⟨cy, child⟩ := cost
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some v)) laws.1 child
    have split := laws.2.1
    refine ⟨cy, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have nx := g.betti_node (pk c)
    have ny := (g.map anchor hf hs dg).betti_node (pk c)
    have e := bettiEdge_of_goodMap hf (pk c)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.onto (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase X (Φ (some r.top) c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase Y (Φ none c Y (F.map (castL f)) E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_onto_of_gap (q := ⟨pk c, β, w, ph l⟩) d.gap nx ny e
        ((hf.msurj _).mpr hs)
        (dg _) (sector _) (split c w (ph l))) (rx b d K wide c w ph node lw x leaves)
  | @comap r n i _ _ _ j _ _ _ X Y f G D E g anchor hf hi dg ih =>
    obtain ⟨cx, child⟩ := cost
    obtain ⟨cy, ry⟩ := ih (fun v => Φ (some v)) laws.1 child
    have split := laws.2.1
    refine ⟨cx, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have ny := g.betti_node (pk c)
    have nx := (g.comap anchor hf hi dg).betti_node (pk c)
    have e := bettiEdge_of_goodMap hf (pk c)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.into (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase X (Φ none c X (G.comap (castL f)) D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase Y (Φ (some r.top) c Y G E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_into_of_gap (q := ⟨pk c, β, w, ph l⟩) d.gap nx ny e
        ((hf.minj _).mpr hi)
        (dg _) (sector _) (split c w (ph l))) (ry b d K wide c w ph node lw x leaves)
  | @reframe r n i _ _ orig fr X F D g anchor ih =>
    obtain ⟨co, child⟩ := cost
    obtain ⟨cx, rx⟩ := ih (fun v => Φ (some v)) laws.1 child
    have same := laws.2
    refine ⟨co, ?_⟩
    intro a t β v N b d K wide c w L ph Λ node lw x leaves
    have ax := (by let _ := orig; exact g.betti_sound :
      X.Sound (fun _ => True) (Poly S.k) Limited)
    simp only [compile, SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    have rs := Reads.reframe_of_gap (b := b) (d := d) (K := K)
      (U := fun l => bettiCase X (Φ (some r.top) c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      d.gap fr orig (fun _ => ax.across ..) wide (fun l => cx c w (ph l))
      (rx b d K wide c w ph node lw x leaves)
    exact rs.congr fun j => by rw [top, same c w (ph j)]

private theorem vertex_reads (ev : Evaluation realizes T X F D) [Giant S.k]
    (sector : ∀ {β : ★ℝ} (u : S.Phase β), Holds (Poly S.k) u.sector)
    (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (laws : ev.VertexLaws pk Φ) :
    ∃ P : ℕ, ∀ m, P ≤ m → FramedCosts pk (Φ T.top) X F D m ∧
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
        (ph : L → S.Phase β) {Λ : Type v} (node : T.Code → Λ) (lw : Λ → Wire)
        (x : ∀ ν, L → (lw ν).Register a),
      (∀ i, let ν := ev.node i
        FramedReads pk (Φ (T.leafVertex i)) b d K c w ph (x (node i)) ν.Y ν.G ν.E) →
      FramedReads pk (Φ T.top) b d K c w ph
        (fun j => (T.compile node).src a t K lw (fun ν => x ν j)) X F D := by
  obtain ⟨P, co⟩ := ev.vertex_costs pk Φ laws
  exact ⟨P, fun m hm => ev.vertex_reads_at sector pk Φ laws (co m hm).2⟩

/-- The threshold is fixed before specifying the page data or the preimage band.
For each occurrence use the actual node of the evaluation, even when two
occurrences have the same system. -/
theorem reads_at_nodes (ev : Evaluation realizes T X F D) [Giant S.k]
    (sector : ∀ {β : ★ℝ} (u : S.Phase β), Holds (Poly S.k) u.sector)
    (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (laws : ev.VertexLaws pk Φ) :
    ∃ P : ℕ, ∀ m, P ≤ m → FramedCosts pk (Φ T.top) X F D m ∧
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
        (ph : L → S.Phase β) (lw : FuelNode S T.Code → Wire)
        (x : ∀ ν, L → (lw ν).Register a),
      (∀ i, let ν := ev.node i
        FramedReads pk (Φ (T.leafVertex i)) b d K c w ph (x ν) ν.Y ν.G ν.E) →
      FramedReads pk (Φ T.top) b d K c w ph
        (fun j => (T.recipe.map ev.node).src a t K lw (fun ν => x ν j)) X F D := by
  obtain ⟨Q, hQ⟩ := ev.vertex_reads sector pk Φ laws
  refine ⟨Q, fun m hm => ⟨(hQ m hm).1, ?_⟩⟩
  intro a t β v N b d K wide c w L ph lw x leaves
  have hr := (hQ m hm).2 b d K wide c w ph ev.node lw x leaves
  rw [← T.recipe_map] at hr
  exact hr

end Evaluation

variable {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type} {P : Type w} [Core.Fits.{w}]

/-- The same page and song as `FramedTransfer`, with separate functions at the root and
each leaf. For a constant assignment this specializes definitionally to `FramedTransfer`.
At the leaves, the costs and readings of the labelled interface with
`T.leafFlags Φ node` use precisely the same cases and the same reset. -/
def VertexTransfer (T : OrdinaryTree System) (band : P → Region)
    {sh : T.Code → BlockShape} {A : T.Code → P → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (A i π)) (node : T.Code → FuelNode S T.Code)
    (pk : Ctr → S.Pick) (rootFrame : NodeFrames S Ctr) (leafFrame : T.Code → NodeFrames S Ctr)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) : Prop :=
  ∃ Q : ℕ, ∀ m, Q ≤ m → FramedCosts pk rootFrame X F D m ∧
    ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice)
      {π : ★ P} {K : Band}, t.lo = 0 → K = ☆(band π) → Wide S.k (N m) K →
    ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
      (ph : L → S.Phase β) (song : L → ★(BlockStates Ib Rb a))
      (lw : FuelNode S T.Code → Wire)
      (ls : ∀ ν, ★(BlockStates Ib Rb a) → (lw ν).Register a),
    (T.recipe.All fun i => Emits (p i) π t.width (ls (node i))) →
    (T.recipe.All fun i => let ν := node i
      FramedReads pk (leafFrame i) b d K c w ph (fun j => ls ν (song j)) ν.Y ν.G ν.E) →
    let σ := T.recipe.shape sh
    let B := (T.recipe.map node).wire K lw
    ∃ (Kr : ★(σ.J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (Kr j)))
      (e : ★((∀ j, panel (σ.W j) (Kr j)) ≃+ B.X)),
      IsPage (fun π => T.recipe.page (band π) fun i => p i π) π v e ∧
      FramedReads pk rootFrame b d K c w ph (fun j => inputs v e t.width (song j)) X F D

end Stage

/-- Circle assembly for independent analytic continuations at each vertex.
Fix the actual tree, band and page families before the world. At the stage supply the
evaluation, the reference picks, and the per-vertex tests for the actual centres.
One cost bound then applies at every centre, with one reading over its entire label set. -/
theorem vertexCircleReads_of_sector [Tangent.Current] {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {P : Type w} [Core.Fits.{w}] (T : OrdinaryTree System) (band : P → Region)
    {sh : T.Code → BlockShape} {A : T.Code → P → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (A i π)) :
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} [Giant S.k],
    (∀ {β} (u : S.Phase β), Holds (Poly S.k) u.sector) →
    ∀ {Ctr : Type z} (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr)
      {realizes : Realizes S System} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
      (ev : Evaluation realizes T X F D), ev.VertexLaws pk Φ →
    T.VertexTransfer band p ev.node pk (Φ T.top) (fun i => Φ (T.leafVertex i)) X F D := by
  eventually M =>
  intro _ _ S _ sector Ctr pk Φ realizes I _ _ _ X F D ev laws
  obtain ⟨Q, hQ⟩ := ev.reads_at_nodes sector pk Φ laws
  refine ⟨Q, fun m hm => ?_⟩
  obtain ⟨cost, read⟩ := hQ m hm
  refine ⟨cost, ?_⟩
  intro a t β v N b d π K lo hK wide c w L ph song lw ls emits leaves
  have src := ‡(T.recipe.src_emits band p) lo rfl hK ev.node lw ls emits
  have hr := read b d K wide c w ph lw (fun ν j => ls ν (song j))
    ((T.recipe_all_iff _).mp leaves)
  exact src.reads (song := song) hr

/-- At good scales the sector bound is automatic. -/
theorem vertexCircleReads [Tangent.Current] {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {P : Type w} [Core.Fits.{w}] (T : OrdinaryTree System) (band : P → Region)
    {sh : T.Code → BlockShape} {A : T.Code → P → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (A i π)) :
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ {Ctr : Type z} (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr)
      {realizes : Realizes S System} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
      (ev : Evaluation realizes T X F D), ev.VertexLaws pk Φ →
    T.VertexTransfer band p ev.node pk (Φ T.top) (fun i => Φ (T.leafVertex i)) X F D := by
  eventually M =>
  intro _ _ S h Ctr pk Φ realizes I _ _ _ X F D ev laws
  have := h.giant
  exact ‡(T.vertexCircleReads_of_sector band p)
    (fun u => (‡Scale.Phase.normal h u).cost.relax .costPoly) pk Φ ev laws

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
