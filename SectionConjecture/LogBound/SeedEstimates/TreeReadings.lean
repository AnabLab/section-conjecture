import SectionConjecture.LogBound.SeedEstimates.SpecializationNode
import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.CommonStep
import SectionConjecture.LogBound.SeedEstimates.CircleLocal

/-!
# Doubt 3: the circle readings over the generation tree

Part of #2721 and of doubt 3 in #3672. The node steps of `SpecializationNode` (`Reads.sum`,
`Reads.map_node`, `Reads.comap_node`) assembled by induction on an arbitrary `LReal` derivation,
as OAI's `liftSamples`: readings at the leaves in, readings at the root out. The cost bound
depends only on the derivation and is chosen before the grid, the band, the centre (pick), the
disk and the phases (angle and turn).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}

/-- The measured cases of a node have one cost bound for all visitors and pools (as
`CircleSeed.budget`, from the horizontal data alone). -/
theorem sectorCase_costs (h : S.Good) {I : Type} [Fintype I] [DecidableEq I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (a : S.HorizontalData X F D) :
    ∃ P : ℕ, ∀ q l, (sectorCase X F D h q l).Costs S.k P := by
  obtain ⟨n, gauge⟩ := a.admissible
  obtain ⟨m, active⟩ := fits_of_good a.good
  obtain ⟨r, dormant⟩ := a.sound.casts
  let P := max n (max m r)
  have hn : n ≤ P := by unfold P; omega
  refine ⟨P, fun q l => ?_⟩
  have u := SmallDisc.view_fits l (a.reel ..) active (q.wet h)
  exact ⟨((u.mono (by unfold P; omega)).push (Units.isUnit _)).push (Units.isUnit _),
    ((dormant _).fits.mono (by unfold P; omega)).push (Units.isUnit _),
    (gauge _).relax (.cost (Nat.cast_le.mpr hn))⟩

omit [AutWorld M] in
/-- **Change of framing.** Readings for one framing of the index give readings for any other
framing, with the hot register added (`Reads.into` along the identity, as OAI's
`Heard.audible`). -/
theorem Reads.reframe (h : S.Good) {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a' t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    (w : β ∈ Set.Icc S.b₀ S.b₁) {I : Type} [Fintype I] [DecidableEq I] (fr orig : FrameIx I)
    {U : S.Phase β → Case I} {G : S.Phase β → GL I (★ℚ_[2])} (lim : ∀ u, Both Limited (G u))
    (wide : Wide S.k (N m) K) (cost : ∀ u, (U u).Costs S.k m) {B : Wire}
    {y : S.Phase β → B.Register a'}
    (r : Reads b y (fun u => untwist (G u) (d.run K (U u)))) :
    letI := fr
    ∃ (B' : Wire) (z : S.Phase β → B'.Register a'),
      Reads b z (fun u => untwist (G u) (d.run K (U u))) := by
  have gap : Gap S.k (swell S.k β) := h.dust_gap.trans (h.puff_gap w)
  refine ⟨_, _, @Reads.into _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I I _ _ fr _ _ orig U U G G
    (fun _ => 1) 1 wide cost cost lim lim ?_ ?_ ?_ r⟩
  · rw [show (1 : Matrix I I (★ℚ_[2])) = (1 : Matrix I I ℚ).map (Rat.castHom _) from
      (Matrix.map_one _ (map_zero _) (map_one _)).symm]
    exact max_rat _
  · intro u
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact Matrix.one_mul _
  · have := h.giant
    intro u
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    simpa only [one_smul] using (Case.nat_one (U u) gap (n := 1) one_ne_zero).1

/-- The measured cases of a direct sum are the sums of the measured cases (the Laurent views
add on the circle, `Loop.Probe.view_plus`; the quiescent flags add, `Casts.read_sum`). -/
theorem sectorCase_sum (h : S.Good) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {X : ComparisonFamily S.diagram I} {Y : ComparisonFamily S.diagram J}
    {F : ModuleFlag S.K⸨X⸩ I} {G : ModuleFlag S.K⸨X⸩ J} {D : S.Pick → GL I (★ℝ)}
    {E : S.Pick → GL J (★ℝ)} (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E)
    (q : S.Visitor) (l : S.Pool q.p) :
    sectorCase (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) h q l =
      (sectorCase X F D h q l).sum (sectorCase Y G E h q l) := by
  obtain ⟨_, s⟩ := a.sound.casts
  obtain ⟨_, r⟩ := b.sound.casts
  have hv : l.view (F.plus G) (q.wet h) = (l.view F (q.wet h)).plus (l.view G (q.wet h)) := by
    simp only [SmallDisc.view_ne _ _ _ q.phase.nonzero]
    exact Loop.Probe.view_plus _ (a.reel ..) (b.reel ..)
  simp only [sectorCase, Transport.Scale.focusHead, hv, Case.sum, ComparisonFamily.sum,
    glSum_val, (s _).read_sum (r _)]
  have eq : @ModuleFlag.plus (★ℂ) _ I J = pairTape := rfl
  erw [eq]
  rw [push_pair, push_pair, push_pair]

/-- The circle readings of a node for one grid, band, pick, pool and radius: for every framing
of the node, some sources read its measured cases at all phases of the circle, untwisted by the
dyadic move reset at the pick. -/
abbrev CircleReads (h : S.Good) {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    (b : RegisterModel (sLog S.k) a' t) (d : Measure S.k β v N b.toValuedLattice) (K : Band)
    {p : S.Pick} (l : S.Pool p) (w : β ∈ Set.Icc S.b₀ S.b₁)
    {I : Type} [Fintype I] [DecidableEq I] (X : ComparisonFamily S.diagram I)
    (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) : Prop :=
  ∀ [FrameIx I], ∃ (B : Wire) (x : S.Phase β → B.Register a'),
    Reads b x (fun u => untwist (X.across p u.turn p 0)
      (d.run K (sectorCase X F D h ⟨p, β, w, u⟩ l)))

/-- **The circle readings over the generation tree.** For any derivation of a Laurent node there
is a cost bound `P`, depending only on the derivation, such that for every `m ≥ P`, every grid
`b`, `d` and band `K` wide for `m`, every pick `p` (the centre), pool `l` and radius `w`: if every
leaf of the tree has its circle readings, then so has the root. The phases (angle and turn) are
quantified inside `Reads`, after everything else. At a still root, `Reads.still_node` turns the
result into the input of `local_circle` with `g = 1`. -/
theorem circleReads_of_LReal [Tangent.Current] (h : S.Good)
    (normal : ∀ {β : ★ℝ} (u : S.Phase β), u.Normal)
    {I : Type} [Fintype I] [DecidableEq I] {X : ComparisonFamily S.diagram I}
    {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)} (gen : (mill S).LReal X F D) :
    ∃ P : ℕ, ∀ m, P ≤ m → ∀ {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a' t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ {p : S.Pick} (l : S.Pool p) (w : β ∈ Set.Icc S.b₀ S.b₁),
      (∀ {J : Type} [Fintype J] [DecidableEq J] {Y : ComparisonFamily S.diagram J}
        {G : ModuleFlag S.K⸨X⸩ J} {E : S.Pick → GL J (★ℝ)},
        (mill S).ThermalInput Y G E → CircleReads h b d K l w Y G E) →
      CircleReads h b d K l w X F D := by
  induction gen with
  | fuel hin =>
    refine ⟨0, ?_⟩
    intro m _ a' t β v N b d K wide p l w leaves
    exact leaves hin
  | @plus i _ _ j _ _ X Y F G D E g g' ihX ihY =>
    obtain ⟨PX, hX⟩ := ihX
    obtain ⟨PY, hY⟩ := ihY
    have aX := h.coat g
    have aY := h.coat g'
    have aS := h.coat (.plus g g')
    obtain ⟨QX, cX⟩ := sectorCase_costs h aX
    obtain ⟨QY, cY⟩ := sectorCase_costs h aY
    obtain ⟨QS, cS⟩ := sectorCase_costs h aS
    refine ⟨max (max PX PY) (max (max QX QY) QS), ?_⟩
    intro m hm a' t β v N b d K wide p l w leaves
    let _ : FrameIx i := InductionData.frameIx i
    let _ : FrameIx j := InductionData.frameIx j
    obtain ⟨B, x, rX⟩ := hX m (by omega) b d K wide l w leaves
    obtain ⟨C, y, rY⟩ := hY m (by omega) b d K wide l w leaves
    have rS := Reads.sum wide.1 (fun u => ⟨_, cX ⟨p, β, w, u⟩ l⟩)
      (fun u => ⟨_, cY ⟨p, β, w, u⟩ l⟩) (fun u => aX.sound.across ..)
      (fun u => aY.sound.across ..) rX rY
    have rS' : Reads b _ (fun u => untwist ((X.sum Y).across p u.turn p 0)
        (d.run K (sectorCase (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) h
          ⟨p, β, w, u⟩ l))) := rS.congr fun u => by
      rw [sectorCase_sum h aX aY, ComparisonFamily.across_sum]
    let orig : FrameIx (i ⊕ j) := inferInstance
    intro fr
    exact Reads.reframe (b := b) (d := d) (K := K)
      (U := fun u => sectorCase (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) h ⟨p, β, w, u⟩ l)
      (G := fun u => (X.sum Y).across p u.turn p 0) h w fr orig
      (fun u => aS.sound.across ..) wide (fun u => (cS ⟨p, β, w, u⟩ l).mono (by omega)) rS'
  | @map i _ _ j _ _ X Y f F D E g hf hs dg ih =>
    obtain ⟨P, hP⟩ := ih
    have aX := h.coat g
    have aY := aX.map h hf hs dg
    obtain ⟨QX, cX⟩ := sectorCase_costs h aX
    obtain ⟨QY, cY⟩ := sectorCase_costs h aY
    refine ⟨max P (max QX QY), ?_⟩
    intro m hm a' t β v N b d K wide p l w leaves fr
    let _ : FrameIx i := InductionData.frameIx i
    obtain ⟨B, x, r⟩ := hP m (by omega) b d K wide l w leaves
    exact ⟨_, _, Reads.map_node (b := b) (d := d) (K := K) (x := x) h aX hf hs dg l w
      (fun u => normal u) wide
      (fun u => (cX ⟨p, β, w, u⟩ l).mono (by omega))
      (fun u => (cY ⟨p, β, w, u⟩ l).mono (by omega)) r⟩
  | @comap i _ _ j _ _ X Y f G D E g hf hi dg ih =>
    obtain ⟨P, hP⟩ := ih
    have aY := h.coat g
    have aX := aY.comap h hf hi dg
    obtain ⟨QX, cX⟩ := sectorCase_costs h aX
    obtain ⟨QY, cY⟩ := sectorCase_costs h aY
    refine ⟨max P (max QX QY), ?_⟩
    intro m hm a' t β v N b d K wide p l w leaves fr
    let _ : FrameIx j := InductionData.frameIx j
    obtain ⟨B, y, r⟩ := hP m (by omega) b d K wide l w leaves
    exact ⟨_, _, Reads.comap_node (b := b) (d := d) (K := K) (y := y) h aY hf hi dg l w
      (fun u => normal u) wide
      (fun u => (cX ⟨p, β, w, u⟩ l).mono (by omega))
      (fun u => (cY ⟨p, β, w, u⟩ l).mono (by omega)) r⟩


/-! ### Explicit sources and frames (statement; oai-miner #389061, #389887, #390997, #391023)

The result above keeps only `∃ B x`, which erases the source construction. Below, the sources
are a **recipe** fixed before the grid, the band, the centre and the phases: the leaf pages
joined by `pack` at sums, with the cold anchor at a quotient and the hot anchor at a pullback or a
change of framing. The node flags are an arbitrary **frame assignment** in Betti coordinates
(analytic frames at displaced centres), split on the sampling circles by the rational Betti
matrices of the edges; `sectorCase` is the case of the small disc views (Scale picks). -/

open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped Alphabet

/-- **Source recipes.** The source expression of the circle readings at a node of a generation
tree, as finite data: the leaf pages, joined at the sum nodes, with the cold anchor on the wire
`K.wire ☆n` of an ordinary finite index `n` added at a quotient and the hot anchor added at a
pullback or a change of framing. -/
inductive SourceRecipe (Leaf : Type) : Type 1
  | leaf (ℓ : Leaf)
  | plus (r s : SourceRecipe Leaf)
  | cold (r : SourceRecipe Leaf) (n : FI)
  | hot (n : FI) (r : SourceRecipe Leaf)

namespace SourceRecipe

variable {Leaf : Type}

/-- The wire of the sources of a recipe on the band `K`, given the wires of the leaf pages. -/
def wire (K : Band) (lw : Leaf → Wire) : SourceRecipe Leaf → Wire
  | leaf ℓ => lw ℓ
  | plus r s => (r.wire K lw).prod (s.wire K lw)
  | cold r n => (r.wire K lw).prod (K.wire ☆n)
  | hot n r => (K.wire ☆n).prod (r.wire K lw)

/-- The sources of a recipe on the band `K`, given the sources `ls` of the leaf pages: `pack` at
the sum nodes, `cold`/`hot` anchors at the quotients, pullbacks and changes of framing. -/
def src (a' : ★ Arena) (t : Temp) (K : Band) (lw : Leaf → Wire)
    (ls : ∀ ℓ, (lw ℓ).Register a') : (r : SourceRecipe Leaf) → (r.wire K lw).Register a'
  | leaf ℓ => ls ℓ
  | plus r s => (r.src a' t K lw ls).pack (s.src a' t K lw ls)
  | cold r n => (r.src a' t K lw ls).pack (Wire.Register.cold a' t (K.wire ☆n))
  | hot n r => (Wire.Register.hot a' t (K.wire ☆n)).pack (r.src a' t K lw ls)

/-- Every leaf of the recipe satisfies `Q`. -/
def All (Q : Leaf → Prop) : SourceRecipe Leaf → Prop
  | leaf ℓ => Q ℓ
  | plus r s => r.All Q ∧ s.All Q
  | cold r _ => r.All Q
  | hot _ r => r.All Q

end SourceRecipe

/-- **The leaf-to-page rule**, fixed before any recipe: the page of a node (used at genuine fuel
only). -/
abbrev PageRule (S : Transport.Scale) (Leaf : Type) : Type 1 :=
  ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J →
    ModuleFlag S.K⸨X⸩ J → (S.Pick → GL J (★ℝ)) → Leaf

/-- **Certificate**: every leaf requested by the recipe is the page of a genuine fuel node. -/
def SourceRecipe.Genuine [Tangent.Current] {Leaf : Type} (page : PageRule S Leaf)
    (r : SourceRecipe Leaf) : Prop :=
  r.All fun ℓ => ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (Y : ComparisonFamily S.diagram J) (G : ModuleFlag S.K⸨X⸩ J) (E : S.Pick → GL J (★ℝ)),
    (mill S).ThermalInput Y G E ∧ page Y G E = ℓ

/-- **A frame assignment**: for every centre `c` (at the pick `pk c`, given separately) and every
node, a moving flag in Betti coordinates, as a function of the disk parameter. -/
abbrev NodeFrames (S : Transport.Scale) (Ctr : Type) : Type 1 :=
  Ctr → ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J →
    ModuleFlag S.K⸨X⸩ J → (S.Pick → GL J (★ℝ)) → ★ℂ → ModuleFlag (★ℂ) J

/-- **A framed generation tree.** The rules of `LReal`, where in addition every node has a cost
bound for its Betti cases, uniform in the centre and the visitor, the frame of a sum is the sum
of the frames, and along every quotient (pullback) the frames split onto (into) each other by the
rational Betti matrix of the edge at the points of the sampling circles. Nothing is required at
the centre. The splittings are those consumed by `Reads.betti_map_node`/`betti_comap_node`. -/
inductive FramedReal [Tangent.Current] {Ctr : Type} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr) :
    {i : Type} → [Fintype i] → [DecidableEq i] → ComparisonFamily S.diagram i →
      ModuleFlag S.K⸨X⸩ i → (S.Pick → GL i (★ℝ)) → Prop
  | fuel {i : Type} [Fintype i] [DecidableEq i] {X : ComparisonFamily S.diagram i}
      {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)} (h : (mill S).ThermalInput X F D)
      (cost : ∃ P : ℕ, ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
        (bettiCase X (Φ c X F D u.s) D ⟨pk c, β, w, u⟩).Costs S.k P) :
      FramedReal pk Φ X F D
  | plus {i : Type} [Fintype i] [DecidableEq i] {j : Type} [Fintype j] [DecidableEq j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
      {F : ModuleFlag S.K⸨X⸩ i} {G : ModuleFlag S.K⸨X⸩ j}
      {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ X F D) (h' : FramedReal pk Φ Y G E)
      (sum : ∀ (c : Ctr) (z : ★ℂ), Φ c (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) z =
        (Φ c X F D z).plus (Φ c Y G E z)) :
      FramedReal pk Φ (X.sum Y) (F.plus G) (fun t => glSum (D t, E t))
  | map {i : Type} [Fintype i] [DecidableEq i] {j : Type} [Fintype j] [DecidableEq j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ X F D) (hf : X.GoodMap Y f) (hs : Function.Surjective f.mulVec)
      (dg : ∀ t, Descend S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ))))
      (split : ∀ (c : Ctr) {β : ★ℝ} (u : S.Phase β), SplitEpi (Poly (S.puff β))
        (Φ c X F D u.s) (Φ c Y (F.map (castL f)) E u.s)
        ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ))))
      (cost : ∃ P : ℕ, ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
        (bettiCase Y (Φ c Y (F.map (castL f)) E u.s) E ⟨pk c, β, w, u⟩).Costs S.k P) :
      FramedReal pk Φ Y (F.map (castL f)) E
  | comap {i : Type} [Fintype i] [DecidableEq i] {j : Type} [Fintype j] [DecidableEq j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {G : ModuleFlag S.K⸨X⸩ j} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ Y G E) (hf : X.GoodMap Y f) (hi : Function.Injective f.mulVec)
      (dg : ∀ t, Inherit S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ))))
      (split : ∀ (c : Ctr) {β : ★ℝ} (u : S.Phase β), SplitMono (Poly (S.puff β))
        (Φ c X (G.comap (castL f)) D u.s) (Φ c Y G E u.s)
        ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ))))
      (cost : ∃ P : ℕ, ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
        (bettiCase X (Φ c X (G.comap (castL f)) D u.s) D ⟨pk c, β, w, u⟩).Costs S.k P) :
      FramedReal pk Φ X (G.comap (castL f)) D

/-- **The circle readings over a framed generation tree, with explicit sources** (statement).

Order of choices: the frame assignment `Φ` (with its centres) and the leaf-to-page rule `page`
are given first; then the theorem produces the **recipe** `R` of the tree, with the certificate
that every leaf it requests is the page of a genuine fuel node, and then the cost bound `P`.
After that come the grid `b`, `d` and band `K` (wide for `m ≥ P`), the centre `c`, the radius `w`,
**one label set** `L` covering all markings and phases (`ph`, one `DropSpec` for all labels in
`Reads`), the **song** of each label (a parameter, not chosen by the theorem) and the evaluation
of the leaf pages on the installed band (`lw`, `ls`). If the leaf readings hold for that song at
every genuine fuel node, then the root readings hold with sources `R.src`.

The root framing is fixed before `R` (`local_circle` quantifies its blocks `v`, `e` universally,
so blocks depending on the framing are allowed) and is ordinary (`root`), as the frames
`InductionData.frameIx` of the internal nodes: the anchors then live on wires of finite rank.

**Scope.** The recipe depends on the tree (on `S` and the derivation). This gives no uniformity
across scales or installations: that needs a common tree or a replay result for a prescribed
recipe.

At a still root `Reads.betti_still_node` turns the conclusion into the Reads hypothesis of
`local_circle` (`g = 1`, `z j = (ph j).s`), and `SourceRecipe.src_eq_inputs` identifies the sources
with `inputs v e t.width (song j)`. The Scale case (`sectorCase`): `Ctr = Σ p, S.Pool p`,
`Φ ⟨p, l⟩ Y G E = push (Y.P p) (l.view G ·)` on the disc, with `FramedReal` from `LReal` and the
horizontal data (`sectorCase_sum`, `view_splitEpi`/`view_splitMono`, `sectorCase_costs`). -/
theorem circleReads_of_framed [Tangent.Current] (h : S.Good)
    (normal : ∀ {β : ★ℝ} (u : S.Phase β), u.Normal)
    {Ctr : Type} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr) {Leaf : Type} (page : PageRule S Leaf)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {X : ComparisonFamily S.diagram I}
    (root : ∃ r : FI, ixOf I = ☆r)
    {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)} (gen : FramedReal pk Φ X F D) :
    ∃ R : SourceRecipe Leaf, R.Genuine page ∧ ∃ P : ℕ, ∀ m, P ≤ m →
      ∀ {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a' t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        {Song : Type} (song : L → Song) (lw : Leaf → Wire) (ls : ∀ ℓ, Song → (lw ℓ).Register a'),
      (∀ {J : Type} [Fintype J] [DecidableEq J] [FrameIx J] {Y : ComparisonFamily S.diagram J}
          {G : ModuleFlag S.K⸨X⸩ J} {E : S.Pick → GL J (★ℝ)}, (mill S).ThermalInput Y G E →
        Reads b (fun j => ls (page Y G E) (song j))
          (fun j => untwist (Y.across (pk c) (ph j).turn (pk c) 0)
            (d.run K (bettiCase Y (Φ c Y G E (ph j).s) E ⟨pk c, β, w, ph j⟩)))) →
      Reads b (fun j => R.src a' t K lw (fun ℓ => ls ℓ (song j)))
        (fun j => untwist (X.across (pk c) (ph j).turn (pk c) 0)
          (d.run K (bettiCase X (Φ c X F D (ph j).s) D ⟨pk c, β, w, ph j⟩))) := by
  sorry

/-- **The cold anchor is an issued input** (statement). At temperature `t` with `t.lo = 0` and
`T = t.width` (as in `local_circle`), the cold register of the wire `K.wire ☆n` of an ordinary
finite index is `inputs v e T s` for a list of anchor blocks, uniformly in the song `s`
(`Feed.emit` puts the anchors at `0` and `T`). -/
theorem cold_eq_inputs {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type} {a' : ★ Arena}
    {t : Temp} {T : ★ℝ} (hlo : t.lo = 0) (hT : T = t.width) (K : Band) (n : FI) :
    let A : Wire := K.wire ☆n
    ∃ (J : Type) (_ : Finite J) (W : J → Type) (_ : ∀ j, Finite (W j))
      (Kr : ★(J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (Kr j)))
      (e : ★((∀ j, panel (W j) (Kr j)) ≃+ A.X)),
      ∀ s : ★(BlockStates Ib Rb a'), Wire.Register.cold a' t A = inputs v e T s := by
  sorry

/-- **The hot anchor is an issued input** (statement). As `cold_eq_inputs`, for the hot
register (at `t.hi`, which is `T` when `t.lo = 0` and `T = t.width`). -/
theorem hot_eq_inputs {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type} {a' : ★ Arena}
    {t : Temp} {T : ★ℝ} (hlo : t.lo = 0) (hT : T = t.width) (K : Band) (n : FI) :
    let A : Wire := K.wire ☆n
    ∃ (J : Type) (_ : Finite J) (W : J → Type) (_ : ∀ j, Finite (W j))
      (Kr : ★(J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (Kr j)))
      (e : ★((∀ j, panel (W j) (Kr j)) ≃+ A.X)),
      ∀ s : ★(BlockStates Ib Rb a'), Wire.Register.hot a' t A = inputs v e T s := by
  sorry

/-- **The root sources are issued inputs** (statement). If every leaf page is the issued input of
a block list in a fixed order (`inputs v e T s`, uniformly in the song `s`), then so are the
sources of every recipe at temperature `t` with `t.lo = 0` and `T = t.width`: one block list and
one order for the whole recipe, fixed before the song (by `SamplePages.pair_inputs` at the sums,
`cold_eq_inputs`/`hot_eq_inputs` for the anchors). -/
theorem SourceRecipe.src_eq_inputs {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {a' : ★ Arena} {t : Temp} {T : ★ℝ} (hlo : t.lo = 0) (hT : T = t.width) (K : Band)
    {Leaf : Type} (lw : Leaf → Wire) (ls : ∀ ℓ, ★(BlockStates Ib Rb a') → (lw ℓ).Register a')
    (leaves : ∀ ℓ, let A : Wire := lw ℓ
      ∃ (J : Type) (_ : Finite J) (W : J → Type) (_ : ∀ j, Finite (W j))
      (Kr : ★(J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (Kr j)))
      (e : ★((∀ j, panel (W j) (Kr j)) ≃+ A.X)), ∀ s, ls ℓ s = inputs v e T s)
    (R : SourceRecipe Leaf) :
    let A : Wire := R.wire K lw
    ∃ (J : Type) (_ : Finite J) (W : J → Type) (_ : ∀ j, Finite (W j))
      (Kr : ★(J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (Kr j)))
      (e : ★((∀ j, panel (W j) (Kr j)) ≃+ A.X)),
      ∀ s, (R.src a' t K lw (fun ℓ => ls ℓ s) : A.Register a') = inputs v e T s := by
  sorry

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
