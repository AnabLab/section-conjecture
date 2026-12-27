import SectionConjecture.LogBound.SeedEstimates.SpecializationNode
import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.CommonStep
import SectionConjecture.LogBound.SeedEstimates.SourceRecipe

/-!
# Doubt 3: the circle readings over the generation tree

Part of #2721 and of doubt 3 in #3672. The node steps of `SpecializationNode` (`Reads.sum`,
`Reads.map_node`, `Reads.comap_node`) assembled by induction on an arbitrary `LReal` derivation,
as OAI's `liftSamples`: readings at the leaves in, readings at the root out. The cost bound
depends only on the derivation and is chosen before the grid, the band, the centre (pick), the
disk and the phases (angle and turn).

`circleReads_of_framed` keeps the sources. The recipe, including the anchor indices, the
ordinary leaf pages and the root index are fixed before the world. The generation derivation
and the Betti frames at the actual centres are supplied in the world. The conclusion uses the
issued inputs of the resulting page in its prescribed order, with one reading for all labels.
This is the assembly for the register just before specialization (trperiod, lines 1145–1155,
and trmark, lines 7–18 and 49–58). Producing the compatible derivation is a separate step.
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
/-- Change the framing by the identity test and add the hot register. -/
theorem Reads.reframe_of_gap [Giant S.k] {I : Type} [Fintype I] [DecidableEq I]
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    (gap : Gap S.k (swell S.k β)) (fr orig : FrameIx I)
    {L : Type} {U : L → Case I} {G : L → GL I (★ℚ_[2])} (lim : ∀ u, Both Limited (G u))
    (wide : Wide S.k (N m) K) (cost : ∀ u, (U u).Costs S.k m) {B : Wire}
    {y : L → B.Register a}
    (r : Reads b y (fun u => untwist (G u) (d.run K (U u)))) :
    letI := fr
    Reads b (fun u => (hot a t (K.line I)).pack (y u))
      (fun u => untwist (G u) (d.run K (U u))) := by
  refine @Reads.into _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I I _ _ fr _ _ orig U U G G
    (fun _ => 1) 1 wide cost cost lim lim ?_ ?_ ?_ r
  · rw [show (1 : Matrix I I (★ℚ_[2])) = (1 : Matrix I I ℚ).map (Rat.castHom _) from
      (Matrix.map_one _ (map_zero _) (map_one _)).symm]
    exact max_rat _
  · intro u
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact Matrix.one_mul _
  · intro u
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    simpa only [one_smul] using (Case.nat_one (U u) gap (n := 1) one_ne_zero).1

omit [AutWorld M] in
/-- **Change of framing.** Readings for one framing of the index give readings for any other
framing, with the hot register added (`Reads.into` along the identity, as OAI's
`Heard.audible`). -/
theorem Reads.reframe (h : S.Good) {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a' t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    (w : β ∈ Set.Icc S.b₀ S.b₁) {I : Type} [Fintype I] [DecidableEq I] (fr orig : FrameIx I)
    {L : Type} {U : L → Case I} {G : L → GL I (★ℚ_[2])} (lim : ∀ u, Both Limited (G u))
    (wide : Wide S.k (N m) K) (cost : ∀ u, (U u).Costs S.k m) {B : Wire}
    {y : L → B.Register a'}
    (r : Reads b y (fun u => untwist (G u) (d.run K (U u)))) :
    letI := fr
    Reads b (fun u => (hot a' t (K.line I)).pack (y u))
      (fun u => untwist (G u) (d.run K (U u))) := by
  have := h.giant
  exact Reads.reframe_of_gap (h.dust_gap.trans (h.puff_gap w)) fr orig lim wide cost r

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
    exact ⟨_, _, Reads.reframe (b := b) (d := d) (K := K)
      (U := fun u => sectorCase (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) h ⟨p, β, w, u⟩ l)
      (G := fun u => (X.sum Y).across p u.turn p 0) h w fr orig
      (fun u => aS.sound.across ..) wide (fun u => (cS ⟨p, β, w, u⟩ l).mono (by omega)) rS'⟩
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

/-! ### Framed derivations indexed by source recipes -/

open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped Alphabet

universe u v w z

/-- A fuel occurrence with its own tag and choice of coordinates. Two occurrences of the same
system can use different pages. The proof that this is genuine fuel is required at the leaf. -/
structure FuelNode (S : Transport.Scale) (Tag : Type u) where
  tag : Tag
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  [frame : FrameIx J]
  Y : ComparisonFamily S.diagram J
  G : ModuleFlag S.K⸨X⸩ J
  E : S.Pick → GL J (★ℝ)

attribute [instance] FuelNode.fin FuelNode.dec FuelNode.frame

/-- A genuine fuel occurrence in the internal diagram. -/
def FuelNode.Genuine [Tangent.Current] {Tag : Type u} (ν : FuelNode S Tag) : Prop :=
  (mill S).ThermalInput ν.Y ν.G ν.E

/-- Only the fuel occurrences requested by this recipe have to be genuine. -/
def SourceRecipe.Genuine [Tangent.Current] {Tag : Type u}
    (R : SourceRecipe (FuelNode S Tag)) : Prop :=
  R.All FuelNode.Genuine

/-- The moving flag in Betti coordinates at each centre and node. This assignment is coherent
by construction for repeated uses of the same node data. Supplying it requires that the chosen
analytic frames give the same flag there. The derivation uses its values only on the circles. -/
abbrev NodeFrames (S : Transport.Scale) (Ctr : Type z) : Type (max z 1) :=
  Ctr → ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J →
    ModuleFlag S.K⸨X⸩ J → (S.Pick → GL J (★ℝ)) → ★ℂ → ModuleFlag (★ℂ) J

/-- One bound for the costs at every installed centre and every sampling phase in the window. -/
def FramedCosts {Ctr : Type z} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    {I : Type} [Fintype I] [DecidableEq I] (X : ComparisonFamily S.diagram I)
    (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) (m : ℕ) : Prop :=
  ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
    (bettiCase X (Φ c X F D u.s) D ⟨pk c, β, w, u⟩).Costs S.k m

/-- A derivation of the Laurent node with the indicated source recipe. The frame of a sum is
the sum frame. Every quotient, pullback and change of framing records its actual anchor in the
recipe. The moving flags need only add or split on sampling circles in the window. In particular
these conditions do not make an assertion about the flags at the centre. -/
inductive FramedReal [Tangent.Current] {Ctr : Type z} {Tag : Type u} (pk : Ctr → S.Pick)
    (Φ : NodeFrames S Ctr) : SourceRecipe (FuelNode S Tag) →
    {i : Type} → [Fintype i] → [DecidableEq i] → [_frame : FrameIx i] →
    ComparisonFamily S.diagram i → ModuleFlag S.K⸨X⸩ i → (S.Pick → GL i (★ℝ)) → Prop
  | fuel (ν : FuelNode S Tag) (h : ν.Genuine) (cost : ∃ m, FramedCosts pk Φ ν.Y ν.G ν.E m) :
      FramedReal pk Φ (.leaf ν) ν.Y ν.G ν.E
  | plus {R T : SourceRecipe (FuelNode S Tag)}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
      {F : ModuleFlag S.K⸨X⸩ i} {G : ModuleFlag S.K⸨X⸩ j}
      {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ R X F D) (h' : FramedReal pk Φ T Y G E)
      (sum : ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        Φ c (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) u.s =
          (Φ c X F D u.s).plus (Φ c Y G E u.s)) :
      FramedReal pk Φ (.plus R T) (X.sum Y) (F.plus G) (fun t => glSum (D t, E t))
  | map {R : SourceRecipe (FuelNode S Tag)} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ R X F D) (anchor : ixOf j = ☆n)
      (hf : X.GoodMap Y f) (hs : Function.Surjective f.mulVec)
      (dg : ∀ t, Descend S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ))))
      (split : ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitEpi (Poly (S.puff β))
        (Φ c X F D u.s) (Φ c Y (F.map (castL f)) E u.s)
        ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ))))
      (cost : ∃ m, FramedCosts pk Φ Y (F.map (castL f)) E m) :
      FramedReal pk Φ (.cold R n) Y (F.map (castL f)) E
  | comap {R : SourceRecipe (FuelNode S Tag)} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {G : ModuleFlag S.K⸨X⸩ j} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (h : FramedReal pk Φ R Y G E) (anchor : ixOf i = ☆n)
      (hf : X.GoodMap Y f) (hi : Function.Injective f.mulVec)
      (dg : ∀ t, Inherit S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ))))
      (split : ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitMono (Poly (S.puff β))
        (Φ c X (G.comap (castL f)) D u.s) (Φ c Y G E u.s)
        ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ))))
      (cost : ∃ m, FramedCosts pk Φ X (G.comap (castL f)) D m) :
      FramedReal pk Φ (.hot n R) X (G.comap (castL f)) D
  | reframe {R : SourceRecipe (FuelNode S Tag)} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] {orig : FrameIx i} [FrameIx i]
      {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)}
      (h : FramedReal pk Φ R (_frame := orig) X F D) (anchor : ixOf i = ☆n) :
      FramedReal pk Φ (.hot n R) X F D

/-- The readings at a node, for one label set covering the installed markings and phases. -/
abbrev FramedReads {Ctr : Type z} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band)
    (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
    {B : Wire} (x : L → B.Register a) {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) : Prop :=
  Reads b x (fun j => untwist (X.across (pk c) (ph j).turn (pk c) 0)
    (d.run K (bettiCase X (Φ c X F D (ph j).s) D ⟨pk c, β, w, ph j⟩)))

section Derivation

variable [Tangent.Current] {Ctr : Type z} {Tag : Type u} {pk : Ctr → S.Pick}
    {Φ : NodeFrames S Ctr} {R : SourceRecipe (FuelNode S Tag)}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- Forgetting sources and frames recovers the Laurent derivation of the node. -/
theorem FramedReal.toLReal (g : FramedReal pk Φ R X F D) : (mill S).LReal X F D := by
  induction g with
  | fuel ν h _ => exact .fuel h
  | plus _ _ _ ih ih' => exact .plus ih ih'
  | map _ _ hf hs dg _ _ ih => exact .map ih hf hs dg
  | comap _ _ hf hi dg _ _ ih => exact .comap ih hf hi dg
  | reframe _ _ ih => exact ih

/-- The derivation certifies that each requested leaf is fuel. -/
theorem FramedReal.genuine (g : FramedReal pk Φ R X F D) : R.Genuine := by
  induction g with
  | fuel ν h _ => exact h
  | plus _ _ _ ih ih' => exact ⟨ih, ih'⟩
  | map _ _ _ _ _ _ _ ih | comap _ _ _ _ _ _ _ ih | reframe _ _ ih => exact ih

omit [Tangent.Current] [FrameIx I] in
private theorem bettiCase_sum {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {G : ModuleFlag S.K⸨X⸩ J} {E : S.Pick → GL J (★ℝ)}
    (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E) (q : S.Visitor)
    (A : ModuleFlag (★ℂ) I) (B : ModuleFlag (★ℂ) J) :
    bettiCase (X.sum Y) (A.plus B) (fun t => glSum (D t, E t)) q =
      (bettiCase X A D q).sum (bettiCase Y B E q) := by
  obtain ⟨_, s⟩ := a.sound.casts
  obtain ⟨_, r⟩ := b.sound.casts
  simp only [bettiCase, Case.sum, ComparisonFamily.sum, glSum_val, (s _).read_sum (r _)]
  have eq : @ModuleFlag.plus (★ℂ) _ I J = pairTape := rfl
  erw [eq]
  rw [push_pair, push_pair]

/-- Assemble a single simultaneous reading of the indicated sources. At each step use the
costs of the children at the same budget. The source at a change of framing includes a hot
register, just as it does at a pullback. -/
theorem FramedReal.reads (g : FramedReal pk Φ R X F D) (h : S.Good)
    (normal : ∀ {β : ★ℝ} (u : S.Phase β), u.Normal) :
    ∃ P : ℕ, ∀ m, P ≤ m → FramedCosts pk Φ X F D m ∧
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
        (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice) (K : Band),
      Wide S.k (N m) K → ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
        (ph : L → S.Phase β) (lw : FuelNode S Tag → Wire) (x : ∀ ν, L → (lw ν).Register a),
      (R.All fun ν => FramedReads pk Φ b d K c w ph (x ν) ν.Y ν.G ν.E) →
      FramedReads pk Φ b d K c w ph (fun j => R.src a t K lw (fun ν => x ν j)) X F D := by
  induction g with
  | fuel ν _ cost =>
    obtain ⟨P, co⟩ := cost
    refine ⟨P, fun m hm => ⟨?_, ?_⟩⟩
    · intro c β w u
      exact (co c w u).mono hm
    · intro a t β v N b d K wide c w L ph lw x leaf
      exact leaf
  | @plus R T i _ _ _ j _ _ _ X Y F G D E g g' add ih ih' =>
    obtain ⟨P, hr⟩ := ih
    obtain ⟨Q, ht⟩ := ih'
    refine ⟨max P Q, fun m hm => ?_⟩
    obtain ⟨cx, rx⟩ := hr m (le_trans (le_max_left ..) hm)
    obtain ⟨cy, ry⟩ := ht m (le_trans (le_max_right ..) hm)
    have ax := h.coat g.toLReal
    have ay := h.coat g'.toLReal
    constructor
    · intro c β w u
      rw [add c w u, bettiCase_sum ax ay]
      have := h.giant
      exact (cx c w u).sum (cy c w u)
    intro a t β v N b d K wide c w L ph lw x leaves
    have rs := Reads.sum wide.1 (fun j => (cx c w (ph j)).good) (fun j => (cy c w (ph j)).good)
      (fun j => ax.sound.across ..) (fun j => ay.sound.across ..)
      (rx b d K wide c w ph lw x leaves.1) (ry b d K wide c w ph lw x leaves.2)
    exact rs.congr fun j => by
      rw [add c w (ph j), bettiCase_sum ax ay, ComparisonFamily.across_sum]
  | @map R n i _ _ _ j _ _ _ X Y f F D E g anchor hf hs dg split cost ih =>
    obtain ⟨P, hr⟩ := ih
    obtain ⟨Q, co⟩ := cost
    refine ⟨max P Q, fun m hm => ?_⟩
    obtain ⟨cx, rx⟩ := hr m (le_trans (le_max_left ..) hm)
    have cy : FramedCosts pk Φ Y (F.map (castL f)) E m :=
      fun c _ w u => (co c w u).mono (le_trans (le_max_right ..) hm)
    refine ⟨cy, ?_⟩
    intro a t β v N b d K wide c w L ph lw x leaves
    have ax := h.coat g.toLReal
    have ay := ax.map h hf hs dg
    have nx := bettiNode_of_solid ax.toSolid (pk c)
    have ny := bettiNode_of_solid ay.toSolid (pk c)
    have e := bettiEdge_of_goodMap hf (pk c)
    simp only [SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.onto (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase X (Φ c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase Y (Φ c Y (F.map (castL f)) E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_onto (q := ⟨pk c, β, w, ph l⟩) h nx ny e ((hf.msurj _).mpr hs)
        (dg _) (normal _) (split c w (ph l))) (rx b d K wide c w ph lw x leaves)
  | @comap R n i _ _ _ j _ _ _ X Y f G D E g anchor hf hi dg split cost ih =>
    obtain ⟨P, hr⟩ := ih
    obtain ⟨Q, co⟩ := cost
    refine ⟨max P Q, fun m hm => ?_⟩
    obtain ⟨cy, ry⟩ := hr m (le_trans (le_max_left ..) hm)
    have cx : FramedCosts pk Φ X (G.comap (castL f)) D m :=
      fun c _ w u => (co c w u).mono (le_trans (le_max_right ..) hm)
    refine ⟨cx, ?_⟩
    intro a t β v N b d K wide c w L ph lw x leaves
    have ay := h.coat g.toLReal
    have ax := ay.comap h hf hi dg
    have nx := bettiNode_of_solid ax.toSolid (pk c)
    have ny := bettiNode_of_solid ay.toSolid (pk c)
    have e := bettiEdge_of_goodMap hf (pk c)
    simp only [SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.into (b := b) (d := d) (K := K)
      (f := fun _ => X.rat Y f (pk c)) (r := (X.rat Y f (pk c)).map (Rat.castHom _))
      (U := fun l => bettiCase X (Φ c X (G.comap (castL f)) D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (V := fun l => bettiCase Y (Φ c Y G E (ph l).s) E ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      (H := fun l => Y.across (pk c) (ph l).turn (pk c) 0)
      wide (fun l => cx c w (ph l)) (fun l => cy c w (ph l))
      (fun l => nx.across _ _) (fun l => ny.across _ _) (max_rat _) (fun l => e.across _ _)
      (fun l => bettiCase_into (q := ⟨pk c, β, w, ph l⟩) h nx ny e ((hf.minj _).mpr hi)
        (dg _) (normal _) (split c w (ph l))) (ry b d K wide c w ph lw x leaves)
  | @reframe R n i _ _ orig fr X F D g anchor ih =>
    obtain ⟨P, hr⟩ := ih
    refine ⟨P, fun m hm => ?_⟩
    obtain ⟨cx, rx⟩ := hr m hm
    refine ⟨cx, ?_⟩
    intro a t β v N b d K wide c w L ph lw x leaves
    have ax := h.coat (by let _ := orig; exact g.toLReal : (mill S).LReal X F D)
    simp only [SourceRecipe.src, SourceRecipe.wire]
    rw [← anchor]
    exact Reads.reframe (b := b) (d := d) (K := K)
      (U := fun l => bettiCase X (Φ c X F D (ph l).s) D ⟨pk c, β, w, ph l⟩)
      (G := fun l => X.across (pk c) (ph l).turn (pk c) 0)
      h w fr orig (fun _ => ax.sound.across ..) wide (fun l => cx c w (ph l))
      (rx b d K wide c w ph lw x leaves)

end Derivation

/-- At a still root the cost bound and reading give the two circle hypotheses of
`local_circle` at the identity marking. This works for one simultaneous label set including
lifts and markings, even when different labels have the same phase. -/
theorem FramedReads.still {Ctr : Type z} {pk : Ctr → S.Pick} {Φ : NodeFrames S Ctr}
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    {c : Ctr} {w : β ∈ Set.Icc S.b₀ S.b₁} {L : Type} {ph : L → S.Phase β}
    {B : Wire} {x : L → B.Register a} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (read : FramedReads pk Φ b d K c w ph x X F D)
    (cost : FramedCosts pk Φ X F D m) (fixed : X.Still) :
    let U (j : L) : Case I := ⟨Φ c X F D (ph j).s, quiescent (X.H (pk c)), D (pk c)⟩
    (∀ j, (U j).Good S.k) ∧ Reads b x (fun j => untwist (1 : GL I (★ℚ_[2])) (d.run K (U j))) := by
  intro U
  constructor
  · intro j
    simpa only [U, bettiCase, fixed.spin, Units.val_one, push_one] using (cost c w (ph j)).good
  · refine Reads.congr read fun j => ?_
    have one : X.across (pk c) (ph j).turn (pk c) 0 = 1 := by
      rw [ComparisonFamily.across, fixed.move (pk c) (ph j).turn 0, mul_inv_cancel]
    simp only [one, U, bettiCase, fixed.spin, Units.val_one, push_one]

section Transfer

variable {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {Leaf : Type u} {P : Type w} [Core.Fits.{w}]
    {sh : Leaf → BlockShape} {A : Leaf → P → PairedData}

/-- The conclusion for the installed tree. The radius, grid, band, centre, labels and songs
come after the cost bound. The leaves need only emit their prescribed pages and read the
assigned flags for these labels. A single order and a single reading work for all labels. -/
def FramedTransfer {Tag : Type v} {Ctr : Type z}
    (R₀ : SourceRecipe Leaf) (band : P → Region) (p : ∀ ℓ π, BlockPage Ib Rb (sh ℓ) (A ℓ π))
    (node : Leaf → FuelNode S Tag) (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) : Prop :=
  ∃ Q : ℕ, ∀ m, Q ≤ m → FramedCosts pk Φ X F D m ∧
    ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a t) (d : Measure S.k β v N b.toValuedLattice)
      {π : ★ P} {K : Band}, t.lo = 0 → K = ☆(band π) → Wide S.k (N m) K →
    ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
      (ph : L → S.Phase β) (song : L → ★(BlockStates Ib Rb a)) (lw : FuelNode S Tag → Wire)
      (ls : ∀ ν, ★(BlockStates Ib Rb a) → (lw ν).Register a),
    (R₀.All fun ℓ => Emits (p ℓ) π t.width (ls (node ℓ))) →
    (R₀.All fun ℓ => let ν := node ℓ
      FramedReads pk Φ b d K c w ph (fun j => ls ν (song j)) ν.Y ν.G ν.E) →
    let σ := R₀.shape sh
    let B := (R₀.map node).wire K lw
    ∃ (Kr : ★(σ.J → Region)) (v : ★(∀ j, SamplePages.Block Ib Rb (σ.W j) (Kr j)))
      (e : ★((∀ j, panel (σ.W j) (Kr j)) ≃+ B.X)),
      IsPage (fun π => R₀.page (band π) fun ℓ => p ℓ π) π v e ∧
      FramedReads pk Φ b d K c w ph (fun j => inputs v e t.width (song j)) X F D

omit M [Arith M] [BandRules M] [AutWorld M] in
/-- **Circle readings over one ordinary recipe.** Fix the code tree, root index, band family
and ordinary pages before the world. Inside the world instantiate the nodes and give a framed
derivation for exactly this recipe, including all its anchors. This certifies the requested
fuel occurrences and reads the issued inputs in the order of the prescribed page.

The frame assignment and derivation can depend on the scale. Constructing them compatibly
with the ordinary tree and realizing the leaf pages remain separate obligations. -/
theorem circleReads_of_framed [Tangent.Current] (R₀ : SourceRecipe Leaf) (r : FI)
    (band : P → Region) (p : ∀ ℓ π, BlockPage Ib Rb (sh ℓ) (A ℓ π)) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
      ∀ {Tag : Type v} {Ctr : Type z} (node : Leaf → FuelNode S Tag)
        (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
        {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
        {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)},
      ixOf I = ☆r → FramedReal pk Φ (R₀.map node) X F D →
      (R₀.All fun ℓ => (node ℓ).Genuine) ∧ FramedTransfer R₀ band p node pk Φ X F D := by
  eventually M =>
  intro _ _ S h Tag Ctr node pk Φ I _ _ _ X F D _root gen
  refine ⟨(R₀.all_map node FuelNode.Genuine).mp gen.genuine, ?_⟩
  obtain ⟨Q, hQ⟩ := gen.reads h (fun u => ‡Transport.Scale.Phase.normal h u)
  refine ⟨Q, fun m hm => ?_⟩
  obtain ⟨cost, read⟩ := hQ m hm
  refine ⟨cost, ?_⟩
  intro a t β v N b d π K lo hK wide c w L ph song lw ls emits leaves
  have src := ‡(R₀.src_emits band p) lo rfl hK node lw ls emits
  have hr := read b d K wide c w ph lw (fun ν j => ls ν (song j))
    ((R₀.all_map node _).mpr leaves)
  exact src.reads (song := song) hr

end Transfer

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
