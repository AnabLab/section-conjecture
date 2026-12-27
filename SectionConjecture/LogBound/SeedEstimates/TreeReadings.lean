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

/-! ### Framed derivations indexed by source recipes -/

open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped Alphabet

universe u v w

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
abbrev NodeFrames (S : Transport.Scale) (Ctr : Type) : Type 1 :=
  Ctr → ∀ {J : Type} [Fintype J] [DecidableEq J], ComparisonFamily S.diagram J →
    ModuleFlag S.K⸨X⸩ J → (S.Pick → GL J (★ℝ)) → ★ℂ → ModuleFlag (★ℂ) J

/-- One bound for the costs at every installed centre and every sampling phase in the window. -/
def FramedCosts {Ctr : Type} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    {I : Type} [Fintype I] [DecidableEq I] (X : ComparisonFamily S.diagram I)
    (F : ModuleFlag S.K⸨X⸩ I) (D : S.Pick → GL I (★ℝ)) (m : ℕ) : Prop :=
  ∀ (c : Ctr) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
    (bettiCase X (Φ c X F D u.s) D ⟨pk c, β, w, u⟩).Costs S.k m

/-- A derivation of the Laurent node with the indicated source recipe. The frame of a sum is
the sum frame. Every quotient, pullback and change of framing records its actual anchor in the
recipe. The moving flags need only add or split on sampling circles in the window. In particular
these conditions do not make an assertion about the flags at the centre. -/
inductive FramedReal [Tangent.Current] {Ctr : Type} {Tag : Type u} (pk : Ctr → S.Pick)
    (Φ : NodeFrames S Ctr) : SourceRecipe (FuelNode S Tag) →
    {i : Type} → [Fintype i] → [DecidableEq i] → [frame : FrameIx i] →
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
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i] {orig : FrameIx i}
      {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)}
      (h : FramedReal pk Φ R (frame := orig) X F D) (anchor : ixOf i = ☆n) :
      FramedReal pk Φ (.hot n R) X F D

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
