import SectionConjecture.LogBound.SeedEstimates.CircleFamily
import SectionConjecture.LogBound.SeedEstimates.CirclePattern
import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify
import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.StrictMaps
import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedSplitting
import OAI.AlgebraicGeometry.ZilberPink.Availability.RealizationBounds
import OAI.AlgebraicGeometry.ZilberPink.Availability.Sector

/-!
# Doubt 3: the circle input at a Laurent map before specialization

Part of #2721 and of doubt 3 in #3672 (oai-miner's test, #3672 comment 8110428216). The two flags
of a measured case are the generated active flag and the quiescent dormant flag of the node
(`sectorCase`, as OAI's `InductionData.mix`). The repeated flag `OrientationData.sample` occurs
only at the leaves. Along a Laurent map `f` the dormant flags are carried by the rational Betti
matrix exactly (`Realizes.H`), and on the circle so are the active flags (`Realizes.P`). At the
centre they are not: `(F.map f).sp` need not be `f (F.sp)`, so the central case of the image node
is reached only through its own disk. This file carries the circle readings through one map.

* `sectorCase_onto`: the measured cases of a node and of its image under a good surjection, at
  the same visitor and disk parameter, are related by the subquotient test `Case.Onto` (OAI's
  `InductionData.onto`, `liftSamples`).
* `Reads.map_node`: the input of `local_circle` passes from a node to its image under a good
  surjection, with the inherited turn, the same disk parameter, the same grid and band, and the
  dyadic move reset at the pick (`across p n p 0`), on the sources with a cold input added.
* `sectorCase_into`, `Reads.comap_node`: the same for the comap step along a good injection
  (`Case.Into`, `Reads.into`, with a hot input). The plus step is `Reads.sum`.
* `BettiNode`, `BettiEdge`: the data at one pick used in Betti coordinates (bounds of the
  quiescent matrix, spins and reset moves; a rational matrix intertwining them), without period
  matrices; from a solid family and a good map of the fixed diagram (`bettiNode_of_solid`,
  `bettiEdge_of_goodMap`).
* `bettiCase`, `bettiCase_onto`, `bettiCase_into`, `Reads.betti_map_node`,
  `Reads.betti_comap_node`, `Reads.betti_still_node`: the same steps for an arbitrary moving Betti
  flag (an analytic frame at a displaced centre, in Betti coordinates), given the filtered
  splittings by the rational Betti matrix of the edge only at the points of the sampling circle,
  without strictness at the centre and without a de Rham map: no displaced coordinates enter
  `S.K`. `frameCase` (de Rham flag pushed by `X.P p`, `frameCase_eq`) and `sectorCase` (the small
  disc view, `sectorCase_eq`, `view_splitEpi`/`view_splitMono`) are specializations.
* `Reads.reset`: the leaf form (absolute move `X.move p u.turn`, bounded at a leaf by
  `sailMove_regular`) passes to the reset form by one fixed pull.
* `Reads.still_node`: at a still node the reset move is trivial and the readings are those of
  `{scene Y G.sp E p with F := A u.s}`, the input of `local_circle` with `g = 1`.

The chain leaf → `reset` → `map_node`/`comap_node` (once per step) → `still_node` →
`local_circle` is the circle side of the central disk at the `sp` node.

* `OutputDisplay`, `OutputDisplay.nearCases`: the centre. The identification (14.4) of the two
  output flags with the installed display (active exact, dormant vague-close, markers separate)
  is an explicit hypothesis; with it the shifted central case `scene Y G₀ E p` is near every case
  carrying the display (`CentralDisplay`), as `DiskCentre.near_probe_centre` needs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries
open Function

private theorem cx [M : World] [Arith M] {I J : Type} (g : Matrix J I ℚ) :
    (g.map (Rat.castHom (★ℝ))).map cxMap = g.map (Rat.castHom (★ℂ)) :=
  Matrix.ext fun i j => map_ratCast cxMap (g i j)

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {X : ComparisonFamily S.diagram I} {Y : ComparisonFamily S.diagram J}
    {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)} {E : S.Pick → GL J (★ℝ)}
    {f : Matrix J I S.K}

/-- The measured case at a visitor with a prescribed moving **Betti** flag `A'`: the active flag
is `A'` pushed by the sector spin of the pick, the dormant flag the quiescent flag of the node
pushed by the same spin, the gauge `D`. No de Rham coordinates enter: at a displaced centre `A'`
is the flag of the analytic frame in Betti coordinates, and the node steps (`bettiCase_onto`,
`bettiCase_into`) use only the rational Betti matrix of the edge. -/
def bettiCase (X : ComparisonFamily S.diagram I) (A' : ModuleFlag (★ℂ) I)
    (D : S.Pick → GL I (★ℝ)) (q : S.Visitor) : Case I :=
  ⟨push (X.spin q.p q.phase.sector).val A',
    push (X.spin q.p q.phase.sector).val (quiescent (X.H q.p)), D q.p⟩

/-- The measured case at a visitor with a prescribed moving base flag `A`: the active flag is
`A` pushed by the period matrix and the sector spin of the pick, the dormant flag the quiescent
flag of the node pushed by the same spin, the gauge `D`. With `A` the small disc view this is
`sectorCase` (`sectorCase_eq`); at a displaced centre `A` is the flag of an analytic frame. -/
def frameCase (X : ComparisonFamily S.diagram I) (A : ModuleFlag (★ℂ) I)
    (D : S.Pick → GL I (★ℝ)) (q : S.Visitor) : Case I :=
  ⟨push (X.spin q.p q.phase.sector).val (push (X.P q.p).val A),
    push (X.spin q.p q.phase.sector).val (quiescent (X.H q.p)), D q.p⟩

/-- `frameCase` is the Betti case of the de Rham flag pushed by the period matrix. -/
theorem frameCase_eq (A : ModuleFlag (★ℂ) I) (q : S.Visitor) :
    frameCase X A D q = bettiCase X (push (X.P q.p).val A) D q := rfl

/-- The bounds at one pick used by the node steps in Betti coordinates: the `Sound` bounds of a
comparison family at `p` except the period matrix (`X.P p` does not enter). -/
structure BettiNode (X : ComparisonFamily S.diagram I) (p : S.Pick) : Prop where
  casts : ∃ m, Casts (X.H p) m
  H : Both (Poly S.k) (X.H p)
  spin (τ : ★ℂ) : Holds (Poly S.k) τ → Both (Poly S.k) (X.spin p τ)
  across (n k : S.diagram.Turn) : Both Limited (X.across p n p k)

/-- A solid family gives the bounds at each pick. -/
theorem bettiNode_of_solid (a : S.Solid X D) (p : S.Pick) : BettiNode X p :=
  ⟨let ⟨m, c⟩ := a.sound.casts; ⟨m, c p⟩, a.sound.H p, a.sound.spin p,
    fun n k => a.sound.across p n p k⟩

/-- An edge in Betti coordinates at one pick: a rational matrix `g` intertwining the quiescent
matrices, the spins and the dyadic moves (reset at `p`) of the two families at `p`. No de Rham
map and no period matrix enter: at a displaced centre `g` is the rational Betti map of the edge. -/
structure BettiEdge (X : ComparisonFamily S.diagram I) (Y : ComparisonFamily S.diagram J)
    (p : S.Pick) (g : Matrix J I ℚ) : Prop where
  H : g.map (Rat.castHom S.diagram.C) * (X.H p).val =
    (Y.H p).val * g.map (Rat.castHom S.diagram.C)
  spin (τ : ★ℂ) : g.map (Rat.castHom S.diagram.C) * (X.spin p τ).val =
    (Y.spin p τ).val * g.map (Rat.castHom S.diagram.C)
  across (n k : S.diagram.Turn) : g.map (Rat.castHom S.diagram.D) * (X.across p n p k).val =
    (Y.across p n p k).val * g.map (Rat.castHom S.diagram.D)

/-- A good map of the fixed diagram gives, at each pick, an edge in Betti coordinates with its
rational Betti matrix. -/
theorem bettiEdge_of_goodMap (hf : X.GoodMap Y f) (p : S.Pick) : BettiEdge X Y p (X.rat Y f p) := by
  obtain ⟨_, e⟩ := hf.realizes
  exact ⟨e.H p, e.spin p, fun n k => hf.across p n p k⟩

/-- The measured surjection at a visitor whose sector has polynomial cost. -/
theorem bettiCase_onto_of_gap [Giant S.k] {q : S.Visitor} (gap : Gap S.k (swell S.k q.β))
    (nX : BettiNode X q.p) (nY : BettiNode Y q.p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y q.p g) (hs : Surjective g.mulVec)
    (dg : Descend S.dust (D q.p) (E q.p) (g.map (Rat.castHom (★ℝ))))
    (sector : Holds (Poly S.k) q.phase.sector)
    {A : ModuleFlag (★ℂ) I} {B : ModuleFlag (★ℂ) J}
    (split : SplitEpi (Poly (S.puff q.β)) A B (g.map (Rat.castHom (★ℂ)))) :
    (bettiCase X A D q).Onto S.k q.β (bettiCase Y B E q) (g.map (Rat.castHom (★ℝ))) := by
  have : Giant (S.puff q.β) := ⟨gap.upper⟩
  have sx := nX.spin q.phase.sector sector
  have sy := nY.spin q.phase.sector sector
  refine ⟨max_rat _, ?_, ?_, dg⟩
  · rw [cx]
    exact split.act (sx.relax gap.poly) (sy.relax gap.poly) (e.spin _)
  · rw [cx]
    obtain ⟨_, i⟩ := nX.casts
    obtain ⟨_, j⟩ := nY.casts
    obtain ⟨r, hr⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
    exact (i.splitEpi j nX.H nY.H e.H (by
      rw [← Matrix.map_mul, hr]
      exact Matrix.map_one _ (map_zero _) (map_one _)) (max_rat r)).act sx sy (e.spin _)

/-- **The node step on the circle in Betti coordinates, quotients.** For an edge in Betti
coordinates with surjective rational matrix `g`, the Betti cases with moving Betti flags `A'` and
`B'` at one visitor are related by `Case.Onto`, given only the filtered splitting of `A'` onto
`B'` by `g` at that circle point (no strictness at the centre, no de Rham map, no period
matrix). The dormant flags are carried exactly by `BettiEdge.H`. -/
theorem bettiCase_onto (h : S.Good) {q : S.Visitor} (nX : BettiNode X q.p) (nY : BettiNode Y q.p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y q.p g) (hs : Surjective g.mulVec)
    (dg : Descend S.dust (D q.p) (E q.p) (g.map (Rat.castHom (★ℝ)))) (normal : q.phase.Normal)
    {A' : ModuleFlag (★ℂ) I} {B' : ModuleFlag (★ℂ) J}
    (split : SplitEpi (Poly (S.puff q.β)) A' B' (g.map (Rat.castHom (★ℂ)))) :
    (bettiCase X A' D q).Onto S.k q.β (bettiCase Y B' E q) (g.map (Rat.castHom (★ℝ))) := by
  have := h.giant
  exact bettiCase_onto_of_gap (h.dust_gap.trans (h.puff_gap q.window)) nX nY e hs dg
    (normal.cost.relax .costPoly) split

/-- The measured injection at a visitor whose sector has polynomial cost. -/
theorem bettiCase_into_of_gap [Giant S.k] {q : S.Visitor} (gap : Gap S.k (swell S.k q.β))
    (nX : BettiNode X q.p) (nY : BettiNode Y q.p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y q.p g) (hi : Injective g.mulVec)
    (dg : Inherit S.dust (D q.p) (E q.p) (g.map (Rat.castHom (★ℝ))))
    (sector : Holds (Poly S.k) q.phase.sector)
    {A : ModuleFlag (★ℂ) I} {B : ModuleFlag (★ℂ) J}
    (split : SplitMono (Poly (S.puff q.β)) A B (g.map (Rat.castHom (★ℂ)))) :
    (bettiCase X A D q).Into S.k q.β (bettiCase Y B E q) (g.map (Rat.castHom (★ℝ))) := by
  have : Giant (S.puff q.β) := ⟨gap.upper⟩
  have sx := nX.spin q.phase.sector sector
  have sy := nY.spin q.phase.sector sector
  refine ⟨max_rat _, ?_, ?_, dg⟩
  · rw [cx]
    exact split.act (sx.relax gap.poly) (sy.relax gap.poly) (e.spin _)
  · rw [cx]
    obtain ⟨_, i⟩ := nX.casts
    obtain ⟨_, j⟩ := nY.casts
    obtain ⟨r, hr⟩ := minj_iff_leftInverse.mp hi
    exact (i.splitMono j nX.H nY.H e.H (by
      rw [← Matrix.map_mul, hr]
      exact Matrix.map_one _ (map_zero _) (map_one _)) (max_rat r)).act sx sy (e.spin _)

/-- **The node step on the circle in Betti coordinates, subobjects.** As `bettiCase_onto`, for an
injective rational matrix `g`, given the filtered splitting of `A'` into `B'` by `g` at the
circle point (`Case.Into`). -/
theorem bettiCase_into (h : S.Good) {q : S.Visitor} (nX : BettiNode X q.p) (nY : BettiNode Y q.p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y q.p g) (hi : Injective g.mulVec)
    (dg : Inherit S.dust (D q.p) (E q.p) (g.map (Rat.castHom (★ℝ)))) (normal : q.phase.Normal)
    {A' : ModuleFlag (★ℂ) I} {B' : ModuleFlag (★ℂ) J}
    (split : SplitMono (Poly (S.puff q.β)) A' B' (g.map (Rat.castHom (★ℂ)))) :
    (bettiCase X A' D q).Into S.k q.β (bettiCase Y B' E q) (g.map (Rat.castHom (★ℝ))) := by
  have := h.giant
  exact bettiCase_into_of_gap (h.dust_gap.trans (h.puff_gap q.window)) nX nY e hi dg
    (normal.cost.relax .costPoly) split

/-- `sectorCase` is the case of the small disc view. -/
theorem sectorCase_eq (h : S.Good) (q : S.Visitor) (l : S.Pool q.p) :
    sectorCase X F D h q l = frameCase X (l.view F (q.wet h)) D q := rfl

/-- **The node step on the circle, quotients.** Along a good surjection, the measured cases with
moving base flags `A` and `B` at one visitor are related by `Case.Onto`, given only the filtered
splitting of `A` onto `B` at that circle point (no strictness at the centre is used). The
dormant flags are carried exactly by the fixed diagram (`Realizes.H`). -/
theorem frameCase_onto (h : S.Good) (a : S.Solid X D) (b : S.Solid Y E) (hf : X.GoodMap Y f)
    (hs : Surjective f.mulVec)
    (dg : ∀ p, Descend S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    (q : S.Visitor) (normal : q.phase.Normal) {A : ModuleFlag (★ℂ) I} {B : ModuleFlag (★ℂ) J}
    (split : SplitEpi (Poly (S.puff q.β)) A B (f.map (S.twist q.p))) :
    (frameCase X A D q).Onto S.k q.β (frameCase Y B E q)
      ((X.rat Y f q.p).map (Rat.castHom (★ℝ))) := by
  have gp := h.puff_gap q.window
  have : Giant (S.puff q.β) := ⟨gp.upper⟩
  obtain ⟨_, e⟩ := hf.realizes
  exact bettiCase_onto h (bettiNode_of_solid a q.p) (bettiNode_of_solid b q.p)
    (bettiEdge_of_goodMap hf q.p)
    ((hf.msurj _).mpr hs) (dg q.p) normal
    (split.act ((a.sound.P _).relax gp.poly) ((b.sound.P _).relax gp.poly) (e.P _))

/-- **The node step on the circle, subobjects.** As `frameCase_onto`, along a good injection,
given the filtered splitting of `A` into `B` at the circle point (`Case.Into`). -/
theorem frameCase_into (h : S.Good) (a : S.Solid X D) (b : S.Solid Y E) (hf : X.GoodMap Y f)
    (hi : Injective f.mulVec)
    (dg : ∀ p, Inherit S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    (q : S.Visitor) (normal : q.phase.Normal) {A : ModuleFlag (★ℂ) I} {B : ModuleFlag (★ℂ) J}
    (split : SplitMono (Poly (S.puff q.β)) A B (f.map (S.twist q.p))) :
    (frameCase X A D q).Into S.k q.β (frameCase Y B E q)
      ((X.rat Y f q.p).map (Rat.castHom (★ℝ))) := by
  have gp := h.puff_gap q.window
  have : Giant (S.puff q.β) := ⟨gp.upper⟩
  obtain ⟨_, e⟩ := hf.realizes
  exact bettiCase_into h (bettiNode_of_solid a q.p) (bettiNode_of_solid b q.p)
    (bettiEdge_of_goodMap hf q.p)
    ((hf.minj _).mpr hi) (dg q.p) normal
    (split.act ((a.sound.P _).relax gp.poly) ((b.sound.P _).relax gp.poly) (e.P _))

/-- Along a good surjection the measured cases of a node and of its image, at the same visitor
and the same disk parameter, satisfy the subquotient test, with the rational Betti matrix at
the pick. -/
theorem sectorCase_onto (h : S.Good) (a : S.HorizontalData X F D)
    (b : S.HorizontalData Y (F.map (castL f)) E) (hf : X.GoodMap Y f)
    (hs : Surjective f.mulVec)
    (dg : ∀ p, Descend S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    (q : S.Visitor) (l : S.Pool q.p) (normal : q.phase.Normal) :
    (sectorCase X F D h q l).Onto S.k q.β (sectorCase Y (F.map (castL f)) E h q l)
      ((X.rat Y f q.p).map (Rat.castHom (★ℝ))) := by
  have g := h.puff_gap q.window
  have : Giant (S.puff q.β) := ⟨g.upper⟩
  have := h.giant
  have thick : Holds (Poly (S.puff q.β)) q.phase.s⁻¹ := by
    change Poly (S.puff _) (cnorm _)
    rw [ComplexAPI.cnorm_inv, q.phase.radius, Transport.Scale.rs, RealAPI.exp_neg, inv_inv]
    exact g.upper.cost.poly
  exact frameCase_onto h a.toSolid b.toSolid hf hs dg q normal
    (SmallDisc.view_splitEpi l (q.wet h) q.phase.nonzero g.poly thick (a.reel ..) a.good b.good rfl)

/-- Along a good injection the measured cases of the source node (the pulled-back Laurent flag)
and of the target node, at the same visitor and disk parameter, are related by the pullback test
`Case.Into`, by the rational Betti matrix of the pick (OAI's `InductionData.into`). -/
theorem sectorCase_into (h : S.Good) {G : ModuleFlag S.K⸨X⸩ J}
    (a : S.HorizontalData X (G.comap (castL f)) D) (b : S.HorizontalData Y G E)
    (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
    (dg : ∀ p, Inherit S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    (q : S.Visitor) (l : S.Pool q.p) (normal : q.phase.Normal) :
    (sectorCase X (G.comap (castL f)) D h q l).Into S.k q.β (sectorCase Y G E h q l)
      ((X.rat Y f q.p).map (Rat.castHom (★ℝ))) := by
  have g := h.puff_gap q.window
  have : Giant (S.puff q.β) := ⟨g.upper⟩
  have := h.giant
  have thick : Holds (Poly (S.puff q.β)) q.phase.s⁻¹ := by
    change Poly (S.puff _) (cnorm _)
    rw [ComplexAPI.cnorm_inv, q.phase.radius, Transport.Scale.rs, RealAPI.exp_neg, inv_inv]
    exact g.upper.cost.poly
  exact frameCase_into h a.toSolid b.toSolid hf hi dg q normal
    (SmallDisc.view_splitMono l (q.wet h) q.phase.nonzero g.poly thick (b.reel ..) a.good b.good
      rfl)

variable [FrameIx I] [FrameIx J] {a' : ★ Arena} {t : Temp} {β : ★ℝ} {v m : ℕ} {N : ℕ → ℕ} {K : Band}
    {b : RegisterModel (sLog S.k) a' t} {d : Measure S.k β v N b.toValuedLattice} {B : Wire}

/-- **The reset at the reference pick.** A leaf (`CircleFamily.leaf`) reads its measured cases
untwisted by the absolute dyadic move `X.move p u.turn`, bounded there by `sailMove_regular`.
One fixed pull by `(X.move p 0)⁻¹`, read with the hot register, gives the same cases untwisted by
`X.across p u.turn p 0`, the form that `Reads.map_node` carries up the tree. -/
theorem Reads.reset {U : S.Phase β → Case I} {x : S.Phase β → B.Register a'} {p : S.Pick}
    (lim : ∀ u : S.Phase β, Both Limited (X.move p u.turn)) (lim₀ : Both Limited (X.move p 0))
    (r : Reads b x (fun u => untwist (X.move p u.turn) (d.run K (U u)))) :
    Reads b (fun u => (hot a' t (K.line I)).pack (x u))
      (fun u => untwist (X.across p u.turn p 0) (d.run K (U u))) := by
  have inv : Both Limited (X.move p 0)⁻¹ := ⟨lim₀.back, by rw [inv_inv]; exact lim₀.val⟩
  refine (r.preimage (K.pMap (numerator (X.move p 0)⁻¹.val))).congr fun u => ?_
  rw [ComparisonFamily.across, untwist_mul (lim u) inv]
  rfl

/-- **The circle input through one Laurent map.** The readings of the measured cases of a node at
all phases of one pick pass to its image under a good surjection: the same sources with a cold
input, the inherited turn, the same disk parameter, grid and band, and the dyadic move reset at
the pick. This is the hypothesis of `local_circle` one level up; `normal` is `Phase.normal`. -/
theorem Reads.map_node (h : S.Good) (a : S.HorizontalData X F D) (hf : X.GoodMap Y f)
    (hs : Surjective f.mulVec)
    (dg : ∀ p, Descend S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    {p : S.Pick} (l : S.Pool p) (w : β ∈ Set.Icc S.b₀ S.b₁)
    (normal : ∀ u : S.Phase β, u.Normal) (wide : Wide S.k (N m) K)
    (costX : ∀ u : S.Phase β, (sectorCase X F D h ⟨p, β, w, u⟩ l).Costs S.k m)
    (costY : ∀ u : S.Phase β, (sectorCase Y (F.map (castL f)) E h ⟨p, β, w, u⟩ l).Costs S.k m)
    {x : S.Phase β → B.Register a'}
    (r : Reads b x (fun u => untwist (X.across p u.turn p 0)
      (d.run K (sectorCase X F D h ⟨p, β, w, u⟩ l)))) :
    Reads b (fun u => (x u).pack (cold a' t (K.line J)))
      (fun u => untwist (Y.across p u.turn p 0)
        (d.run K (sectorCase Y (F.map (castL f)) E h ⟨p, β, w, u⟩ l))) :=
  Reads.onto (f := fun _ => X.rat Y f p) (r := (X.rat Y f p).map (Rat.castHom _))
    (U := fun u => sectorCase X F D h ⟨p, β, w, u⟩ l)
    (V := fun u => sectorCase Y (F.map (castL f)) E h ⟨p, β, w, u⟩ l)
    (G := fun u => X.across p u.turn p 0) (H := fun u => Y.across p u.turn p 0)
    wide costX costY (fun _ => a.sound.across ..) (fun _ => (a.map h hf hs dg).sound.across ..)
    (max_rat _) (fun _ => hf.across ..)
    (fun u => sectorCase_onto h a (a.map h hf hs dg) hf hs dg ⟨p, β, w, u⟩ l (normal u)) r

/-- **The circle input through one pullback.** The comap step of the generation tree: the
reset-form readings of the target node pass to the source node, whose Laurent flag is the
pullback along a good injection, with the inherited turn, the same disk parameter, grid and band,
on the sources with a hot input added. -/
theorem Reads.comap_node (h : S.Good) {G : ModuleFlag S.K⸨X⸩ J} (bY : S.HorizontalData Y G E)
    (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
    (dg : ∀ p, Inherit S.dust (D p) (E p) ((X.rat Y f p).map (Rat.castHom (★ℝ))))
    {p : S.Pick} (l : S.Pool p) (w : β ∈ Set.Icc S.b₀ S.b₁)
    (normal : ∀ u : S.Phase β, u.Normal) (wide : Wide S.k (N m) K)
    (costX : ∀ u : S.Phase β,
      (sectorCase X (G.comap (castL f)) D h ⟨p, β, w, u⟩ l).Costs S.k m)
    (costY : ∀ u : S.Phase β, (sectorCase Y G E h ⟨p, β, w, u⟩ l).Costs S.k m)
    {y : S.Phase β → B.Register a'}
    (r : Reads b y (fun u => untwist (Y.across p u.turn p 0)
      (d.run K (sectorCase Y G E h ⟨p, β, w, u⟩ l)))) :
    Reads b (fun u => (hot a' t (K.line I)).pack (y u))
      (fun u => untwist (X.across p u.turn p 0)
        (d.run K (sectorCase X (G.comap (castL f)) D h ⟨p, β, w, u⟩ l))) :=
  Reads.into (f := fun _ => X.rat Y f p) (r := (X.rat Y f p).map (Rat.castHom _))
    (U := fun u => sectorCase X (G.comap (castL f)) D h ⟨p, β, w, u⟩ l)
    (V := fun u => sectorCase Y G E h ⟨p, β, w, u⟩ l)
    (G := fun u => X.across p u.turn p 0) (H := fun u => Y.across p u.turn p 0)
    wide costX costY (fun _ => (bY.comap h hf hi dg).sound.across ..)
    (fun _ => bY.sound.across ..) (max_rat _) (fun _ => hf.across ..)
    (fun u => sectorCase_into h (bY.comap h hf hi dg) bY hf hi dg ⟨p, β, w, u⟩ l (normal u)) r

/-- **The circle input through one quotient, Betti form.** `Reads.map_node` for moving Betti
flags `A'`, `B'` (analytic frames at a displaced centre, in Betti coordinates), given the filtered
splittings by the rational Betti matrix of the edge only at the points `u.s` of the sampling
circle. -/
theorem Reads.betti_map_node (h : S.Good) {p : S.Pick} (nX : BettiNode X p) (nY : BettiNode Y p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y p g) (hs : Surjective g.mulVec)
    (dg : Descend S.dust (D p) (E p) (g.map (Rat.castHom (★ℝ))))
    (w : β ∈ Set.Icc S.b₀ S.b₁) (normal : ∀ u : S.Phase β, u.Normal)
    {A' : ★ℂ → ModuleFlag (★ℂ) I} {B' : ★ℂ → ModuleFlag (★ℂ) J}
    (split : ∀ u : S.Phase β, SplitEpi (Poly (S.puff β)) (A' u.s) (B' u.s)
      (g.map (Rat.castHom (★ℂ))))
    (wide : Wide S.k (N m) K)
    (costX : ∀ u : S.Phase β, (bettiCase X (A' u.s) D ⟨p, β, w, u⟩).Costs S.k m)
    (costY : ∀ u : S.Phase β, (bettiCase Y (B' u.s) E ⟨p, β, w, u⟩).Costs S.k m)
    {x : S.Phase β → B.Register a'}
    (r : Reads b x (fun u => untwist (X.across p u.turn p 0)
      (d.run K (bettiCase X (A' u.s) D ⟨p, β, w, u⟩)))) :
    Reads b (fun u => (x u).pack (cold a' t (K.line J)))
      (fun u => untwist (Y.across p u.turn p 0)
        (d.run K (bettiCase Y (B' u.s) E ⟨p, β, w, u⟩))) :=
  Reads.onto (f := fun _ => g) (r := g.map (Rat.castHom _))
    (U := fun u => bettiCase X (A' u.s) D ⟨p, β, w, u⟩)
    (V := fun u => bettiCase Y (B' u.s) E ⟨p, β, w, u⟩)
    (G := fun u => X.across p u.turn p 0) (H := fun u => Y.across p u.turn p 0)
    wide costX costY (fun u => nX.across u.turn 0) (fun u => nY.across u.turn 0)
    (max_rat _) (fun u => e.across u.turn 0)
    (fun u => bettiCase_onto (q := ⟨p, β, w, u⟩) h nX nY e hs dg (normal u) (split u)) r

/-- **The circle input through one pullback, Betti form.** `Reads.comap_node` for moving Betti
flags, given the filtered splittings by the rational Betti matrix only at the points of the
sampling circle. -/
theorem Reads.betti_comap_node (h : S.Good) {p : S.Pick} (nX : BettiNode X p) (nY : BettiNode Y p)
    {g : Matrix J I ℚ} (e : BettiEdge X Y p g) (hi : Injective g.mulVec)
    (dg : Inherit S.dust (D p) (E p) (g.map (Rat.castHom (★ℝ))))
    (w : β ∈ Set.Icc S.b₀ S.b₁) (normal : ∀ u : S.Phase β, u.Normal)
    {A' : ★ℂ → ModuleFlag (★ℂ) I} {B' : ★ℂ → ModuleFlag (★ℂ) J}
    (split : ∀ u : S.Phase β, SplitMono (Poly (S.puff β)) (A' u.s) (B' u.s)
      (g.map (Rat.castHom (★ℂ))))
    (wide : Wide S.k (N m) K)
    (costX : ∀ u : S.Phase β, (bettiCase X (A' u.s) D ⟨p, β, w, u⟩).Costs S.k m)
    (costY : ∀ u : S.Phase β, (bettiCase Y (B' u.s) E ⟨p, β, w, u⟩).Costs S.k m)
    {y : S.Phase β → B.Register a'}
    (r : Reads b y (fun u => untwist (Y.across p u.turn p 0)
      (d.run K (bettiCase Y (B' u.s) E ⟨p, β, w, u⟩)))) :
    Reads b (fun u => (hot a' t (K.line I)).pack (y u))
      (fun u => untwist (X.across p u.turn p 0)
        (d.run K (bettiCase X (A' u.s) D ⟨p, β, w, u⟩))) := by
  have sub (u : S.Phase β) :=
    bettiCase_into (q := ⟨p, β, w, u⟩) h nX nY e hi dg (normal u) (split u)
  exact Reads.into (b := b) (d := d) (K := K) (y := y) (f := fun _ => g)
    (r := g.map (Rat.castHom _))
    (U := fun u => bettiCase X (A' u.s) D ⟨p, β, w, u⟩)
    (V := fun u => bettiCase Y (B' u.s) E ⟨p, β, w, u⟩)
    (G := fun u => X.across p u.turn p 0) (H := fun u => Y.across p u.turn p 0)
    wide costX costY (fun u => nX.across u.turn 0)
    (fun u => nY.across u.turn 0) (max_rat _) (fun u => e.across u.turn 0) sub r

/-- **The still node, Betti form.** At a still node the readings of the Betti cases are those of
the cases with active flag `B' u.s`, dormant `quiescent (Y.H p)` and gauge `E p`: the circle
hypothesis of `AnalyticMovingInput` with `g = 1` for the frame `B'` in Betti coordinates and any
central case with this dormant flag and gauge (the central flag `B' 0` is the saturated limit,
which this step does not use). -/
theorem Reads.betti_still_node {B' : ★ℂ → ModuleFlag (★ℂ) J} {p : S.Pick}
    (w : β ∈ Set.Icc S.b₀ S.b₁) {x : S.Phase β → B.Register a'}
    (r : Reads b x (fun u => untwist (Y.across p u.turn p 0)
      (d.run K (bettiCase Y (B' u.s) E ⟨p, β, w, u⟩))))
    (fixed : Y.Still) :
    Reads b x (fun u => d.run K ⟨B' u.s, quiescent (Y.H p), E p⟩) := by
  refine r.congr fun u => ?_
  have one : Y.across p u.turn p 0 = 1 := by
    rw [ComparisonFamily.across, fixed.move p u.turn 0, mul_inv_cancel]
  rw [one, untwist_one]
  simp only [bettiCase, fixed.spin, Units.val_one, push_one]

/-- **The still node.** At a node without cusp monodromy the reset dyadic move is trivial and
the measured cases at the phases are the cases of OAI's `scene` of the specialized flag with the
moving active flag `A` at the disk parameter: active `A u.s`, dormant the quiescent flag of the
node, gauge `E p`. This is the form `{Xc with F := A s}` of the input of `local_circle` (with
`g = 1`) and of `MovingInput.circle`, for the central case `Xc := scene Y G.sp E p`. -/
theorem Reads.still_node (h : S.Good) {G : ModuleFlag S.K⸨X⸩ J} {p : S.Pick} (l : S.Pool p)
    (w : β ∈ Set.Icc S.b₀ S.b₁) {x : S.Phase β → B.Register a'}
    (r : Reads b x (fun u => untwist (Y.across p u.turn p 0)
      (d.run K (sectorCase Y G E h ⟨p, β, w, u⟩ l))))
    (fixed : Y.Still) {A : ★ℂ → ModuleFlag (★ℂ) J}
    (view : ∀ z (hz : InSmallDisc S.Soft z), A z = push (Y.P p).val (l.view G hz)) :
    Reads b x (fun u => d.run K {Availability.scene Y G.sp E p with F := A u.s}) := by
  have e (u : S.Phase β) : untwist (Y.across p u.turn p 0)
      (d.run K (sectorCase Y G E h ⟨p, β, w, u⟩ l)) =
        d.run K {Availability.scene Y G.sp E p with F := A u.s} := by
    let q : S.Visitor := ⟨p, β, w, u⟩
    have one : Y.across p u.turn p 0 = 1 := by
      rw [ComparisonFamily.across, fixed.move p u.turn 0, mul_inv_cancel]
    rw [one, untwist_one, view u.s (q.wet h)]
    simp only [sectorCase, Transport.Scale.focusHead, fixed.spin, Units.val_one, push_one,
      Availability.scene]
  exact funext e ▸ r

/-- **(S2) The output display** at the specialization node, on the original wires `Z₀`: `Y` is
the direct sum immediately before specialization and `G₀` the direct sum of the saturated flags
at zero (trmark 6–18). On the full output tapes, after the same basis transport, the generated
active flag (`G₀` twisted and pushed by the period matrix, kernel included) is the active flag
`F` of the display nominated on `Z₀`, and the quiescent dormant flag of the node is vague-close to
its dormant flag `G` (at the displaced centre the dormant extension columns are only
exponentially close). The markers are a separate condition. The display (14.4) itself lives
after the final restriction and quotient (the central maps, deferred by trmark 7–16), so it names
their result; relating it to `F`, `G` on `Z₀`, and the generation of the output on the actual
spread, are the producer's part. They are not in Lean; this stays an explicit hypothesis. -/
structure OutputDisplay (k β : ★ℝ) (Y : ComparisonFamily S.diagram J) (G₀ : ModuleFlag S.K J)
    (p : S.Pick) (F G : iFlt ℂ J) : Prop where
  active : push (Y.P p).val (G₀.vecScale (S.twist p)) = asFlt ℂ J F
  dormant : ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) (quiescent (Y.H p)) (asFlt ℂ J G)

/-- **The central case near the display.** With the output display and the markers of the
shifted central case, the central case `(scene Y G₀ E p).shift n` of the disk at the still node
is near every case `C` carrying the display exactly (`CentralDisplay`): the active flags agree,
the dormant flags are vague-close, and the gauges are close by the markers. This is the
hypothesis `NearCases … (c + 3) Y` of `DiskCentre.near_probe_centre` and of
`centre_probe_dy_near`, with `n = -b.move (w ^ 2)` as in `local_circle`. -/
theorem OutputDisplay.nearCases {k : ★ℝ} (hk : Huge k) {G₀ : ModuleFlag S.K J} {p : S.Pick}
    {F G : iFlt ℂ J} (o : OutputDisplay k β Y G₀ p F G) {C : Case J} {w : iVec ℝ J}
    (display : JointPlan.DiskCentre.CentralDisplay k C F G w) {n : ★ℤ}
    (markers : Active.Markers k ((Availability.scene Y G₀ E p).shift n)
      (fun j => st (asVec ℝ J w j))) :
    ((Availability.scene Y G₀ E p).shift n).NearCases k β v C := by
  have : Giant (sExp k) := ⟨hk.exp⟩
  refine JointPlan.DiskCentre.nearCases_of_markers hk ?_ ?_ markers display.markers
  · change NearFlags _ (push (Y.P p).val (G₀.vecScale (S.twist p))) C.F
    rw [display.active, o.active]
    exact NearFlags.refl _
  · rw [display.dormant]
    exact o.dormant

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
