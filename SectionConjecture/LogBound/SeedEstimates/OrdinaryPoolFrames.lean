import SectionConjecture.LogBound.SeedEstimates.OrdinaryTreeReplay

/-!
# The ordinary tree on the small discs of a scale

For #2721, doubt 3 of #3672. The analytic tests of `Evaluation.FrameLaws` follow from the
horizontal realization at the scale picks. The centre type is the full dependent sum of
picks and their small discs (in `Type 1`, since a small disc includes its coordinate ring).
Consequently the cost bound is chosen once for all those picks and discs.

This treats the small disc case of the circle argument. For displaced centres one still
needs the actual moving Betti flags, the splitting and cost tests from the spread, and
the corresponding leaf readings (Addendum, "Disk conditions for a generated flag", (D1)–(D5)).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe u w

section Pools

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}

/-- All scale picks and their small discs, before the cost bound is chosen. -/
abbrev Pools (S : Transport.Scale) := Σ p : S.Pick, S.Pool p

/-- The centre map in the small disc case. -/
abbrev poolPick (S : Transport.Scale) : Pools S → S.Pick := Sigma.fst

/-- Betti coordinates of the disc view. The value outside the small disc is unused. -/
def poolFrames (S : Transport.Scale) : NodeFrames S (Pools S) := by
  classical
  intro c I _ _ X F _ z
  exact if hz : InSmallDisc S.Soft z then push (X.P c.1).val (c.2.view F hz)
    else quiescent (X.H c.1)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : ComparisonFamily S.diagram I} {Y : ComparisonFamily S.diagram J}
  {F : ModuleFlag S.K⸨X⸩ I} {G : ModuleFlag S.K⸨X⸩ J}
  {D : S.Pick → GL I (★ℝ)} {E : S.Pick → GL J (★ℝ)} {f : Matrix J I S.K}

/-- The frame at a sampling phase is the Betti image of the actual Laurent view. -/
theorem poolFrames_at (h : S.Good) (c : Pools S) {β : ★ℝ}
    (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    poolFrames S c X F D u.s =
      push (X.P c.1).val (c.2.view F ((⟨c.1, β, w, u⟩ : S.Visitor).wet h)) := by
  simp only [poolFrames, dite_eq_left ((⟨c.1, β, w, u⟩ : S.Visitor).wet h)]

/-- The measured Betti cases here are exactly the small disc cases of `CircleSeed`. -/
theorem pool_bettiCase (h : S.Good) (c : Pools S) {β : ★ℝ}
    (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    bettiCase X (poolFrames S c X F D u.s) D ⟨poolPick S c, β, w, u⟩ =
      sectorCase X F D h ⟨c.1, β, w, u⟩ c.2 := by
  rw [poolFrames_at h c w u]
  rfl

/-- The leaf hypotheses and the output reading specialize to `sectorCase` for the same
labels and source registers. -/
theorem pool_reads_iff (h : S.Good) [FrameIx I]
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {d : Measure S.k β v N b.toValuedLattice} {K : Band}
    {c : Pools S} {w : β ∈ Set.Icc S.b₀ S.b₁} {L : Type} {ph : L → S.Phase β}
    {B : Wire} {x : L → B.Register a} :
    FramedReads (poolPick S) (poolFrames S) b d K c w ph x X F D ↔
      Reads b x (fun j => untwist (X.across c.1 (ph j).turn c.1 0)
        (d.run K (sectorCase X F D h ⟨c.1, β, w, ph j⟩ c.2))) := by
  simp only [FramedReads, pool_bettiCase h]

private theorem pool_cost (h : S.Good) (a : S.HorizontalData X F D) :
    ∃ m, FramedCosts (poolPick S) (poolFrames S) X F D m := by
  obtain ⟨m, budget⟩ := sectorCase_costs h a
  refine ⟨m, ?_⟩
  intro c β w u
  rw [pool_bettiCase h c w u]
  exact budget _ _

private theorem pool_sum (h : S.Good) (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E)
    (c : Pools S) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    poolFrames S c (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) u.s =
      (poolFrames S c X F D u.s).plus (poolFrames S c Y G E u.s) := by
  simp only [poolFrames_at h c w u]
  have wet := (⟨c.1, β, w, u⟩ : S.Visitor).wet h
  have hv : c.2.view (F.plus G) wet = (c.2.view F wet).plus (c.2.view G wet) := by
    simp only [SmallDisc.view_ne _ _ _ u.nonzero]
    exact Loop.Probe.view_plus _ (a.reel ..) (b.reel ..)
  simp only [hv, ComparisonFamily.sum, glSum_val]
  exact push_pair

omit [BandRules M] [AutWorld M] in
private theorem phase_thick (h : S.Good) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁)
    (u : S.Phase β) : Holds (Poly (S.puff β)) u.s⁻¹ := by
  have g := h.puff_gap w
  have : Giant (S.puff β) := ⟨g.upper⟩
  have := h.giant
  change Poly (S.puff _) (cnorm _)
  rw [ComplexAPI.cnorm_inv, u.radius, Transport.Scale.rs, RealAPI.exp_neg, inv_inv]
  exact g.upper.cost.poly

private theorem pool_map (h : S.Good) (a : S.HorizontalData X F D)
    (b : S.HorizontalData Y (F.map (castL f)) E) (hf : X.GoodMap Y f)
    (c : Pools S) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    SplitEpi (Poly (S.puff β)) (poolFrames S c X F D u.s)
      (poolFrames S c Y (F.map (castL f)) E u.s)
      ((X.rat Y f (poolPick S c)).map (Rat.castHom (★ℂ))) := by
  simp only [poolFrames_at h c w u]
  have g := h.puff_gap w
  have : Giant (S.puff β) := ⟨g.upper⟩
  obtain ⟨_, e⟩ := hf.realizes
  refine SplitEpi.act ?_ ((a.sound.P _).relax g.poly) ((b.sound.P _).relax g.poly) (e.P _)
  exact SmallDisc.view_splitEpi c.2 _ u.nonzero g.poly (phase_thick h w u)
    (a.reel ..) a.good b.good rfl

private theorem pool_comap (h : S.Good) (a : S.HorizontalData X (G.comap (castL f)) D)
    (b : S.HorizontalData Y G E) (hf : X.GoodMap Y f)
    (c : Pools S) {β : ★ℝ} (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β) :
    SplitMono (Poly (S.puff β)) (poolFrames S c X (G.comap (castL f)) D u.s)
      (poolFrames S c Y G E u.s)
      ((X.rat Y f (poolPick S c)).map (Rat.castHom (★ℂ))) := by
  simp only [poolFrames_at h c w u]
  have g := h.puff_gap w
  have : Giant (S.puff β) := ⟨g.upper⟩
  obtain ⟨_, e⟩ := hf.realizes
  refine SplitMono.act ?_ ((a.sound.P _).relax g.poly) ((b.sound.P _).relax g.poly) (e.P _)
  exact SmallDisc.view_splitMono c.2 _ u.nonzero g.poly (phase_thick h w u)
    (b.reel ..) a.good b.good rfl

/-- All analytic tests hold simultaneously at every scale pick and small disc for an
evaluation of the ordinary diagram there. -/
theorem Evaluation.pool_laws [Tangent.Current] {System : Type u} {T : OrdinaryTree System}
    {realizes : Realizes S System} [FrameIx I] (ev : Evaluation realizes T X F D)
    (h : S.Good) : ev.FrameLaws (poolPick S) (poolFrames S) := by
  induction ev with
  | fuel ν valid _ _ => exact pool_cost h (h.coat (.fuel valid))
  | plus a b ha hb =>
    exact ⟨ha, hb, pool_sum h (h.coat a.toLReal) (h.coat b.toLReal)⟩
  | map a _ hf hs dg ha =>
    have x := h.coat a.toLReal
    have y := x.map h hf hs dg
    exact ⟨ha, pool_map h x y hf, pool_cost h y⟩
  | comap a _ hf hi dg ha =>
    have y := h.coat a.toLReal
    have x := y.comap h hf hi dg
    exact ⟨ha, pool_comap h x y hf, pool_cost h x⟩
  | reframe _ _ ha => exact ha

end Pools

open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows

/-- Specialization to the full family of small discs. An evaluation of the fixed tree at a
good scale suffices here. The single cost bound of `FramedTransfer` precedes the grid, band,
pick and disc, and the leaf hypotheses concern just the prescribed tagged occurrences. -/
theorem circleReads_pool [Tangent.Current] {System : Type u}
    {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type} {P : Type w} [Core.Fits.{w}]
    (T : OrdinaryTree System) (band : P → Region)
    {sh : T.Code → BlockShape} {A : T.Code → P → PairedData}
    (p : ∀ c π, BlockPage Ib Rb (sh c) (A c π)) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
      ∀ {realizes : Realizes S System} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
        {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
        (ev : Evaluation realizes T X F D),
      FramedTransfer T.recipe band p ev.node (poolPick S) (poolFrames S) X F D := by
  eventually M =>
  intro _ _ S h realizes I _ _ _ X F D ev
  exact ‡(T.circleReads band p) h (poolPick S) (poolFrames S) ev (ev.pool_laws h)

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
