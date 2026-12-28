import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.UniformCost
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Realization
import SectionConjecture.Ported.OAI.FormalDetector

/-!
# Doubt 2: one detector diagram fixed before the scale

Part of #2721 (oai-miner's review, comment 8107064145, section 2: "Does the generated flag give
one finite diagram before the estimates?"). This is the first test, for one genuine fuel leaf
and one central quotient.

**What the exported types record.** `HasPacket` (FlagRealization/Detector.lean) hides the
detector family behind an existential at each scale, and `HasDetectors`, `UniformRealization`
fix only a cost exponent before the scale. So the types alone record only the existence of
witnesses at each scale.

**What the proof constructs.** OAI's `bounded_detectors` unpacks the standard detector family
once, before the mark `s` and even before the order `m`; for a fixed order it fixes `K` and `q`
too, and only the gauge `(g, e)` of the Hodge estimate is chosen at each mark.

* `fixed_template`: that proof with the order of choices made explicit. For each order `m` there
  is one standard Hodge estimate `Y` and one detector datum `w` (base pass, central quotient
  `w.π`, slopes), and at each mark only a gauge `(g, e)`, with the bounds for `regaugeData w g e`.
* `shot_regauge`, `loop_regauge`: the point comparison of `Y`, hence its snapshot at given picks,
  and the base pass and central quotient of the loop do not see the gauge.
* `fixed_packet`: for such a template, at every generic point the internal estimate and detector
  are the transferred regauged `Y`, `w`, and at every later tangent stage (every scale and picks)
  the packet used by `lifts` is built on them: its loop has the base pass and central quotient
  of `w.loop`, its jumps are `w'.give ∘ v`, and its point comparison at every pick is the
  standard `Y.shot` at `w.give (v p)`. Its fuel leaf is the packet's `cert` on `Y'.snap S j'`
  (`Cert.measured`).
* `fixed_detector`: both together, in the form "there exists a diagram, for all later stages".

Not claimed: the gauge `g` is an algebraic matrix chosen at each mark, and `ArcInput.labels` and
the frames see it, so the formal transports are not shown to agree; and only one detector use
is treated, not the induction over the tree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open _root_.OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard
open GrowthBounds
open scoped LaurentSeries

variable [Tangent.Current]

/-- Change the gauge `(g, e)` of a Hodge estimate, keeping every other field. -/
def regauge {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n)
    (g : Matrix n n Y.B.A) (e : n → ℤ) : HodgeEstimate n :=
  { Y with g := g, e := e }

/-- The same detector data (base pass, central quotient, slopes) on the regauged estimate. -/
def regaugeData {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)
    (g : Matrix n.α n.α Y.B.A) (e : n.α → ℤ) : DetectorData X (regauge Y g e) :=
  { j := w.j, π := w.π, u := w.u, t := w.t, dec := w.dec }

/-- The point comparison of a Hodge estimate does not see the gauge. -/
theorem shot_regauge {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n)
    (g : Matrix n n Y.B.A) (e : n → ℤ) (p : EmbeddingReturn Y.B.D) :
    (regauge Y g e).shot p = Y.shot p :=
  rfl

/-- The base pass and the central quotient of the regauged detector are those of `w`. -/
theorem loop_regauge {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)
    (g : Matrix n.α n.α Y.B.A) (e : n.α → ℤ) :
    (regaugeData w g e).loop.j = w.loop.j ∧ (regaugeData w g e).loop.π = w.loop.π :=
  ⟨rfl, rfl⟩

omit [Tangent.Current] in
private lemma rat_abs {d : ℕ} {q : ℚ} (h : HeightBound.withinBound .two d q) : |q| ≤ d := by
  calc
    _ = |(q.num:ℚ)| / q.den := by
      rw [← abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ _), ← abs_div, Rat.num_div_den]
    _ ≤ |(q.num:ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)
    _ ≤ _ := by
      have e : |q.num| ≤ (d : ℤ) := by
        simpa using Int.ofNat_le.mpr (show q.num.natAbs ≤ d from h.1)
      exact_mod_cast e

/-- A single ordinary detector can be estimated on any later window.
The chosen window may change the bound. The gauge height and variation stay fixed. -/
def EveryWindow {n : Type} [Fintype n] [DecidableEq n] (Y : HodgeEstimate n) : Prop :=
  ∀ S : Set Y.B.D.Mark, Window S → ∃ k, CuspEstimate S Y.c Y.q k

/-- **Doubt 2, the fixed template.** OAI's `bounded_detectors` with the order of choices made
explicit: for each detection order `m`, one Hodge estimate `Y` and one detector datum `w` (base
pass `w.j`, central quotient `w.π`, slopes) are chosen before the mark `s`; at each mark only the
gauge `(g, e)` is chosen, and the regauged detector satisfies the bounds there. The proof is
OAI's (DetectorBounds.lean), with the choice of `(g, e)` moved after `s`. -/
theorem fixed_template_windows [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good) [Nonempty X.X.n]
    (gw : DetectorFamily X.X.V) :
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, ∃ (n : FI) (Y : HodgeEstimate n.α) (w : DetectorData X Y),
      EveryWindow Y ∧ ∀ s, ∃ (g : Matrix n.α n.α Y.B.A) (e : n.α → ℤ),
        (regaugeData w g e).SatisfiesBounds m (t.eval m) k s := by
  obtain ⟨E,fd,ι,dec,fin,B,G,b,j,u,t,n,W,c,p,cp,one,hf,econ,pb,hp⟩ := gw
  have periods : UniformPeriod G c :=
    ⟨fun m => (hf m).good, fun m => (hf m).gen, econ.shift, econ.prices, econ.upper,
      audit p (fun m => (hf m).epi) econ.prices hp⟩
  obtain ⟨bill,boundedDetector⟩ := archive X.X hx j G u t p cp one hf econ hp
  let pins := ({0} ∪ (B.poly.support : Set _).image B.poly.coeff) ∪ Set.range G.center
  have : Finite pins := Set.finite_coe_iff.mpr
    (((Set.finite_singleton _).union (B.poly.support.finite_toSet.image _)).union
      (Set.finite_range _))
  let i := IntermediateField.inclusion (show E ≤ _ from j.le)
  obtain ⟨l,hl⟩ := finite_program_depth X.X hx
    (fun z : pins => algebraMap X.X.H.E X.X.H.A (i z.val))
  let k := max l (max (Fintype.card ι) G.cost)
  refine ⟨bill,k,?_⟩
  intro m
  let d := bill.eval m
  let f := boundedDetector m
  obtain ⟨K,kd,q,_,ex,lam⟩ := f.cuspEstimate
  let Y : HodgeEstimate (n m).α := ⟨E,ι,B,G,b,W m,c m,0,0,K,q,region X.X j⟩
  let w : DetectorData X Y := ⟨j,p m,u,t⟩
  refine ⟨n m,Y,w,?_,fun s => ?_⟩
  · intro S hS
    obtain ⟨bound, h⟩ := periods.cuspEstimate hS (.const q)
    exact ⟨bound.eval m, h m⟩
  obtain ⟨g,e,h⟩ := lam (j.lift s)
  refine ⟨g,e,f,h,⟨f.finds.good,ex,h.adapts,h.allowance,kd,f.weight,f.ell⟩,rfl,
    (le_max_left ..).trans (le_max_right ..),
    ⟨f.finds.good.vine f.finds.gen, cp,
      ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..),
      f.rank.trans (le_max_left ..), f.ell.trans (le_max_left ..),?_⟩,?_⟩
  · intro loop hl i j
    exact (rat_abs ((f.loops loop hl).1 i j)).trans
      (by exact_mod_cast le_max_left d k)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ pins, (x:ℂ) = z := by
      rcases hz with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · refine ⟨B.poly.coeff a, Or.inl ?_,rfl⟩
        by_cases ha : B.poly.coeff a = 0
        · left; exact ha
        · right; exact ⟨a,MvPolynomial.mem_support_iff.mpr ha,rfl⟩
      · exact ⟨_,Or.inr ⟨a,rfl⟩,rfl⟩
    exact ⟨_,mono_stage (le_max_left ..) (hl ⟨x,hx⟩),
      (X.X.H.loc s).commutes _⟩


/-- The same fixed template when only the reference sector is needed. -/
theorem fixed_template [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good) [Nonempty X.X.n]
    (gw : DetectorFamily X.X.V) :
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, ∃ (n : FI) (Y : HodgeEstimate n.α) (w : DetectorData X Y),
      ∀ s, ∃ (g : Matrix n.α n.α Y.B.A) (e : n.α → ℤ),
        (regaugeData w g e).SatisfiesBounds m (t.eval m) k s := by
  obtain ⟨t, k, h⟩ := fixed_template_windows X hx gw
  refine ⟨t, k, fun m => ?_⟩
  obtain ⟨n, Y, w, _, marks⟩ := h m
  exact ⟨n, Y, w, marks⟩

/-- An internal gauge matrix for the fixed estimate `Y`. -/
abbrev Gauge [M : World] {n : FI} (Y : HodgeEstimate n.α) := ★(Matrix n.α n.α Y.B.A)

/-- Internal gauge labels. -/
abbrev Labels [M : World] (n : FI) := ★(n.α → ℤ)

/-- Internal detector systems over an internal system and estimate family. -/
abbrev DetectorLoop [M : World] (Z : InternalSystem) {n : Ix} (Y : EstimateFamily n) :=
  ★(DetectorSystem Z Y)

/-- The packets on a standard template `(n, Y, w)` at order `m` and cost `d`. At every generic
point `s`, after choosing only the gauge `(g, e)`, the internal estimate `Y'` is the regauged `Y`,
the internal detector `w'` is the regauged `w`, and `w'` satisfies the bounds at `s`. At every
later tangent stage (every scale `S`, picks `v`) the packet used by `lifts` is built on `Y'` and
`L` with `L = w'.loop`, whose base pass and central quotient are those of the standard `w.loop`;
its jumps are `w'.give ∘ v`, and at every pick its point comparison (hence `Y'.snap`) is the
standard `Y.shot` at `w.give (v p)`. -/
def PacketsOn {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)
    (m d : ℕ) : Prop :=
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] (s : Head ☆X),
      ∃ (g : Gauge Y) (e : Labels n) (Y' : EstimateFamily ☆n) (w' : InternalDetector ☆X Y'),
        ☆(Y' = regauge Y g e) ∧ ☆(HEq w' (regaugeData w g e)) ∧ w'.SatisfiesBounds m d s ∧
        ∀ {S : Transport.Scale} {v : S.Pick → Jump ☆X} {t : Test S ☆X},
          TangentStage S ☆X s v t →
          ∀ {d₀ : ℕ}, (m = 0 → d ≤ d₀) →
            ∃ (_ : Finite (Ix.E ☆n)) (L : DetectorLoop ☆X Y') (e' : ℕ)
              (A : Coeff S.K (Ix.E ☆n)) (C : Matrix (Ix.E ☆n) (Ix.E ☆n) S.K)
              (F : ModuleFlag S.K (Ix.E ☆n)) (G : S.K → ModuleFlag S.K⸨X⸩ (Ix.E ☆n)),
              ☆(L = w'.loop) ∧ ☆(HEq L.j w.loop.j) ∧ ☆(HEq L.π w.loop.π) ∧
              (∀ p, ☆(Y'.shot ⬡(w'.give (v p)) = Y.shot (w.give ⬡(v p)))) ∧
              Packet s v t d₀ m Y' L (w'.give ∘ v) e' A C F G

/-- **Doubt 2, first test: the packet on the fixed template.** A standard template whose
regauged detector satisfies the bounds at every mark gives the packets `PacketsOn`. -/
theorem fixed_packet [HodgeMetric.Rules] {X : SystemData} {n : FI} {Y : HodgeEstimate n.α}
    (w : DetectorData X Y) {m d k : ℕ}
    (hw : ∀ s, ∃ g e, (regaugeData w g e).SatisfiesBounds m d k s) : PacketsOn w m d := by
  unfold PacketsOn
  eventually M =>
  intro _ _ s
  have hs : ☆(∀ s, ∃ (g : Matrix n.α n.α Y.B.A) (e : n.α → ℤ),
      (regaugeData w g e).SatisfiesBounds m d k s) := by
    transfer
    exact hw
  obtain ⟨g, e, hge⟩ : ∃ (g : Gauge Y) (e : Labels n),
      ☆((regaugeData w g e).SatisfiesBounds m d k s) := by
    transfer [hs]
    exact hs s
  obtain ⟨Y', hY⟩ : ∃ Y' : EstimateFamily ☆n, ☆(Y' = regauge Y g e) := by
    transfer
    exact ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : InternalDetector ☆X Y', ☆(HEq w' (regaugeData w g e)) := by
    transfer [hY]
    subst hY
    exact ⟨_, HEq.rfl⟩
  have sb : w'.SatisfiesBounds m d s := by
    refine ⟨(k : ★ℕ), standard_natCast k, ?_⟩
    rw [‡(natCast_fixed m), ‡(natCast_fixed d), ‡(natCast_fixed k)]
    transfer +merge [hY, hw', hge]
    subst hY
    obtain rfl := eq_of_heq hw'
    exact hge
  refine ⟨g, e, Y', w', hY, hw', sb, fun {S v t} c d₀ eq => ?_⟩
  have cr := ‡costCriterion
  obtain ⟨fn, L, e', A, C, F, G, hL, P⟩ :=
    ‡SectionConjecture.Ported.OAI.FormalDetector.packet_on cr sb c eq
  refine ⟨fn, L, e', A, C, F, G, ?_, ?_, ?_, fun p => ?_, P⟩
  · transfer [hL]
    exact hL
  · transfer [hL, hY, hw']
    subst hY
    obtain rfl := eq_of_heq hw'
    rw [hL]
    rfl
  · transfer [hL, hY, hw']
    subst hY
    obtain rfl := eq_of_heq hw'
    rw [hL]
    rfl
  · unfold InternalDetector.give
    transfer +merge [hY, hw']
    subst hY
    obtain rfl := eq_of_heq hw'
    rfl

/-- **Doubt 2, first test, in the form "there exists a diagram, for all later stages".** For each
detection order `m` there is one standard Hodge estimate `Y` on the wires `n` and one detector
datum `w` (base pass, central quotient, slopes), chosen before the world, the generic point, the
scale and the picks, such that at every mark a regauged `w` satisfies the bounds and every later
packet is built on the transferred regauged template (`PacketsOn`). -/
theorem fixed_detector [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good) [Nonempty X.X.n]
    (gw : DetectorFamily X.X.V) :
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, ∃ (n : FI) (Y : HodgeEstimate n.α) (w : DetectorData X Y),
      (∀ s, ∃ g e, (regaugeData w g e).SatisfiesBounds m (t.eval m) k s) ∧
        PacketsOn w m (t.eval m) := by
  obtain ⟨t, k, h⟩ := fixed_template X hx gw
  refine ⟨t, k, fun m => ?_⟩
  obtain ⟨n, Y, w, hw⟩ := h m
  exact ⟨n, Y, w, hw, fixed_packet w hw⟩

end SectionConjecture.LogBound.SeedCategory
