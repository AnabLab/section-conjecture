import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import SectionConjecture.LogBound.SeedEstimates.NoteReadings
import SectionConjecture.LogBound.SeedEstimates.VertexFrames

/-!
# The prescribed geometric leaves of a moving diagram

Proposed interface for #2721, part 5. The packet stage and its coefficient lift
are fixed at the reference picks. A displaced return can be based at its own
complex point. It has no certificate or field-of-definition condition. See
trwindow 26–42, 92–116 and the Addendum, Remark `rem:beyond`.

At a centre the same Betti chart serves every lift in the family. The geometric
notes precede the finite arithmetic change and the final reset.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

universe z v

variable {R P : Type} [CommRing R] [Tangent.Current]
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

section Data

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
  {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
  {X : EstimateFamily i}
  {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v} {pk : Ctr → S.Pick} {measured : Set S.Pick}

/-- The two rays share the certificate, ordered coordinates, marked returns and
specialization of R. Matching the shots allows the packet gauge to vary as in
`shot_regauge`. The two specialized flag identities require the chart calculations.
Only the picks in `measured` need the small return estimate. Every pick still
participates in the marked comparison and the certificate. -/
structure PairLift (u : Stage R P S) (measured : Set S.Pick) (X : EstimateFamily i)
    (H : HodgeEstimate n) (j : P → EmbeddingReturn H.B.D)
    (W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n) where
  e : n.α ≃ i.E
  ordered : Coordinates n e
  pick : S.Pick → X.Step
  marked (p) : ☆((⟨i, X.shot ⬡(pick p)⟩ : Σ a : FI, PointComparison a) =
    ⟨n, H.shot (j ⬡(u.mark p))⟩)
  point : X.Mark
  cost : ℕ
  cert : X.Cert S cost point pick
  sharp : X.Sharp
  low (p) : p ∈ measured → X.ReturnEstimates S (X.landing (pick p))
  a : X.Slope
  b : X.Slope
  first : FormalTransport S.K i.E
  second : FormalTransport S.K i.E
  left : X.ArcInput S pick a first
  right : X.ArcInput S pick b second
  first_eq : first.F = (W S.K u.ψ).F.map (basisMap S.K⸨X⸩ e)
  second_eq : second.F = (V S.K u.ψ).F.map (basisMap S.K⸨X⸩ e)

/-- The paired gauge at the actual displaced landing, in the fixed chart. -/
def pairedGauge (X : EstimateFamily i) (S : Transport.Scale) (y : X.Mark) :
    GL (i.E × i.E) (★ℝ) :=
  let D := asGL ℝ i.E ✧(X.gaugeAt y ⬡(S.C * S.k))
  glTens (D, glDual D)

/-- Uniform analytic inputs for the chosen lifts. The chart fixes the transport
at turn zero. The nilpotent logarithm is already independent of the return in
`HodgeEstimate.shot`. Gauge comparison and the dormant estimate compare the
two centres before the spin. There is no requirement that their periods coincide. -/
structure PairChart (r : PairLift u measured X H j W V) (pk : Ctr → S.Pick) (L : Ctr → Type v) where
  depth : ★ℝ
  limited : Limited depth
  step : ∀ c, L c → X.Step
  a : ∀ c, L c → X.Slope
  b : ∀ c, L c → X.Slope
  ready (c) (l : L c) : ☆(X.Ready (⬡(step c l)).y ⬡depth)
  first_size (c) (l : L c) : ☆(‖⬡(a c l)‖ ≤ Real.exp ⬡depth)
  second_size (c) (l : L c) : ☆(‖⬡(b c l)‖ ≤ Real.exp ⬡depth)
  first_hit (c) (l : L c) : ☆(∃ a₀, (⬡(step c l)).φ ∘ a₀ = ⬡(a c l))
  second_hit (c) (l : L c) : ☆(∃ b₀, (⬡(step c l)).φ ∘ b₀ = ⬡(b c l))
  first : Ctr → AnalyticFrame (Poly S.k) i.E
  second : Ctr → AnalyticFrame (Poly S.k) i.E
  first_pin (c) (l : L c) (s) : InSmallDisc (Poly S.k) s →
    (first c).F s = X.flag (X.visit (X.landing (step c l)) (a c l) s)
  second_pin (c) (l : L c) (s) : InSmallDisc (Poly S.k) s →
    (second c).F s = X.flag (X.visit (X.landing (step c l)) (b c l) s)
  transport (c) (l : L c) :
    ☆((X.shot ⬡(step c l)).tr = (X.shot ⬡(r.pick (pk c))).tr)
  gauge (c) (l : L c) : GaugeClose S.dust (X.duo S r.pick (pk c))
    (pairedGauge X S (X.landing (step c l)))
  dormant (c) (l : L c) {β} : β ∈ Set.Icc S.b₀ S.b₁ →
    ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague S.k β ε)
      (X.flag (X.landing (r.pick (pk c)))) (X.flag (X.landing (step c l)))

/-- The actual data at a fuel occurrence. Only its tag changes when it is installed. -/
structure LeafData (S : Transport.Scale) (Ctr : Type z) (L : Ctr → Type v) where
  ν : FuelNode S Unit
  weight : S.Pick → ModuleFlag (★ℂ) ν.J
  flag : LeafFrame Ctr ν
  displacedWeight : ∀ c, L c → ModuleFlag (★ℂ) ν.J
  displacedGauge : ∀ c, L c → GL ν.J (★ℝ)
  note : ∀ c, L c → ∀ {β : ★ℝ}, S.Phase β → Scale.Sm (ixOf ν.J)

omit [IndexWorld M] in
/-- Certification gives one weight at every mark. A reference gauge only
needs precision on the measured picks. These include every centre, so the
same comparison holds at every displaced lift. -/
theorem PairLift.precision (r : PairLift u measured X H j W V)
    (t : PairChart r pk L) (h : ∀ c, pk c ∈ measured)
    (a : DiscChoices S) [Alcove S.dust] :
    ∃ F : ModuleFlag ℚ i.E, F.Good ∧
      (∀ y, F.vecScale (Rat.castHom (★ℂ)) = X.weight y) ∧
      (∀ p ∈ measured, Matches S.dust (rootK S.k) (F.tensor (dualF F)) (X.duo S r.pick p)) ∧
      ∀ c l, Matches S.dust (rootK S.k) (F.tensor (dualF F))
        (pairedGauge X S (X.landing (t.step c l))) := by
  obtain ⟨F, good, wt, at_p⟩ := (a.perform r.cert).sharp r.sharp
  refine ⟨F, good, wt, fun p hp => at_p p (r.low p hp), ?_⟩
  exact fun c l => (at_p (pk c) (r.low _ (h c))).congr (t.gauge c l)

namespace LeafData

/-- Install exactly the labelled occurrence, keeping the comparison and the entire gauge. -/
def node (a : LeafData S Ctr L) {Tag : Type} (tag : Tag) : FuelNode S Tag :=
  { a.ν with tag := tag }

/-- Both smooth samples use the displaced return, the sector representative and
the actual turn. The weight and gauge at the reference still use the packet return. -/
def pair (r : PairLift u measured X H j W V) (t : PairChart r pk L) : LeafData S Ctr L where
  ν := {
    tag := ()
    J := i.E × i.E
    Y := (X.snap S r.pick).tensor (X.snap S r.pick).dual
    G := r.first.F.tensor (dualF r.second.F)
    E := X.duo S r.pick }
  weight p := let F := X.weight (X.landing (r.pick p))
              F.tensor (dualF F)
  flag c s := ((t.first c).F s).tensor (dualF ((t.second c).F s))
  displacedWeight c l := let F := X.weight (X.landing (t.step c l))
                         F.tensor (dualF F)
  displacedGauge c l := pairedGauge X S (X.landing (t.step c l))
  note c l _ h := Displaced.pairSeed
    ☆(X.note ⬡(t.step c l) ⬡(t.a c l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))
    ☆(X.note ⬡(t.step c l) ⬡(t.b c l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))

/-- Unit, sum, tensor and dual in the exact frames of the seed construction. -/
def unit (S : Transport.Scale) (L : Ctr → Type v) : LeafData S Ctr L where
  ν := { tag := (), J := Unit, Y := ComparisonFamily.unit S.diagram, G := ModuleFlag.jump 0,
         E := 1 }
  weight _ := ModuleFlag.jump 0
  flag _ _ := ModuleFlag.jump 0
  displacedWeight _ _ := ModuleFlag.jump 0
  displacedGauge _ _ := 1
  note _ _ _ _ := ✧(Smooth.unit _)

/-- Direct sum at the prescribed internal index. -/
abbrev sumNote {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    [Fintype J] [DecidableEq J] [FrameIx J] (x : Scale.Sm (ixOf I)) (y : Scale.Sm (ixOf J)) :
    Scale.Sm (ixOf (I ⊕ J)) :=
  ✧(Smooth.sum x y)

def plus (a b : LeafData S Ctr L) : LeafData S Ctr L where
  ν := {
    tag := ()
    J := a.ν.J ⊕ b.ν.J
    Y := a.ν.Y.sum b.ν.Y
    G := a.ν.G.plus b.ν.G
    E := fun p => glSum (a.ν.E p, b.ν.E p) }
  weight p := (a.weight p).plus (b.weight p)
  flag c s := (a.flag c s).plus (b.flag c s)
  displacedWeight c l := (a.displacedWeight c l).plus (b.displacedWeight c l)
  displacedGauge c l := glSum (a.displacedGauge c l, b.displacedGauge c l)
  note c l _ h := sumNote (a.note c l h) (b.note c l h)

def tensor (a b : LeafData S Ctr L) : LeafData S Ctr L where
  ν := {
    tag := ()
    J := a.ν.J × b.ν.J
    Y := a.ν.Y.tensor b.ν.Y
    G := a.ν.G.tensor b.ν.G
    E := fun p => glTens (a.ν.E p, b.ν.E p) }
  weight p := (a.weight p).tensor (b.weight p)
  flag c s := (a.flag c s).tensor (b.flag c s)
  displacedWeight c l := (a.displacedWeight c l).tensor (b.displacedWeight c l)
  displacedGauge c l := glTens (a.displacedGauge c l, b.displacedGauge c l)
  note c l _ h := Displaced.tensSeed (a.note c l h) (b.note c l h)

def dual (a : LeafData S Ctr L) : LeafData S Ctr L where
  ν := {
    tag := ()
    J := a.ν.J
    Y := a.ν.Y.dual
    G := dualF a.ν.G
    E := fun p => glDual (a.ν.E p) }
  weight p := dualF (a.weight p)
  flag c s := dualF (a.flag c s)
  displacedWeight c l := dualF (a.displacedWeight c l)
  displacedGauge c l := glDual (a.displacedGauge c l)
  note c l _ h := Displaced.dualSeed (a.note c l h)

/-- A label may choose any actual lift of this centre, including at a repeated
phase. The chosen lift is common to both rays and all factors of the note. -/
def allowed (a : LeafData S Ctr L) {Tag : Type} (tag : Tag) : Notes Ctr (a.node tag) :=
  fun c _ _ h => Set.range fun l : L c => a.note c l h

end LeafData

/-- Construction of a fuel occurrence from the actual paired chart data and
the operations of its ordinary seed. This has no symbol or reading hypotheses. -/
inductive Supplies (u : Stage R P S) (measured : Set S.Pick)
    (pk : Ctr → S.Pick) (L : Ctr → Type v) :
    {n : FI} → {B : P → PointComparison n} →
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n} →
    Seed R P n B Y → LeafData S Ctr L → Prop
  | pair {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
      {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
      {i : Ix} [Finite i.E] {X : EstimateFamily i}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) :
      Supplies u measured pk L (.pair n H j W V) (.pair r t)
  | unit : Supplies u measured pk L .unit (.unit S L)
  | plus {i j : FI} {X Y F G} {a : Seed R P i X F} {b : Seed R P j Y G}
      {x y : LeafData S Ctr L} (hx : Supplies u measured pk L a x) (hy : Supplies u measured pk L b y) :
      Supplies u measured pk L (.plus a b) (.plus x y)
  | tensor {i j : FI} {X Y F G} {a : Seed R P i X F} {b : Seed R P j Y G}
      {x y : LeafData S Ctr L} (hx : Supplies u measured pk L a x) (hy : Supplies u measured pk L b y) :
      Supplies u measured pk L (.tensor a b) (.tensor x y)
  | dual {i : FI} {X F} {a : Seed R P i X F} {x : LeafData S Ctr L}
      (hx : Supplies u measured pk L a x) : Supplies u measured pk L (.dual a) (.dual x)

/-- Identify the *same* rational flag at each reference pick, each displaced
landing, and in the original ordered Betti basis whenever its weight is given.
Only the gauge comparison at a reference pick requires membership in `measured`.
The condition on Q is the fuel clause of the ordinary strictness calculation. -/
def LeafData.Weights (a : LeafData S Ctr L) (measured : Set S.Pick) (B : P → PointComparison n)
    (W : ModuleFlag ℚ a.ν.J) : Prop :=
  W.Good ∧
  (∀ p, W.vecScale (Rat.castHom (★ℂ)) = a.weight p ∧
    (p ∈ measured → Matches S.dust (rootK S.k) W (a.ν.E p))) ∧
  (∀ c l, W.vecScale (Rat.castHom (★ℂ)) = a.displacedWeight c l ∧
    Matches S.dust (rootK S.k) W (a.displacedGauge c l)) ∧
  ∀ Q : ModuleFlag ℚ n, (∀ p k, (Q.vecScale (Rat.castHom ℂ)) k = (B p).M.W (-k)) →
    ∀ e : n.α ≃ a.ν.J, Coordinates n e → W = Q.map (basisMap ℚ e)

variable {φ : P → R →+* ℂ}

/-- The actual lifted notes are read in the flags assigned to the leaf vertices.
The caller only needs to identify those flags on the consumed circles. -/
def Plan.GeometricNotes (d : Plan φ n B Y) (pk : Ctr → S.Pick)
    (a : d.tree.Code → LeafData S Ctr L) : Prop :=
  let ν := fun i => (a i).node i
  ∃ q : ℕ, ∀ m, q ≤ m → ∀ depth : ℕ, 8 * (depth + 3 : ℕ) ≤ S.C →
    ∀ Φ : d.tree.VertexFrames S Ctr,
      (∀ i c {β} (_ : β ∈ Set.Icc S.b₀ S.b₁) (h : S.Phase β),
        d.tree.leafFlags Φ ν i c h.s = (a i).flag c h.s) →
      ∀ i,
        NoteBounds pk (ν i) (d.tree.leafFlags Φ ν i) ((a i).allowed i) depth m ∧
        ∀ c (l : L c) {β} (w : β ∈ Set.Icc S.b₀ S.b₁) (h : S.Phase β),
          NoteAt pk (ν i) (d.tree.leafFlags Φ ν i) depth m c w h ((a i).note c l h) 1

end Data

/-- **Proposed statement.** The reference picks of one stage suffice. Use an empty
centre type for just the packet calculation. In the application the common vector
and `u.entries d` are used by the arrow calculation, separately from this conclusion.

For the page consumer one must still identify the selected grade at each actual
label with the note at a lift of that centre. `LeafData.allowed` states the precise
range. It does not assert that a prescribed arithmetic page selects such a note.
The displaced splits at internal vertices and the value of the root at zero are
also separate. -/
def Plan.LeafProduction {φ : P → R →+* ℂ} (d : Plan φ n B Y) : Prop :=
  ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale},
    S.Good → Nonempty S.Pick → ∀ (u : Stage R P S) {Ctr : Type z} (pk : Ctr → S.Pick)
      (L : Ctr → Type v), (∀ c, Nonempty (L c)) →
    ∀ measured : Set S.Pick, (∀ c, pk c ∈ measured) →
    ∀ a : d.tree.Code → LeafData S Ctr L,
      (∀ i, Supplies u measured pk L (d.tree.input i).2.seed (a i)) →
      let ν := fun i => (a i).node i
      (∃ x : ∀ i, S.PhaseSection (ixOf (ν i).J), u.leaves d ν x) ∧
      (∀ i, ∃ W, (a i).Weights measured (d.tree.input i).2.shot W) ∧
      d.GeometricNotes pk a

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
