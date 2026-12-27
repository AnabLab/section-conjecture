import SectionConjecture.LogBound.LocalSplitting.FullLists
import SectionConjecture.LogBound.LocalSplitting.StoredMatch

/-!
# The receiver matching on the whole fibre, with the roots fixed once per success

Doubt 4b (#3672), after oai-miner's rulings on #2721 (chit #380483, #380626, #381899, #382155).
At each live success, before the order of the operands and the strike, fix the embedding, the
receiver time, the actual entries, their truncations and the time and error roots on the named
axes, zero error allowed (`RootData`; trperiod 935–943, trradius 386–395,
Proof-InternalSpecialization §1). The cusp root order is the exponent of each level's own chart.

The actual count runs over every lift and over all factors of the joint sheet algebra. An outer
bijection pairs the arc lifts with the common lifts, as `Interpolation.compare_divisions` gives
it. At each paired lift and level the full lists of sheets at each vertex are matched by
`exists_full_matching`, one vertex at a time (`LevelWitness`). These matchings are assembled by
`Equiv.piCongrRight` over the vertices and the levels and by `Equiv.sigmaCongr` over the lifts,
keeping the window (`SuccessWitness`). Along each walk the assembled matching is read at the
visited vertices; vertices may repeat or be missed, and repeated visits get the same deck element.
This gives the hypothesis of `frozenUnit_moving_spec`, hence equal frozen units of the matched
stored point gates.

Nothing here depends on the order, the strike, the shared tuple or the fill. No equality of error
radii is used and no last gates occur.

Premises left to the producer of the witnesses (oai-miner, chit #383300):
1. Liveness on the used cells.
2. The fixed marking convention: one marked chart per level, frozen at the designated seed
   centre. The full lists are the underlying maps of the moving sections, with their base
   identities at the two actual centres `qa`, `qb`; the two `MarkedChart` or `Marking` objects
   are not identified.
3. The shared seed: the seed route and markings (`r`, `γS` of `walk_frozen`) are the same on
   both sides.
4. Deck changes fixed before the matching are absorbed into the full lists, simultaneously for
   all visits, windows, strikes and directions; deck changes chosen later act by the same
   elements on both sides, as in `arcWalk` and `commonWalk` (basischange 10–28).

* `RootData`: the data fixed once per success.
* `LevelWitness`: one paired lift at one level; `LevelWitness.ρ`, `LevelWitness.spec_ρ`: the
  matching at one vertex; `LevelWitness.matching`: the matching of the level.
* `LevelWitness.walk_spec`, `LevelWitness.walk_frozen`: the matching read along a walk.
* `SuccessWitness`: all lifts and levels of one success; `SuccessWitness.ρ`,
  `SuccessWitness.lists`, `SuccessWitness.forward_eq`.
* `PricePlan.WindowPrograms.successListsOf`, `realizes_successListsOf`: the receiver lists of
  the witnesses at the live successes, and a physical matching realizing them.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch FullRows FourierGates PadicSchanuel.LocalWeights TateSeeds

/-- **The data fixed once per success** (trperiod 935–943, trradius 386–395;
Proof-InternalSpecialization §1). The embedding `σ`; the time axis and the error axes `A` of the
arc calculation and the common axes `B`; the receiver time `θ`, the actual entries and their
truncations; the assigned roots `a` (time power `θ`, error powers actual minus truncated entries,
so zero error gives zero roots). None of these depends on the order of the operands, the strike,
the shared tuple or the fill. The cusp root order is not fixed here: it is the exponent `M.e` of
the chart of each level. -/
structure RootData (p : ℕ) [Fact p.Prime] where
  /-- The time and error axes of the arc calculation. -/
  A : Type
  /-- The common axes. -/
  B : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  [fB : Fintype B]
  [dB : DecidableEq B]
  /-- The embedding. -/
  σ : qbar →+* ℂ_[p]
  /-- The time axis. -/
  time : A
  /-- The root orders on the time and error axes. -/
  order : A → ℕ+
  /-- The receiver time. -/
  θ : ℂ_[p]
  /-- The actual entries. -/
  actual : A → ℂ_[p]
  /-- Their truncations. -/
  trunc : A → ℂ_[p]
  /-- The assigned roots on the time and error axes. -/
  a : A → ℂ_[p]
  pow_time : a time ^ (order time : ℕ) = θ
  pow_error : ∀ x, x ≠ time → a x ^ (order x : ℕ) = actual x - trunc x

attribute [instance] RootData.fA RootData.dA RootData.fB RootData.dB

/-- **One paired lift at one level** (Proof-MarkedFibres, "Equality of germs and weights";
Proof-InternalSpecialization §1). The marked chart of the level, the arc centre `qa` of the arc
lift and the common centre `qb` of the paired common lift, the substitutions `s`, `s'` with the
inputs of `spec_base_eq` at the roots of `R`, an auxiliary nonzero common tuple, and at each
vertex the full lists of sheets over the two centres, each list with its own enumeration. Both
lists use the root order `M.e` of the chart of the level. At the actual data the cusp
polynomial is `X` at the cusp and `0` elsewhere (`TraceCharts.sampledVertex`). -/
structure LevelWitness {p : ℕ} [Fact p.Prime] (R : RootData p) where
  /-- The bottom data. -/
  S : Bottom
  /-- The marked chart. -/
  M : MarkedChart S
  /-- The chart coordinates. -/
  U : Coords S
  /-- The arc centre. -/
  qa : S.A →+* qbar
  /-- The common centre. -/
  qb : S.A →+* qbar
  /-- The arc substitution. -/
  s : Subst U.Var (R.A ⊕ R.B) qbar
  /-- The common substitution. -/
  s' : Subst U.Var R.B qbar
  hm : s.moved = s'.moved
  hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)
  hnone : none ∉ s.moved
  hU : ∀ j, some j ∈ s.moved → spec R.σ R.a (s.U (some j)) =
    HahnSeries.C (R.σ (qb (U.u j)) - R.σ (qa (U.u j))) + up R.σ (s'.U (some j))
  hkept : ∀ j, some j ∉ s.moved → qa (U.u j) = qb (U.u j)
  hlift : ∀ x, (spec R.σ R.a (s.run (U.baseSeries qa x))).coeff 0 = R.σ (qb x)
  /-- The auxiliary nonzero common tuple. -/
  b₀ : R.B → ℂ_[p]
  hb₀ : ∀ y, b₀ y ≠ 0
  /-- The vertices. -/
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  /-- The vertex centres. -/
  c : V → S.A
  /-- The cusp polynomials. -/
  cusp : V → Polynomial qbar
  /-- The full arc list at each vertex. -/
  La : V → Type
  /-- The full common list at each vertex. -/
  Lb : V → Type
  [fLa : ∀ v, Fintype (La v)]
  [fLb : ∀ v, Fintype (Lb v)]
  [nLa : ∀ v, Nonempty (La v)]
  [nLb : ∀ v, Nonempty (Lb v)]
  /-- The arc sheets at each vertex. -/
  Fa : ∀ v, FullList M U qa (fun _ : Fin 1 => c v) (fun _ => cusp v) M.e (La v)
  /-- The common sheets at each vertex. -/
  Fb : ∀ v, FullList M U qb (fun _ : Fin 1 => c v) (fun _ => cusp v) M.e (Lb v)
  hγ : ∀ v x i f, (Fa v).γ x i f ∈ s.Rooted
  hγ' : ∀ v x i f, (Fb v).γ x i f ∈ s'.Rooted
  hconv₀ : ∀ v x i f, RunConv s R.σ (Sum.elim R.a b₀) ((Fa v).γ x i f)

namespace LevelWitness

attribute [instance] fV dV fLa fLb nLa nLb

variable {p : ℕ} [Fact p.Prime] {R : RootData p} (w : LevelWitness R)

/-- The bijection of the full lists at one vertex (`exists_full_matching`). -/
@[irreducible] def ρ (v : w.V) : w.La v ≃ w.Lb v :=
  (exists_full_matching R.σ R.a w.U w.qa w.qb (fun _ => w.c v) (fun _ => w.cusp v) w.M.e w.s
    w.s' w.hm w.hι w.hnone (w.Fa v) (w.Fb v) (w.hγ v) (w.hγ' v) w.hU w.hkept w.hlift w.hb₀
    (w.hconv₀ v)).choose

/-- Every arc sheet specializes to its matched common sheet. -/
theorem spec_ρ (v : w.V) (x : w.La v) (i : Fin 1) (f : w.M.F.A) :
    spec R.σ R.a (substMarking w.s ((w.Fa v).γ x i) (w.hγ v x i) f) =
      up R.σ (substMarking w.s' ((w.Fb v).γ (w.ρ v x) i) (w.hγ' v (w.ρ v x) i) f) := by
  unfold ρ
  exact (exists_full_matching R.σ R.a w.U w.qa w.qb (fun _ => w.c v) (fun _ => w.cusp v) w.M.e
    w.s w.s' w.hm w.hι w.hnone (w.Fa v) (w.Fb v) (w.hγ v) (w.hγ' v) w.hU w.hkept w.hlift w.hb₀
    (w.hconv₀ v)).choose_spec.1 x i f

/-- The matching of the level: one sheet at every vertex, matched vertex by vertex. -/
def matching : (∀ v, w.La v) ≃ (∀ v, w.Lb v) :=
  Equiv.piCongrRight w.ρ

theorem matching_apply (x : ∀ v, w.La v) (v : w.V) : w.matching x v = w.ρ v (x v) := rfl

variable {l : ℕ} (pr : Fin (l + 1) → w.V) (g : w.V → w.M.G)

/-- The arc markings along a walk `pr`, re-marked by the deck elements `g` of the visited
vertices (as `TraceCharts.sampledRoute`). Vertices may repeat or be missed. -/
def arcWalk (x : ∀ v, w.La v) (j : Fin (l + 1)) : w.M.F.A →+* Puiseux w.U.Var qbar :=
  w.M.F.push (g (pr j)) ((w.Fa (pr j)).γ (x (pr j)) 0)

/-- The common markings along the same walk, with the same deck elements. -/
def commonWalk (y : ∀ v, w.Lb v) (j : Fin (l + 1)) : w.M.F.A →+* Puiseux w.U.Var qbar :=
  w.M.F.push (g (pr j)) ((w.Fb (pr j)).γ (y (pr j)) 0)

theorem arcWalk_rooted (x : ∀ v, w.La v) (j : Fin (l + 1)) (f : w.M.F.A) :
    w.arcWalk pr g x j f ∈ w.s.Rooted :=
  w.hγ _ _ _ _

theorem commonWalk_rooted (y : ∀ v, w.Lb v) (j : Fin (l + 1)) (f : w.M.F.A) :
    w.commonWalk pr g y j f ∈ w.s'.Rooted :=
  w.hγ' _ _ _ _

/-- **The matching read along a walk.** At every visit the arc marking of `x` specializes to the
common marking of `matching x`. This is the hypothesis `hspec` of `frozenUnit_moving_spec`. -/
theorem walk_spec (x : ∀ v, w.La v) (j : Fin (l + 1)) (f : w.M.F.A) :
    spec R.σ R.a (substMarking w.s (w.arcWalk pr g x j) (w.arcWalk_rooted pr g x j) f) =
      up R.σ (substMarking w.s' (w.commonWalk pr g (w.matching x) j)
        (w.commonWalk_rooted pr g (w.matching x) j) f) :=
  w.spec_ρ (pr j) (x (pr j)) 0 _


/-- **Equal frozen units along a walk** (`frozenUnit_moving_spec`). Take the arc family `x` and
the common family `matching x` along one walk with the same deck elements. Allow any template,
shears and seed, and any leaf tuples permitted there, with the time and error axes at the roots
of `R`. Then the frozen units of the two stored point gates agree. -/
theorem walk_frozen [HasFullValueGroup] {n d : ℕ} [NeZero n] [NeZero d] {L : Type} [Fintype L]
    [DecidableEq L] (τ : w.M.G → Equiv.Perm L) (D m : ℕ) (shear : Fin (l + 1) → Equiv.Perm L)
    {J J' K K' LS H P Q : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    [Field K] [Field K'] [NumberField K] [NumberField K'] [Fintype LS] [DecidableEq LS]
    [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (E : LocalPriceExtension p) {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω n) (US : Coords w.S)
    (ρS : w.M.G → Equiv.Perm LS) (DS mS : ℕ) (r : Route w.S LS) (γS : r.Markings w.M US)
    (hγS : ∀ i y, (γS i).1 y ∈ (fibre US).Rooted)
    (eM : Pump.Hub n d ((L × Bool × Fin D) × (LS × Bool × Fin DS)) × H ≃ P)
    (τP : Equiv.Perm P) (rel : Q ≃ P) {js jc : J} (hj : js ≠ jc) (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) {js' jc' : J'} (hj' : js' ≠ jc') (φ' : K' →+* qbar) {ζ' : K'}
    (h' : IsPrimitiveRoot ζ' d) (hζ : R.σ (φ ζ) = R.σ (φ' ζ')) (x : ∀ v, w.La v)
    {ψM : R.A ⊕ R.B ↪ J} {ψM' : R.B ↪ J'} {y : J → ℂ_[p]} {y' : J' → ℂ_[p]}
    (ha : ∀ x, y (ψM (.inl x)) = R.a x) (hb : ∀ i, y (ψM (.inr i)) = y' (ψM' i))
    (hsA : ∀ x, ψM (.inl x) ≠ js) (hcA : ∀ x, ψM (.inl x) ≠ jc)
    (hs : ∀ i, ψM (.inr i) = js ↔ ψM' i = js') (hc : ∀ i, ψM (.inr i) = jc ↔ ψM' i = jc')
    (hconv : ∀ i f, RunConv w.s R.σ (y ∘ ψM) (w.arcWalk pr g x i f))
    (hconv' : ∀ i f, RunConv w.s' R.σ (y' ∘ ψM') (w.commonWalk pr g (w.matching x) i f))
    {ψS : Unit ↪ J} {ψS' : Unit ↪ J'} (hyS : y ∘ ψS = y' ∘ ψS')
    (hsS : ∀ i, ψS i = js ↔ ψS' i = js') (hcS : ∀ i, ψS i = jc ↔ ψS' i = jc')
    (hS : AbsoluteM R.σ (y ∘ ψS) (seedGate ρS DS mS r γS hγS).val)
    {e : J → ℕ+} {e' : J' → ℕ+} {t : GrowthBudget K e} {t' : GrowthBudget K' e'} :
    let X := PointLeaf.moving n d w.s τ D m shear (w.arcWalk pr g x) (w.arcWalk_rooted pr g x)
      US ρS DS mS r γS hγS ψM ψS eM τP
    let X' := PointLeaf.moving n d w.s' τ D m shear (w.commonWalk pr g (w.matching x))
      (w.commonWalk_rooted pr g (w.matching x)) US ρS DS mS r γS hγS ψM' ψS' eM τP
    Stored φ t (X.gate js jc n d φ h) →
    Stored φ' t' (X'.gate js' jc' n d φ' h') →
    let G := X.point js jc n d φ h
    let G' := X'.point js' jc' n d φ' h'
    ∀ (k₁ : AbsoluteM (R.σ.comp φ) y G.val) (k₂ : AbsoluteM (R.σ.comp φ) y G.inv)
      (k₁' : AbsoluteM (R.σ.comp φ') y' G'.val) (k₂' : AbsoluteM (R.σ.comp φ') y' G'.inv),
      frozenUnit E (R.σ.comp φ) y rel G k₁ k₂ =
        frozenUnit E (R.σ.comp φ') y' rel G' k₁' k₂' :=
  frozenUnit_moving_spec τ D m shear E R.σ hω US ρS DS mS r γS hγS eM τP rel hj φ h hj' φ' h'
    hζ w.s w.s' (w.arcWalk_rooted pr g x) (w.commonWalk_rooted pr g (w.matching x))
    (w.walk_spec pr g x) ha hb hsA hcA hs hc hconv hconv' hyS hsS hcS hS

end LevelWitness

/-- **All lifts and levels of one success** (Proof-InternalSpecialization §1; joint sheet
algebra over the levels and vertices, `TraceCharts.sampledSheet`). The data `R` fixed once; the
arc lifts `Oa` and the common lifts `Ob` with the outer pairing `pair` (as
`Interpolation.compare_divisions` gives it); the levels `Λ`; at each common lift `o` and level
`l` the level witness pairing `o` with the arc lift `pair.symm o`; and the orders of the `m`
actual positions over all lifts, levels and vertices, window last. -/
structure SuccessWitness (p : ℕ) [Fact p.Prime] (m : ℕ) where
  /-- The data fixed once. -/
  R : RootData p
  /-- The arc lifts. -/
  Oa : Type
  /-- The common lifts. -/
  Ob : Type
  /-- The outer pairing of the lifts. -/
  pair : Oa ≃ Ob
  /-- The levels. -/
  Λ : Type
  /-- The level witnesses, indexed by the common lift. -/
  level : Ob → Λ → LevelWitness R
  /-- The number of windows. -/
  windows : ℕ
  /-- The common order of the actual positions. -/
  oa : Fin m ≃ (Σ o : Ob, ∀ l v, (level o l).Lb v) × Fin windows
  /-- The arc order of the actual positions. -/
  ob : Fin m ≃ (Σ o : Oa, ∀ l v, (level (pair o) l).La v) × Fin windows

namespace SuccessWitness

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (w : SuccessWitness p m)

/-- The full arc list: an arc lift and an arc sheet at every vertex of every level. -/
abbrev Arc : Type := Σ o : w.Oa, ∀ l v, (w.level (w.pair o) l).La v

/-- The full common list: a common lift and a common sheet at every vertex of every level. -/
abbrev Common : Type := Σ o : w.Ob, ∀ l v, (w.level o l).Lb v

/-- **The assembled matching**: the outer pairing of the lifts, and over each paired lift the
matchings of all levels, vertex by vertex. -/
def ρ : w.Arc ≃ w.Common :=
  Equiv.sigmaCongr w.pair fun o => Equiv.piCongrRight fun l => (w.level (w.pair o) l).matching

theorem ρ_apply (o : w.Oa) (x : ∀ l v, (w.level (w.pair o) l).La v) :
    w.ρ ⟨o, x⟩ = ⟨w.pair o, fun l => (w.level (w.pair o) l).matching (x l)⟩ := rfl

/-- The receiver lists of the witness. -/
def lists : TorusLevels.PricePlan.WindowPrograms.ReceiverLists m :=
  ofMatching w.ρ w.windows w.oa w.ob

/-- **The negative arrays agree after `forward`.** Suppose that at every element of the full arc
list and every window the arc array is the common array at the matched element and the same
window, as `LevelWitness.walk_frozen` gives it on the walks of that window. Then the arc array
read at `forward i` is the common array at `i`. -/
theorem forward_eq {X : Type} (arc : w.Arc × Fin w.windows → X)
    (common : w.Common × Fin w.windows → X) (h : ∀ x v, arc (x, v) = common (w.ρ x, v))
    (i : Fin m) : arc (w.ob (w.lists.forward i)) = common (w.oa i) :=
  arrays_forward w.ρ w.windows w.oa w.ob arc common h i

end SuccessWitness

end SectionConjecture.LogBound.LocalSplitting

/-! ## The receiver lists of the witnesses at the live successes -/

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance fixedRootsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes


variable {a}

/-- **The receiver lists of the witnesses.** At each live success a witness fixes the data
before the order and the strike, over all lifts and levels; the lists are those of its assembled
matching. -/
def successListsOf
    (Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
      Success cloud (a.rows.series pool) j (n := n) z → Prop)
    (wit : ∀ j n hn ν y z hz, Live j n hn ν y z hz →
      LocalSplitting.SuccessWitness p (a.len n j ν y)) : a.SuccessLists pool cloud where
  Live := Live
  lists j n hn ν y z hz h := (wit j n hn ν y z hz h).lists

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- One physical matching realizes the lists of the witnesses at every live success, for both
orders and every strike. -/
theorem realizes_successListsOf
    (Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
      Success cloud (a.rows.series pool) j (n := n) z → Prop)
    (wit : ∀ j n hn ν y z hz, Live j n hn ν y z hz →
      LocalSplitting.SuccessWitness p (a.len n j ν y)) :
    ∃ φ : a.Matching pool cloud, (successListsOf Live wit).Realizes φ :=
  matching_of_lists _

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
