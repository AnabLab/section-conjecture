import SectionConjecture.LogBound.TorusLevels.InternalRows
import SectionConjecture.LogBound.Hubs.IndexedRows

/-!
# The receiver list before the choice of phase

Trchoice 407–425 and trsync 165–176. At a replica take the union
over alternatives, both orders and the full strike mesh. The common
projection for each test is unchanged by the order, sign or strike.
At H include only the negative rows of the internal expansion.
-/

set_option autoImplicit false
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
  {b : c.Prepared o.I.u} {f : b.Fixed} {covers₁ : ℕ} {r : Stages f covers₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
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
local instance internalListLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes Hubs

/-- On any day past the starting point, record the exact internal
row. Use the marked slots on the lower cover for every variable. -/
def hubAt (pool : Fountain p) {n : ℕ} (hn : a.start j ≤ n)
    (key : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d)
    (z : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) n)
    (sign : Bool) (v : Fin (a.len n j key.ν key.alt)) :
    Row p ((g.params i P).ordinary + (g.params i P).privateDim) :=
  let rows := a.internalRows hn key z.1.1.2.1
  let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
    (a.internalLevel hn key) sign
  letI : Nonempty ((rows.suite sign).Q v) := ⟨Sum.inl none⟩
  test.row v rows.slot (P.atReceiver w.w d (g.params i P) z key.ν)

variable {a} {sel : ℕ → ℕ}
  (u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome)
variable (widths : ℕ → (Request (2 * f.π.a) d) → ℕ) (hpos : ∀ l ν, 0 < widths l ν)
variable (covers : ∀ j₀ l, u.ok j l j₀ → ∀ ν, LogBound.Test → a.alts j →
    RootCover p ((g.params i P).ordinary + (g.params i P).privateDim) (widths l ν))

local notation "day₀" l:max => sel (u.index l)

/-- The finite index set can be empty before the start. It makes no
reference to successful menus, the selected alternative or a chosen tuple. -/
abbrev HubIndex (l : ℕ) (ν : Request (2 * f.π.a) d) :=
  Σ _ : PLift (a.start j ≤ day₀ l),
    Σ key : {k : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d // k.ν = ν},
      {s : Bool // s = false ∨ key.val.test ≠ .H} ×
        Fin (a.len (day₀ l) j key.val.ν key.val.alt)

/-- The row on a successful day of a fixed rotation. -/
def hubEntry (j₀ l : ℕ) (ν : Request (2 * f.π.a) d) (ho : u.ok j l j₀)
    (k : HubIndex (j := j) u l ν) : CoveredRow p (widths l ν) :=
  let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
  ⟨_, a.hubAt pool k.1.down k.2.1.val z k.2.2.1.val k.2.2.2,
    covers j₀ l ho ν k.2.1.val.test k.2.1.val.alt⟩

/-- One list simultaneously serves all the later strike menus. -/
def internalLists : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j) :=
  Hubs.Lists.ofRows u.free widths hpos (fun j₀ l ν ho =>
    Family.indexed (hubEntry u widths covers j₀ l ν ho))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The chosen alternative at either order occurs literally with
its prescribed projection. -/
theorem internalLists_mem {j₀ l : ℕ} (ho : u.ok j l j₀)
    (hn : a.start j ≤ day₀ l) (key : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d)
    (sign : Bool) (hs : sign = false ∨ key.test ≠ .H) (v : Fin (a.len (day₀ l) j key.ν key.alt)) :
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
    ∃ b, ((internalLists u widths hpos covers).family j₀ l key.ν ho).entry b =
      ⟨_, a.hubAt pool hn key z sign v, covers j₀ l ho key.ν key.test key.alt⟩ :=
  Family.indexed_mem (hubEntry u widths covers j₀ l key.ν ho)
    ⟨⟨hn⟩, ⟨key, rfl⟩, ⟨sign, hs⟩, v⟩

variable {u widths}
  (x₀ : ∀ l ν, UnitGrid.Torus p (widths l ν))
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)
  (sign dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q)
  (v : Fin (L₀ ν (s₀.alt ν k₀))) (actual : ℕ → ℝ)

/-- The only numerical identity needed on the receiver program is
at the point of this row over the selected tuple. -/
def ReadsInternal : Prop :=
  ∀ᶠ l in u.cloud, ∀ (hl : l ∈ e.S) (hf : a.len (day₀ l) j = L₀) (ho : u.ok j l j₀),
    let key := s₀.presc ν k₀ dir q
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
    let len := congrFun (congrFun hf ν) (s₀.alt ν k₀)
    let r₀ := a.hubAt pool (e.live hl).2.choose key z sign (Fin.cast len.symm v)
    actual l = r₀.limit ((covers j₀ l ho ν k₀ key.alt).lower (x₀ l ν))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Match both numerical readings to the very same registered entry. -/
theorem internal_match (hL : ∀ᶠ l in u.cloud, a.len (day₀ l) j = L₀)
    (hs : sign = false ∨ k₀ ≠ .H)
    (hread : ReadsInternal covers x₀ e ν k₀ sign dir q v actual) :
    Signed.Matched (internalLists u widths hpos covers) j₀ x₀ ν
      (fun l => if sign then (trial e ν k₀ L₀ dir q l).receiver.plus v
               else (trial e ν k₀ L₀ dir q l).receiver.minus v) actual := by
  filter_upwards [hL, show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, hread] with l hf hl hr ho
  let key := s₀.presc ν k₀ dir q
  let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
  let hn := (e.live hl).2.choose
  let rows := a.internalRows hn key z.1.1.2.1
  let len := congrFun (congrFun hf ν) (s₀.alt ν k₀)
  have hm := internalLists_mem u widths hpos covers ho hn key sign hs (Fin.cast len.symm v)
  refine Hubs.Family.limits hm (x₀ l ν) ?_ (hr hl hf ho)
  cases sign
  · exact trial_receiver_minus_bestLimit e ν k₀ hl hf dir q v rows.slot rows.slot.injective
  · exact trial_receiver_plus_bestLimit e ν k₀ hl hf (hs.resolve_left (by decide))
      dir q v rows.slot rows.slot.injective

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
