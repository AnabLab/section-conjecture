import SectionConjecture.LogBound.TorusLevels.IssuedCells

/-!
# The receiver order and physical price of any matched cell

Proof-PrescribedRows §§3, 7–9 and trchoice 351. First fix the original
lengths on the retained cloud and the receiver order at any chosen
rotation, then take the menu and any cell. Cancel the positive
marking count to recover the physical window count at
the same index as the issued price. Only the number of stacked rows of
the chosen operands is needed for this price check. The two comparisons
of the signed trials are separate obligations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Counterexample.Coordinates.Prepared
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres PriceRows Scales
attribute [local instance] Packet.ground Packet.tower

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
local instance cellPriceSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples Schanuel Schanuel.Presentation Schanuel.Pairing

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

open Volume Flags RecoveredTables Prescribed.Strikes
attribute [local instance] finite

variable {g P} {a : g.WindowPrograms P d Y}
  {j N : ℕ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  (φ : a.Matching pool cloud) {sel : ℕ → ℕ}
  (u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome)
  (j₀ : ℕ) (L : Request (2 * f.π.a) d → a.alts j → ℕ)

/-- The original receiver order transported to the stable lengths,
with no reference to a strike menu, cell or repetition. -/
def ordersAt (l : ℕ) (ho : u.ok j l j₀) (hn : a.start j ≤ sel (u.index l))
    (hfix : a.len (sel (u.index l)) j = L) :
    ∀ ν y, Equiv.Perm (Fin (L ν y)) :=
  fun ν y => congrFun (congrFun hfix ν) y ▸
    φ j _ hn ν y (sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀)
      (MarkedCatalogue.success ho)

/-- At this rotation the same order works for all later menus. Only
the length table and the given matching rule have to be fixed. -/
theorem fixed_orders :
    ∃ ρ : ∀ ν y, Equiv.Perm (Fin (L ν y)), ∀ᶠ l in u.cloud,
      ∀ ho hn hf, ordersAt φ u j₀ L l ho hn hf = ρ := by
  classical
  apply Ultrafilter.eventually_exists_iff.mp
  refine Eventually.of_forall fun l => ?_
  by_cases hh : u.ok j l j₀ ∧ a.start j ≤ sel (u.index l) ∧ a.len (sel (u.index l)) j = L
  · exact ⟨ordersAt φ u j₀ L l hh.1 hh.2.1 hh.2.2, fun _ _ _ => rfl⟩
  · exact ⟨fun _ _ => Equiv.refl _, fun ho hn hf => (hh ⟨ho, hn, hf⟩).elim⟩

variable {u j₀ L} {η : ℝ}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}

/-- Read the chosen H alternative from the orders fixed before the
menu. This identifies both the issued alignment and the unpadded
observations used by `physicalTest` for both directions and every strike. -/
theorem fixed_arc_trials {ρ : ∀ ν y, Equiv.Perm (Fin (L ν y))}
    (hρ : ∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt φ u j₀ L l ho hn hf = ρ)
    (hp : ∀ ν y, 0 < L ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L)
    (e : (s₀.menu hr hsel hok hsq hf).Cell) :
    ∀ᶠ l in u.cloud, ∃ hl : l ∈ e.S, ∀ ν,
      alignment e hl ν .H (a.padded φ) = (copies e hp hL ν .H).lift (ρ ν (s₀.alt ν .H)) ∧
      ∀ dir (x : (s₀.mesh ν .H).mesh.Q),
        alignedTrial φ e ν .H L dir x l =
          (trial e ν .H L dir x l).matchReceiver (ρ ν (s₀.alt ν .H)) := by
  classical
  filter_upwards [show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, hL, hρ] with l hl hfix ho
  refine ⟨hl, fun ν => ?_⟩
  have h : physicalOrder φ e (L₀ := L) ν .H l = ρ ν (s₀.alt ν .H) := by
    have hb : l ∈ e.S ∧ a.len (sel (u.index l)) j = L ∧ LogBound.Test.H = .H :=
      ⟨hl, hfix, rfl⟩
    rw [physicalOrder, dite_eq_left hb]
    exact congrFun (congrFun (ho ((s₀.menu hr hsel hok hsq hf).ok l (e.live hl))
      (e.live hl).2.choose hfix) ν) (s₀.alt ν .H)
  constructor
  · rw [alignment_eq φ e hp hL ν .H hl hfix, h]
  · intro dir x
    rw [alignedTrial, h]

end WindowPrograms

namespace packetCounts

open Construction ProgramModes Volume

variable {g P} {hi : g.threshold ≤ i} {z : Regime}
  {V : Calendars r.window.toBand g.depth (r.round.k i) z}
  {T : ProgramTerms (2 * f.π.a) d g.Active} {b₀ : TraceBounds f.π.a} {C₀ : ℝ}
  (x : (g.packetCounts P hi V T).Gates P b₀ Y) (ht : b₀.Ready w.w r E D B U.W t i C₀)
  (hc : C₀ ≤ g.env.C) (hpr : x.Prices)
  {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
variable {x ht hc hpr} {s₀ : (x.programs ht hc hpr).rows.Strikes j η}
  {hr : (x.programs ht hc hpr).rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud ((x.programs ht hc hpr).rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : (x.programs ht hc hpr).rows.start j ≤ n,
    ∀ z, Success cloud ((x.programs ht hc hpr).rows.series pool) j (n := n) z →
      s₀.Fits hr c₀ n hn}

variable {L : Request (2 * f.π.a) d → g.Active → ℕ}
  {α β : Type} {M P₁ D₁ : ℕ}

set_option maxHeartbeats 400000 in
/-- The only length data required are the stable raw lengths and the
order of the selected physical group. The number of copies in the menu
does not enter the price. -/
theorem cell_price_at_order (e : (s₀.menu hr hsel hok hsq hf).Cell)
    (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test) {y : g.Active}
    (hy : s₀.alt ν k₀ = y)
    (hL : ∀ᶠ l in u.cloud, (g.packetCounts P hi V T).len (sel (u.index l)) j = L)
    (hm : (T.marks j ν y : ℕ) = M) (o : Fin (L ν y) ≃ Fin M × Fin P₁)
    (f₁ f₂ : Term α)
    (rows : ∀ᶠ l in u.cloud, (T.rows (sel (u.index l)) j ν y k₀ : ℕ) =
      Fintype.card (FullRows.Rows f₁ f₂)) :
    e.W ν k₀ = Output.Family.weight f₁ f₂ P₁ := by
  subst y
  obtain ⟨l, hl, hfix, hrows⟩ :=
    ((show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem).and (hL.and rows)).exists
  let y : g.Active := s₀.alt ν k₀
  let n := sel (u.index l)
  have hcard : L ν y = M * P₁ := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr o
  have hp : (((V y.1).raw j).window n : ℕ) = P₁ := by
    apply Nat.mul_left_cancel (T.marks j ν y).pos
    exact (congrFun (congrFun hfix ν) y).trans (hcard.trans (congrArg (· * P₁) hm.symm))
  have h := (cell_weight e ν k₀ hl).1
  change e.W ν k₀ = ((T.rows n j ν y k₀ : ℕ) : ℝ) *
    ((((V y.1).raw j).window n : ℕ) : ℝ) at h
  change (T.rows n j ν y k₀ : ℕ) = Fintype.card (FullRows.Rows f₁ f₂) at hrows
  rw [hp, hrows] at h
  exact h

/-- The `same` and `price` inputs of `WindowPrograms.physicalTest` for
the original cell underlying any receiver matching. The two operands
may use different alphabets and orderings of the physical positions.
To check the row count for an indexed branch use `register.rows` and
`Instructions.ordered` at that branch. -/
theorem matched_prices {ψ : (x.programs ht hc hpr).rows.Alignment pool cloud}
    (c : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell)
    (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test) {y : g.Active}
    (hy : s₀.alt ν k₀ = y)
    (hL : ∀ᶠ l in u.cloud, (g.packetCounts P hi V T).len (sel (u.index l)) j = L)
    (hm : (T.marks j ν y : ℕ) = M)
    (recv : Fin (L ν y) ≃ Fin M × Fin P₁) (src : Fin (L ν y) ≃ Fin M × Fin D₁)
    (f₁ f₂ : Term α) (x₁ x₂ : Term β)
    (rows : ∀ᶠ l in u.cloud, (T.rows (sel (u.index l)) j ν y k₀ : ℕ) =
      Fintype.card (FullRows.Rows f₁ f₂))
    (hs : Fintype.card (FullRows.Rows f₁ f₂) = Fintype.card (FullRows.Rows x₁ x₂)) :
    Output.Family.weight f₁ f₂ P₁ = Output.Family.weight x₁ x₂ D₁ ∧
    (WindowPrograms.unmatchedCell (a := x.programs ht hc hpr) c).W ν k₀ =
      Output.Family.weight f₁ f₂ P₁ := by
  let e := WindowPrograms.unmatchedCell (a := x.programs ht hc hpr) c
  have h₁ := cell_price_at_order e ν k₀ hy hL hm recv f₁ f₂ rows
  have h₂ := cell_price_at_order e ν k₀ hy hL hm src x₁ x₂
    (rows.mono fun _ h => h.trans hs)
  exact ⟨h₁.symm.trans h₂, h₁⟩

end packetCounts
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
