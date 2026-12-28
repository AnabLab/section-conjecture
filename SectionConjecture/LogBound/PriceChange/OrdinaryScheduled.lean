import SectionConjecture.LogBound.PriceChange.OrdinarySchedule
import SectionConjecture.LogBound.PriceChange.TerminalPieces
import SectionConjecture.LogBound.PriceChange.TerminalCharge

/-!
# The scheduled steps of one day from the ordinary schedule

Pojunction 146–164 and trmean 81–88. On a day of the installation, the vertices of that
day give the actual path and schedule of the ordinary schedule (`OrdinarySchedule.path`).
Together with the action on the terminal page, the marking side, the certificate that the
raw gates mark the schedule and one priced piece for each step, they make up
`Installation.Scheduled` (`OrdinarySchedule.scheduled`). Its parts are the pieces stored
newest first (`Schedule.partsOfPieces`). If each piece reads its raw gate at a port, the
steps read at that port (`OrdinarySchedule.scheduled_reads`), and the compiled terminal
piece is the ordered product of the pieces (`OrdinarySchedule.scheduled_piece`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count)
open scoped Alphabet Classical Grid

local instance ordinaryScheduledSky : InterpolationSystem := recovery.sky

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open WindowErrors Volume OperandTests
open CostedLists PriceRows MarkedCatalogue FullRows OperandSheets ArchOutput
open ScalarSteps TerminalBudget PadicSchanuel TorusCovariance

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

local notation "mode₀" => Safe.post (transportModes a.c s.orders r 0)
local notation "width₀" l:max => Calendar.width s.orders r (τ l)

namespace OrdinarySchedule

variable {s} (p : s.OrdinarySchedule) {depth : Y → ℕ+}

/-- **The scheduled steps of one day** (pojunction 155–164). The path and schedule are those
of the vertices `z` of the day (`OrdinarySchedule.path`), the raw gates are those of the
marking, and the parts are the priced pieces of the steps, newest first. The field `gate`
is `OrdinarySchedule.path_gate`. -/
def scheduled (l : ℕ) {μ : AbsoluteValue ℂ ℝ} (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (j : Fin (count Γ m i))
    (action : GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) action (p.raw j) arc
      (p.path l z h).2)
    (u : Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l))) :
    s.Scheduled l j K depth where
  shape := p.shape
  order := p.order
  place := μ
  start := z (Fin.last (s.extra + 1))
  stop := z 0
  path := (p.path l z h).1
  action := action
  tag := p.tag
  plan := (p.path l z h).2
  arc := arc
  raw := p.raw j
  gate := p.path_gate l z h j
  marked := marked
  parts := Schedule.partsOfPieces (p.path l z h).2 u

/-- The tags of the schedule of every day are the fixed tags. -/
theorem path_tags (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t)) :
    (p.path l z h).2.tags = p.tags := by
  rw [path, Schedule.ofSteps_tags]

/-- **The steps read at a port** if each piece reads its own raw gate there
(`Schedule.steps_partsOfPieces`). -/
theorem scheduled_reads (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (j : Fin (count Γ m i))
    (action : GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) action (p.raw j) arc
      (p.path l z h).2)
    (u : Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l)))
    {v : Port Y K .arch} (read : ∀ t, (u t).Reads v ((p.raw j (p.tags t)).mat (τ l))) :
    (p.scheduled l z h j action arc marked u).Reads v := by
  refine Schedule.steps_partsOfPieces s.orders r (τ l) a.c (s.terminalPage j) action
    (p.path l z h).2 u marked fun t => ?_
  rw [p.path_tags l z h]
  exact read t

/-- **The compiled terminal piece** of the day is the ordered product of the pieces of the
steps (`Schedule.terminal_fromPieces`). -/
theorem scheduled_piece (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (j : Fin (count Γ m i))
    (action : GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) action (p.raw j) arc
      (p.path l z h).2)
    (u : Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l))) :
    HEq (p.scheduled l z h j action arc marked u).piece (Schedule.fromPieces s.orders r (τ l) u) :=
  Schedule.terminal_fromPieces s.orders r (τ l) a.c (s.terminalPage j) action (p.path l z h).2 u

omit [Fintype Y] in
/-- Equal pieces on equal label types have equal units. -/
private theorem unit_heq {J' K' : Type} [Fintype J'] [Field K'] [NumberField K'] {e' : J' → ℕ+}
    {A A' : Type} [fA : Fintype A] [dA : DecidableEq A] [fA' : Fintype A'] [dA' : DecidableEq A']
    (hA : A = A') {x : Piece K' e' A} {x' : Piece K' e' A'} (h : HEq x x') :
    HEq x.unit x'.unit := by
  subst hA
  obtain rfl := Subsingleton.elim fA fA'
  obtain rfl := Subsingleton.elim dA dA'
  obtain rfl := eq_of_heq h
  rfl

/-- The scheduled steps of one day at every marking, on the common vertices of the day. -/
def steps (l : ℕ) {μ : AbsoluteValue ℂ ℝ} (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (action : ∀ j : Fin (count Γ m i),
      GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : ∀ j, Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) (action j) (p.raw j)
      arc (p.path l z h).2)
    (u : ∀ j : Fin (count Γ m i),
      Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l))) :
    ∀ j, s.Scheduled l j K depth :=
  fun j => p.scheduled l z h j (action j) arc (marked j) (u j)

/-- **The terminal units of the day are the raw terminals** `Schedule.fromPieces` of the
pieces, at every marking. -/
theorem steps_units (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (action : ∀ j : Fin (count Γ m i),
      GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : ∀ j, Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) (action j) (p.raw j)
      arc (p.path l z h).2)
    (u : ∀ j : Fin (count Γ m i),
      Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l))) :
    HEq (s.scheduledUnits (p.steps l z h action arc marked u))
      (fun j => (Schedule.fromPieces s.orders r (τ l) (u j)).unit) := by
  refine Function.hfunext rfl fun j j' hj => ?_
  cases hj
  exact unit_heq (congrArg (fun T : Reg ℕ => T (τ l) × s.terminalPage j (τ l))
    (PriceChange.issuedModes_eq s.orders r s.extra a.c))
    (p.scheduled_piece l z h j (action j) arc (marked j) (u j))

/-- The steps of the day read at a port if every piece reads its own raw gate there. -/
theorem steps_reads (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (action : ∀ j : Fin (count Γ m i),
      GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : ∀ j, Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) (action j) (p.raw j)
      arc (p.path l z h).2)
    (u : ∀ j : Fin (count Γ m i),
      Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l)))
    {v : Port Y K .arch} (read : ∀ j t, (u j t).Reads v ((p.raw j (p.tags t)).mat (τ l))) :
    ∀ j, (p.steps l z h action arc marked u j).Reads v :=
  fun j => p.scheduled_reads l z h j (action j) arc (marked j) (u j) (read j)

omit [Fintype Y] in
/-- **The step costs are covered** by a ramp majorant at the ramp step and a regular
majorant at the other steps (`Path.Covered`, the first form of `TerminalCharge`). -/
theorem scheduled_covered (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (j : Fin (count Γ m i))
    (action : GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) action (p.raw j) arc
      (p.path l z h).2)
    (u : Fin (s.extra + 1) → Piece K depth (Fin (width₀ l) × s.terminalPage j (τ l)))
    {R Q : GrowthBudget K depth} (hramp : (u p.ramp).cost ≤ R)
    (hreg : ∀ t, (u (p.ramp.succAbove t)).cost ≤ Q) :
    (p.scheduled l z h j action arc marked u).Covered R Q := by
  have key (t : Fin (s.extra + 1)) (ht : t ≠ p.ramp) : (u t).cost ≤ Q := by
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ht
    exact hreg t
  have hlen : (p.ramp : ℕ) < (List.ofFn fun t => (u t).cost).length := by
    rw [List.length_ofFn]
    exact p.ramp.isLt
  unfold Scheduled.Covered TerminalBudget.Path.Covered
  refine ⟨(u p.ramp).cost, (List.ofFn fun t => (u t).cost).take p.ramp,
    (List.ofFn fun t => (u t).cost).drop (p.ramp + 1), ?_, hramp, ?_⟩
  · change TerminalBudget.Path.costs _ (Schedule.partsOfPieces (p.path l z h).2 u) = _
    rw [Schedule.costs_partsOfPieces]
    conv_lhs => rw [← List.take_append_drop (p.ramp : ℕ) (List.ofFn fun t => (u t).cost)]
    rw [List.drop_eq_getElem_cons hlen]
    simp only [List.getElem_ofFn, Fin.eta]
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
      simp only [List.getElem_take, List.getElem_ofFn]
      refine key _ fun e => ?_
      have he := congrArg Fin.val e
      simp only [List.length_take] at hn he
      omega
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
      simp only [List.getElem_drop, List.getElem_ofFn]
      refine key _ fun e => ?_
      have he := congrArg Fin.val e
      simp only at he
      omega

omit [Fintype Y] in
/-- **The terminal charge of the day from the pieces** (the first case of `TerminalCharge`;
pojunction 155–164, trchoice 65–107). If every ramp piece costs at most `R`, every other
piece at most `Q`, the growth units of `R` and `Q` lie on the axes `x₁, x₂` and `x₁, t₁`, and
the numeric bound holds, the steps of the day carry the charge `sharedFare s.extra R Q`. -/
theorem steps_terminalCharge [DecidableEq Y] (b : ChartRoute v i Y K (o + n)) (l : ℕ)
    {μ : AbsoluteValue ℂ ℝ} (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (action : ∀ j : Fin (count Γ m i),
      GL p.shape.Wire (ZMod p.order) →* Equiv.Perm (s.terminalPage j (τ l)))
    (arc : Bool)
    (marked : ∀ j, Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) (action j) (p.raw j)
      arc (p.path l z h).2)
    (u : ∀ j : Fin (count Γ m i),
      Fin (s.extra + 1) → Piece K b.p (Fin (width₀ l) × s.terminalPage j (τ l)))
    {R Q : GrowthBudget K b.p} (hramp : ∀ j, (u j p.ramp).cost ≤ R)
    (hreg : ∀ j t, (u j (p.ramp.succAbove t)).cost ≤ Q) (x₁ x₂ t₁ : Y)
    (hR : R.m ≤ TerminalBudget.axes b.p x₁ x₂ (1 + 3 * width₀ l))
    (hQ : Q.m ≤ TerminalBudget.axes b.p x₁ t₁ (1 + 3 * width₀ l)) {R₀ : ℝ}
    (lim : 60 * (b.S x₁ + b.S x₂) / k ^ 9 +
      s.extra * (60 * (b.S x₁ + b.S t₁) / k ^ 9) ≤ R₀) :
    s.TerminalCharge b (p.steps l z h action arc marked u)
      (TerminalBudget.sharedFare s.extra R Q) R₀ :=
  Or.inl ⟨x₁, x₂, t₁, R, Q, rfl, hR, hQ, fun j =>
    p.scheduled_covered l z h j (action j) arc (marked j) (u j) (hramp j) (hreg j), lim⟩

end OrdinarySchedule

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
