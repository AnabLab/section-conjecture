import SectionConjecture.LogBound.CatalogueLevels.IssuedCharts
import SectionConjecture.LogBound.CatalogueLevels.PhysicalReplica

/-!
# The original lift and window at each issued position

Trchoice 348–425 and Proof-PrescribedRows §§8–9. Identify the
marking and the window after both permutations, including the
case where the numbering of the copies differs on the two sides.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

local notation "A" => Request h d × Test

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n}

open MeasuredFlags

variable {m : ℕ} {Y : Type} [Fintype Y]
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a p₀ e X (allowance σ B))
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (p₀ := p₀) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open UnitGrid Realization

local notation "Q₀" => groups R s b φ
local notation "Q₁" => copied R s b φ
local notation "copies" => (fun ν => WindowCopies.common (s.positive ν) (alt ν))
local notation "slots" => copiedSlot R s b φ
local notation "L" => (fun ν => s.L ν (alt ν))
section Data

variable [HasFullValueGroup] {j D : ℕ} {r : Reports v} (P : ℕ → Flags.Presentation)
  (t : ℝ) (receivers : Lists p h d u.cloud (u.ok m))
  (v₀ : ∀ l ν, Torus p (receivers.dim l ν)) (ν : Request h d)
  (pairs : ∀ j₁, Pair r.book sel u m j j₁ D σ)



/-- At the short length keep the signed programs themselves, their
receiver comparison, and the calibrated source in the same order.
The lift label is fixed by the chart, even at discarded samples. -/
structure WindowReading where
  g : Flags.Transport
  copy : WindowCopies D g.arc.n
  pr : ∀ z, OperandTests.Physical copy (pairs z) receivers v₀ ν
  pt : ∀ z, OperandTests.Points (pr z).receiver
  src : ∀ z, MarkedSource (Q₀ (ν, z)) m (angle v.stage.setup sel u j) (X ν z) (pr z).source (σ / 2) (allowance σ B)
  lift : ∀ z (l : Fin (count (Γ i) n (ν, z))), (src z).lift l = (entry (Γ i) n (ν, z) l).1
  common : ∀ z, z ≠ .H → (src z).e = (src .F).e
  close : ∀ z, (pt z).Close (OperandTests.compiled _) σ
  display : ∀ z, SignalReadings.Displays g z (pt z)
  cold : ∀ z yy, dist (g.arc.atlas yy).cold (g.arc.reference z yy) ^ 2 =
    RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
      RaySizes.energy ((P i).registers.reference z) (2 * ((P i).s + 4))

namespace WindowReading

variable {R s b φ P t receivers v₀ ν pairs}
  (w₀ : WindowReading (r := r) R s b φ P t receivers v₀ ν pairs)


omit [Fintype Y] in
/-- Compare the two original permutations on the entire physical
population, before multiplying any frequencies by the copy count. -/
theorem same_index (z : Test) (hz : z ≠ .H) (l : Fin w₀.g.arc.n) :
    (w₀.src z).index l = (w₀.src .F).index l := by
  let := R.inhabited
  refine (w₀.lift z _).trans (Eq.trans ?_ (w₀.lift .F _).symm)
  change (entry (Γ i) n (ν, z) (s.order (ν, z) ((w₀.src z).e l)).1).1 =
    (entry (Γ i) n (ν, .F) (s.order (ν, .F) ((w₀.src .F).e l)).1).1
  rw [w₀.common z hz]
  exact physicalOrder_lift (Γ i) n (s.size (ν, z)) (s.size (ν, .F)) _

omit [Fintype Y] in
/-- Each original lift occurs at the complete marking degree. -/
theorem counts (z : Test) (γ : Γ i) :
    (Finset.univ.filter fun l => (w₀.src z).lift l = γ).card = (n ν z : ℕ) := by
  have h : (w₀.src z).lift = fun l => (entry (Γ i) n (ν, z) l).1 := funext (w₀.lift z)
  rw [h]
  exact Plant.index_card (n ν z) γ

variable {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}

set_option maxHeartbeats 400000 in
include w₀ in
/-- Use the original plant readings at every lift. Only the comparison
with the rank distance is restricted to the good population. -/
theorem marked (he : D = WindowCopies.length (s.L ν)) (hv : receivers.Chosen j v₀)
    (hg : ∀ z γ, γ ∈ G i → |X ν z γ - x i γ (Reference.probe ν z)| ≤ allowance σ B / 2)
    (hb : ∀ z γ, |X ν z γ| ≤ B) :
    ∃ (g : Flags.Transport) (h₀ : g.arc.n = D),
      MarkedTests P k t G x (σ / 2) (allowance σ B) (allowance σ B / 2) B i receivers
        v₀ ν g (h₀.symm ▸ pairs) (copied R s b φ) (angle v.stage.setup sel u j) := by
  subst D
  refine ⟨w₀.g.pad w₀.copy, rfl, ?_⟩
  unfold copied
  exact MarkedTests.of_copies (g := w₀.g) (Q := groups R s b φ)
    (N := fun ν => WindowCopies.length (s.L ν))
    (fun ν _ => WindowCopies.common (s.positive ν) (alt ν)) w₀.copy pairs hv w₀.pr w₀.pt
    (X ν) w₀.src w₀.close w₀.display w₀.cold (w₀.counts .F) (w₀.counts .H)
    w₀.same_index hg hb

end WindowReading

end Data

variable (place : Reverse.Place p) (r : Reports v) (P : ℕ → Flags.Presentation)
  (t : ℝ) (G : ∀ i, Set (Γ i)) (x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ)
  (price : ℕ → Request h d → Test → ℝ)
  (receivers : Lists p h d u.cloud (u.ok m))

/-- Screen on the original physical book even when the analytic
copy order is unrelated to the arithmetic order. -/
theorem paid_menu
    (hb : ∀ ν, (∀ z γ, γ ∈ G i →
        |X ν z γ - x i γ (Reference.probe ν z)| ≤ allowance σ B / 2) ∧
      (∀ z γ, |X ν z γ| ≤ B))
    (live : ∀ j, (∀ c, Flags.rms ((Q₀ c).read (angle v.stage.setup sel u j)) <
          allowance σ B / 4 / 2) →
        (∀ᶠ l in u.cloud, u.ok m l j) →
        let _ := place.valuation
        ∃ M : Menu r sel u d m j σ,
          (∀ ν z, M.Rp ν z = signal ((k i : ℝ) ^ 2) m) ∧
          ∀ c : M.Cell, c.n = (fun ν => WindowCopies.length (s.L ν)) ∧
            (∀ l ∈ c.S, c.W = price (sel (u.index l))) ∧
            ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
              Nonempty (WindowReading (r := r) R s b φ P t receivers v₀ ν (c.pair ν))) :
    PricedMenu (k := k) (i := i) (v := v) (u := u) (sel := sel) place r P t G x m σ B
      (fun ν => WindowCopies.length (s.L ν)) price (copied R s b φ) receivers := by
  intro j hj hs
  let _ := place.valuation
  have good : ∀ c, Flags.rms ((Q₀ c).read (angle v.stage.setup sel u j)) <
      allowance σ B / 4 / 2 :=
    fun c => ((Q₀ c).rms_pad (copies c.1) _).symm.trans_lt (hj c)
  obtain ⟨M, hr, data⟩ := live j good hs
  refine ⟨M, hr, fun c => ⟨(data c).1, (data c).2.1, ?_⟩⟩
  intro v₀ hv ν
  obtain ⟨test⟩ := (data c).2.2 v₀ hv ν
  exact test.marked (congrFun (data c).1 ν) hv (hb ν).1 (hb ν).2

/-- The order used by `MarkedSource.pad` at the cell length. It is
the given arithmetic order on the source followed by the chart copy
permutation. It may be different on the arc. -/
def slotOrder (c : A) {J : ℕ} (perm : Fin J ≃ Fin (L c.1))
    (copy : WindowCopies (WindowCopies.length (s.L c.1)) J) :=
  copy.matching (WindowCopies.common (s.positive c.1) (alt c.1)) perm

/-- Project through the actual source permutation to both the
original marking and its window. Neither copy order needs to be the
lexicographic one. -/
theorem slotOrder_read (c : A) {J : ℕ} (perm : Fin J ≃ Fin (L c.1))
    (copy : WindowCopies (WindowCopies.length (s.L c.1)) J)
    (l : Fin (WindowCopies.length (s.L c.1))) :
    let t := (Q₁ c).order (slotOrder s c perm copy l)
    let y := s.order c (perm (copy.index l))
    (slots c t.1, t.2) = (entry (Γ i) n c y.1, y.2) := by
  let B := WindowCopies.common (s.positive c.1) (alt c.1)
  have h : B.index (slotOrder s c perm copy l) = perm (copy.index l) :=
    copy.index_matching B perm l
  refine Prod.ext ?_ ?_
  · exact (copiedSlot_order R s b φ c _).trans
      (congrArg (fun j => entry (Γ i) n c (s.order c j).1) h)
  · exact congrArg (fun j => (s.order c j).2) h

section Link
variable [HasFullValueGroup] {j : ℕ} {r : Reports v} {P : ℕ → Flags.Presentation}
  {t : ℝ} {receivers : Lists p h d u.cloud (u.ok m)}
  {v₀ : ∀ l ν, Torus p (receivers.dim l ν)} {ν : Request h d}
  {pairs : ∀ j₁, Pair r.book sel u m j j₁ (WindowCopies.length (s.L ν)) σ}
  (W : WindowReading (r := r) R s b φ P t receivers v₀ ν pairs)

/-- Read the whole marked fibre and the window of the actual source
at the matched arithmetic slot. The program order is the one used
for its source price. -/
theorem WindowReading.slot (z : Test) (l : Fin (WindowCopies.length (s.L ν))) :
    let t := (Q₁ (ν, z)).order (slotOrder s (ν, z) (W.src z).e W.copy l)
    let y := (W.src z).order (W.copy.index l)
    (slots (ν, z) t.1, t.2) = (entry (Γ i) n (ν, z) y.1, y.2) :=
  slotOrder_read R s b φ (ν, z) (W.src z).e W.copy l

/-- The geometric distance at that slot uses exactly this original
lift, even if the index is absent from the rank comparison. -/
theorem WindowReading.slot_lift (z : Test) (l : Fin (WindowCopies.length (s.L ν))) :
    let t := (Q₁ (ν, z)).order (slotOrder s (ν, z) (W.src z).e W.copy l)
    (slots (ν, z) t.1).1 = (W.src z).index (W.copy.index l) :=
  (congrArg (fun y => y.1.1) (W.slot R s b φ z l)).trans (W.lift z _).symm

end Link

end
end SectionConjecture.LogBound.Plant.Readings
