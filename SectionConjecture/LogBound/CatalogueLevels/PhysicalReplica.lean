import SectionConjecture.LogBound.CatalogueLevels.MarkedReplica
import SectionConjecture.LogBound.RecoveredTables.CopiedTests

/-!
# A native replica from the physical lengths of the issued rows

Proof-PrescribedRows §§7–9 and Proof-NativePanel §4. Fix the grouped charts,
the issued lengths and the receiver lists before the phase. On a successful
cloud cell the receiver may use its own copy enumeration. Compare the two
programs on the physical windows of one alternative, retaining the full
geometric readings even on discarded lifts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open Hubs UnitGrid Realization
open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights PeriodBounds
open MeasuredFlags ProductDisks RecoveredTables PassiveWindows
open scoped Classical

variable {Bm : Model} {h d q N m : ℕ} {v : RowLaws.Batch Bm h N q}
  {r : Reports v} {sel : ℕ → ℕ}
  {u : (v.stage.T.retain sel).experiment.Outcome} {z : Regime}
  {p : ℕ} [Fact p.Prime] {i : ℕ} {place : Reverse.Place p}
  {Γ : ℕ → Type} {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t : ℝ}
  {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
  {σ B : ℝ} {X : Request h d → Test → Γ i → ℝ}

section Cell

variable [HasFullValueGroup] {n j : ℕ} {ν : Request h d}
  {receivers : Lists p h d u.cloud (u.ok m)}
  {v₀ : ∀ l ν, Torus p (receivers.dim l ν)}
  {Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d}

/-- The physical comparison on one cell and one request. Use the same transport
and receiver copy enumeration at all five tests. Only the original markings,
their frequencies and the original cold references are tested here. -/
def PhysicalTests (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ)
    (X : Request h d → Test → Γ i → ℝ) (B : ℝ)
    (receivers : Lists p h d u.cloud (u.ok m)) (v₀ : ∀ l ν, Torus p (receivers.dim l ν))
    (ν : Request h d) (pairs : ∀ a, Pair r.book sel u m j a n σ)
    (Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d) : Prop :=
  ∃ (g : Flags.Transport) (e : WindowCopies n g.arc.n)
    (pr : ∀ a, OperandTests.Physical e (pairs a) receivers v₀ ν)
    (y : ∀ a, OperandTests.Points (pr a).receiver)
    (w : ∀ a, MarkedSource (Q (ν, a)) m (angle v.stage.setup sel u j) (X ν a)
      (pr a).source (σ / 2) (allowance σ B)) (c₀ c₁ : ℕ),
    (∀ a, (y a).Close (OperandTests.compiled _) σ) ∧
    (∀ a, SignalReadings.Displays g a (y a)) ∧
    (∀ a yy, dist (g.arc.atlas yy).cold (g.arc.reference a yy) ^ 2 =
      RaySizes.raw (k i) ((k i : ℝ) / 2) t (m + 4) *
        RaySizes.energy ((P i).registers.reference a) (2 * ((P i).s + 4))) ∧
    (∀ b, (Finset.univ.filter ((w .F).lift · = b)).card = c₀) ∧
    (∀ b, (Finset.univ.filter ((w .H).lift · = b)).card = c₁) ∧
    (∀ a, a ≠ .H → ∀ l, (w a).index l = (w .F).index l)

/-- The forced length of the issued cell suffices. No identification of the
receiver and source copy numberings is needed. -/
theorem PhysicalTests.marked {pairs : ∀ a, Pair r.book sel u m j a n σ}
    (hp : PhysicalTests (r := r) (Γ := Γ) (i := i) P k t X B receivers v₀ ν pairs Q)
    {length : Request h d → ℕ} (b : ∀ ν a, WindowCopies (length ν) (Q (ν, a)).n)
    (hn : length ν = n) (hv : receivers.Chosen j v₀)
    (hg : ∀ a c, c ∈ G i → |X ν a c - x i c (Reference.probe ν a)| ≤ allowance σ B / 2)
    (hb : ∀ a c, |X ν a c| ≤ B) :
    ∃ (g : Flags.Transport) (h₀ : g.arc.n = n),
      MarkedTests P k t G x (σ / 2) (allowance σ B) (allowance σ B / 2) B i receivers
        v₀ ν g (h₀.symm ▸ pairs) (fun a => (Q a).pad (b a.1 a.2))
        (angle v.stage.setup sel u j) := by
  subst n
  obtain ⟨g, e, pr, y, w, _, _, hy, hd, hs, hc, ha, hi⟩ := hp
  exact ⟨g.pad e, rfl, MarkedTests.of_copies b e pairs hv pr y (X ν) w hy hd hs hc ha hi hg hb⟩

end Cell

/-- A paid physical book at one successful replica. The issued length must
agree on every cell, as given by `WindowPrograms.issued_length` applied to
the unmatched cell. The private receiver units follow the choice of cell. -/
def PhysicalReplica (place : Reverse.Place p) (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m : ℕ)
    (P : ℕ → Flags.Presentation) (k : ℕ → ℕ) (t : ℝ) (i : ℕ)
    (X : Request h d → Test → Γ i → ℝ) (σ B : ℝ) (z : Regime) : Prop :=
  ∃ Q : Request h d × Test → Grouped z (((k i) ^ 2 : ℕ) : ℝ) v.stage.B.d,
    (∀ a b, BoundaryCosts.Cost.Paid ((Q a).v b)
      (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d))) ∧
    ∃ length : Request h d → ℕ, (∀ ν a, Nonempty (WindowCopies (length ν) (Q (ν, a)).n)) ∧
    ∃ receivers : Lists p h d u.cloud (u.ok m),
      ∀ j, (∀ a, rms ((Q a).read (angle v.stage.setup sel u j)) < allowance σ B / 4 / 2) →
      (∀ᶠ l in u.cloud, u.ok m l j) →
      let _ := place.valuation
      ∃ M : Menu r sel u d m j σ,
        (∀ ν a, M.Rp ν a = signal ((k i : ℝ) ^ 2) m) ∧
        ∀ e : M.Cell, (∀ ν, length ν = e.n ν) ∧
          ∀ v₀, receivers.Chosen j v₀ → ∀ ν,
            PhysicalTests (r := r) (Γ := Γ) (i := i) P k t X B receivers v₀ ν (e.pair ν) Q

variable [∀ i, Fintype (Γ i)] {ω : Population Γ}

/-- Pay and screen phases on the original book. Copy all charts before
choosing the phase, then use the cells of its issued menu at that phase. -/
theorem PhysicalReplica.native
    (hp : PhysicalReplica (Γ := Γ) place r sel u m P k t i X σ B z)
    (hσ : 0 < σ) (hB : 0 ≤ B)
    (hu : ∀ b, ω.weight i b = (Fintype.card (Γ i) : ℝ)⁻¹)
    (hb : ∀ ν, (∀ a c, c ∈ G i → |X ν a c - x i c (Reference.probe ν a)| ≤
      allowance σ B / 2) ∧ (∀ a c, |X ν a c| ≤ B)) :
    NativeReplica place r sel u m P k t ω G x i σ B z := by
  obtain ⟨Q, hc, length, hw, receivers, hd⟩ := hp
  let b := fun ν a => (hw ν a).some
  refine NativeReplica.of_menu hσ hB hu (fun a => (Q a).pad (b a.1 a.2))
    (fun a => (Q a).paid_pad (b a.1 a.2) (hc a)) receivers ?_
  intro j hj hok
  let _ := place.valuation
  have hq : ∀ a, rms ((Q a).read (angle v.stage.setup sel u j)) < allowance σ B / 4 / 2 := by
    intro a
    exact ((Q a).rms_pad (b a.1 a.2) _).symm.trans_lt (hj a)
  obtain ⟨M, hm, he⟩ := hd j hq hok
  refine ⟨M, hm, fun e v₀ hv ν => ?_⟩
  exact ((he e).2 v₀ hv ν).marked b ((he e).1 ν) hv (hb ν).1 (hb ν).2

end
end SectionConjecture.LogBound.JointInputs
