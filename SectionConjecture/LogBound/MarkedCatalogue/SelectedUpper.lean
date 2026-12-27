import SectionConjecture.LogBound.MarkedCatalogue.PrescribedKeys
import SectionConjecture.LogBound.ValuedWindow.Joint
import SectionConjecture.LogBound.MarkedCatalogue.CloudLead
import SectionConjecture.LogBound.SignedSamples.PadPrices

/-!
# The receiver specialization before repeating the windows

Sections 23.4–5 and Proof-InternalSpecialization §§7–8. Keep the
original coefficients, time marking and shared roots. Compute the
excess from the actual time coordinate. Carry the receiver evaluation
over both the copying map and the length equality of the selected cell.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

namespace MarkedCatalogue

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
attribute [local instance] MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {w P d v R} [HasFullValueGroup] {pool : Fountain p}
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {box : DenseValueField} {L : LocalPriceExtension p} {M H : ℕ} {q A : ℝ}


open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

open Construction Planning OperandTests

variable {D₀ N h : ℕ} {ρ : Prescribed w P d v R D₀} {a : RowAssembly.Cloud w P d v R N}

/-- A specialization on the original lead block. The actual evaluation
uses its own label, request embedding and receiver charge. No comparison
with a finite report or price cap is assumed. -/
structure Specialization (g : FiveData w P v R n j h q A)
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (ν : Request (2 * f.π.a) d)
    (hl : h = H) (y : Terms H) (u : UnitGrid.Torus p M) (Q : Finset ℚ) (C : ℝ) where
  len : ℕ
  copies : WindowCopies h len
  block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim)
  written : g.lead z.1.1.2.1 = block.pad copies
  level : v.Λ
  weight : v.weight level = (r.round.k i : ℝ) ^ g.α
  gates : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν)
  θ : ℂ_[p]
  corr : block.L → ℂ_[p]
  x : block.L → ℂ_[p]
  roots : gates.Roots g.α θ corr x
  ne : θ ≠ 0
  low : block.S gates.time / (r.round.k i : ℝ) ^ g.α ≤ -Real.log ‖θ‖
  high : -Real.log ‖θ‖ ≤ block.S gates.time / (r.round.k i : ℝ) ^ g.α + g.rate
  corrections : ∀ l ∈ gates.errors,
    ‖corr l‖ ≤ Real.exp (-(block.S l / (r.round.k i : ℝ) ^ g.α))
  wind : block.L → ℕ
  slot : block.L → Fin M
  box : DenseValueField
  extension : LocalPriceExtension p
  evaluation : ∀ l, (block.rows (copies.index l)).PositiveAt q box extension
    ((z.1.1.2.2.2 ν).comp block.ι) x wind slot
    (Parameters.atCharge (decode _ (z.1.2.2 ν level)) (congrArg (· * tick n) weight))
    u (y.plus (finCongr hl l))

namespace Prescribed

variable {hr : ρ.LossReads pool a}

/-- Use the actual observation at the address supplied by the mesh.
Read off the row numbering from the copies stored with the gates. -/
theorem atRoots_of_specialization (hn : ρ.start j ≤ n)
    (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H)
    (hl : ρ.len n j e.ν = H) {y : Terms H} {u : UnitGrid.Torus p M}
    (hz : Success a (ρ.series pool) j z)
    (b : Specialization (ρ.five n j hn e he) z e.ν hl y u Q C) :
    ρ.AtRoots hr j z e.ν e.strike
      (hl ▸ ((ρ.table pool a hr).data j n ⟨e, hn⟩).see z hz) y u Q C := by
  refine ⟨⟨e, hn⟩, he, rfl, rfl, hl, ?_, b.level, b.weight, ?_⟩
  · rw [Reading.report_eq _ hz]
  · have ht := LeadGates.time_excess (p := ⟨p, Fact.out⟩) (A := 1) one_pos b.ne b.low b.high
    obtain ⟨excess, hx, hθ⟩ := ht
    rw [mul_one, div_one] at hθ
    let g := ρ.five n j hn e he
    let τ := z.1.1.2.2.2 e.ν
    suffices ∀ m : MarkedRows (P.two w) n j (ρ.len n j e.ν) ((units (P.two w) n j).R * e.strike)
        (v.ordinary + v.privateDim), m = b.block.pad b.copies →
        ∃ (G : m.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C τ)
          (ex : ℝ), ex ∈ Set.Icc 0 g.rate ∧
          ∃ (θ : ℂ_[p]) (corr x : m.L → ℂ_[p]), G.Roots g.α θ corr x ∧
            ‖θ‖ = Real.exp (-(m.S G.time / (r.round.k i : ℝ) ^ g.α + ex)) ∧
            (∀ l ∈ G.errors, ‖corr l‖ ≤ Real.exp (-(m.S l / (r.round.k i : ℝ) ^ g.α))) ∧
            ∃ (wind : m.L → ℕ) (slot : m.L → Fin M)
              (box : DenseValueField) (L : LocalPriceExtension p),
              ∀ l, (m.rows l).PositiveAt ((units (P.two w) n j).R * e.strike) box L
                (τ.comp m.ι) x wind slot
                (Parameters.atCharge (decode _ (z.1.2.2 e.ν b.level)) (congrArg (· * tick n) b.weight))
                u (y.plus (finCongr hl l)) from this _ b.written
    rintro _ rfl
    exact ⟨b.gates.pad b.copies, excess, hx, b.θ, b.corr, b.x,
      b.gates.roots_pad b.copies b.roots, hθ, b.corrections, b.wind, b.slot, b.box,
      b.extension, b.evaluation⟩

end Prescribed


/-!
# The positive H inequality on the selected cell

Section 23.5 and Proof-PrescribedRows §§7–9. Keep the original
ordered prescription at every strike of H. Specializing the unpadded
lead at its actual roots suffices for the one-sided comparison required
by `ValuedWindow.Rows.upper`.
-/

open Scales RowExtension RecoveredTables

namespace Prescribed.Strikes

variable {sel : ℕ → ℕ} {O : ((augmented a (ρ.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {η : ℝ} {s₀ : Strikes ρ j η} {hr : ρ.LossReads pool a}
  {hsel : StrictMono sel} {hok : ∀ᶠ l in O.cloud, O.ok j l j₀}
  {hsq : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1)}
  {h : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : ρ.start j ≤ n,
    ∀ z, Success a (ρ.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq h).Cell)
  (ν : Request (2 * f.π.a) d) (dir : Bool)

/-- The key and numbering are fixed by the cell. This condition
asks for the original specialized gates at precisely that address. -/
def Evaluated {l : ℕ} (hl : l ∈ e.S) (t : (s₀.mesh ν .H).mesh.Q)
    (y : Terms (e.n ν)) (u : UnitGrid.Torus p M) (Q : Finset ℚ) (C : ℝ) : Prop :=
  let k := s₀.presc ν .H dir t
  let hn : ρ.start j ≤ sel (O.index l) := (e.live hl).2.choose
  let z := sample (augmented a (ρ.series pool)).batch.stage.setup sel O l j₀
  Nonempty (Specialization (ρ.five _ j hn k rfl) z ν (e.length l hl ν) y u Q C)

/-- The registered H value in the requested order is the report
of the very program evaluated at the chosen tuple. -/
theorem atRoots {l : ℕ} (hl : l ∈ e.S) (t : (s₀.mesh ν .H).mesh.Q)
    {y : Terms (e.n ν)} {u : UnitGrid.Torus p M} (hy : Evaluated e ν dir hl t y u Q C) :
    ρ.AtRoots hr j (sample (augmented a (ρ.series pool)).batch.stage.setup sel O l j₀)
      ν t (if dir then (e.pair ν .H).forward.block t l else (e.pair ν .H).reverse.block t l)
      y u Q C := by
  obtain ⟨b⟩ := hy
  have h₀ := atRoots_of_specialization (hr := hr) (e.live hl).2.choose (s₀.presc ν .H dir t)
    rfl (e.length l hl ν) (success (e.live hl).1) b
  obtain ⟨hf, hr'⟩ := blocks e hl ν .H t
  cases dir
  · rw [ite_eq_right (by decide), hr']
    exact h₀
  · rw [ite_eq_left rfl, hf]
    exact h₀

/-- A single event on the original cloud works simultaneously at all
strikes. The geometric input has no table lookup and no inequality
between a cap and a program price. -/
theorem upper [CompleteSpace SpreadDescent] {m₀ : ℕ → ℕ}
    (u : ∀ l, UnitGrid.Torus p (m₀ l)) (y : (s₀.mesh ν .H).mesh.Q → ℕ → Terms (e.n ν))
    (hlarge : env.Ready r.window.toBand (r.round.k i) δ) (ha : ρ.ArcBound pool env j)
    (hy : ∀ᶠ l in O.cloud, ∀ hl : l ∈ e.S, ∀ t, Evaluated e ν dir hl t (y t l) (u l) Q C) :
    ∀ᶠ l in O.cloud, O.ok j l j₀ → ∀ t f, (y t l).plus f ≤
      (if dir then (e.pair ν .H).forward.block t l else
        (e.pair ν .H).reverse.block t l).receiver.plus f := by
  refine upper_on_cloud (hr := hr) (strike := fun t : (s₀.mesh ν .H).mesh.Q => t.val)
    (ν := ν) (Q := Q) (C := C) (actual := y)
    (b₀ := fun t l => if dir then (e.pair ν .H).forward.block t l else
      (e.pair ν .H).reverse.block t l) u hlarge ha hsel hsq ?_
  filter_upwards [e.mem, hy] with l hl h _ t
  exact atRoots e ν dir hl t (h hl t)

open Schanuel Schanuel.Pairing
local instance : Presentation.Sound := Presentation.Sound.holds
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

/-- The block used in `direct` or `inverse` of the selected programs. -/
def ordered (t : (s₀.mesh ν .H).mesh.Q) (l : ℕ) :=
  if dir then (e.pair ν .H).forward.block t l else (e.pair ν .H).reverse.block t l

/-- Install the one-sided estimate on the actual signed rows.
The receiver and source matches and the negative list membership
are inputs. Both strikes come from this pair of registered trials. -/
def rows [CompleteSpace SpreadDescent] {α β : Type} {f₁ f₂ : Term α} {g₁ g₂ : Term β}
    {p₀ p₁ : ℝ} (L : Hubs.Lists p (2 * f.π.a) d O.cloud (O.ok j))
    (units : ∀ l μ, UnitGrid.Torus p (L.dim l μ))
    (y : (s₀.mesh ν .H).mesh.Q → ℕ → Terms (e.n ν))
    (hlarge : env.Ready r.window.toBand (r.round.k i) δ) (ha : ρ.ArcBound pool env j)
    (hy : ∀ᶠ l in O.cloud, ∀ hl : l ∈ e.S, ∀ t, Evaluated e ν dir hl t (y t l) (units l ν) Q C)
    (t : (s₀.mesh ν .H).mesh.Q) (r₀ : Fin (e.n ν) → ValuedWindow.Reading f₁ f₂ p₀)
    (s₁ : Fin (e.n ν) → WindowPrice.Reading g₁ g₂ p₁)
    (h₁ : ValuedWindow.Samples O.cloud r₀ ((e.pair ν .H).Rp * t) (y t))
    (h₂ : WindowPrice.Samples O.cloud s₁ ((e.pair ν .H).Rc * t)
      (fun l => (ordered e ν dir t l).source))
    (h₃ : ∀ i, Signed.Matched L j₀ units ν (fun l => (ordered e ν dir t l).receiver.minus i)
      (fun l => (y t l).minus i))
    (h₄ : ∀ i, ValuedWindow.Limited O.cloud (fun l => (ordered e ν dir t l).receiver.minus i))
    (h₅ : ∀ i, ValuedWindow.Limited O.cloud (fun l => (ordered e ν dir t l).source.minus i)) :
    ValuedWindow.Rows L j₀ units ν .H (ordered e ν dir t) r₀ s₁
      ((e.pair ν .H).Rp * t) ((e.pair ν .H).Rc * t) where
  actual := y t
  receiver := h₁
  source := h₂
  ordinary h := False.elim (h rfl)
  upper _ := (upper e ν dir (fun l => units l ν) y hlarge ha hy).mono fun _ h ho => h ho t
  negative := h₃
  finite := h₄
  infinite := h₅

end Prescribed.Strikes
end MarkedCatalogue
end
end SectionConjecture.LogBound
