import SectionConjecture.LogBound.MarkedCatalogue.SelectedUpper
import SectionConjecture.LogBound.SignedSamples.ReceiverRoots

/-!
# Specialize the original H block at the matched receiver

Sections 23.4–5, addendum Prop. 44, Proof-InternalSpecialization §§6–8.
Use the chosen label of the internal test and its phases. Place the actual
errors in the correction disks and lift the prescribed time marking before
choosing a unit. The resulting coordinates determine the convergence
proofs and the specialization at the same request and charge.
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

variable [Algebra f.π.F ℂ]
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

variable {w P d v R} [HasFullValueGroup]
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {M H : ℕ} {q A : ℝ}

open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

open Construction Planning OperandTests

open VolumeComparison.Puiseux FullRows
open scoped Classical

variable {h len m₀ : ℕ}

/-- At the selected label and embedding, take the time marking of order `m₀` and
the differences of the actual and truncated entries. One choice realizes all
lower time markings and all shared axes, for every tuple of receiver units.
Raising to the prescribed orders recovers the exact entries and removes the
optional root rotations. Take all rotations equal to one for literal equality.
The last implication is applied after identifying the evaluated windows with
`FullRows.compiled_positiveAt`. It only asks for that identity at these roots. -/
theorem FiveData.receiver_of_scores [NeZero M] (g : FiveData w P v R n j h q A)
    (ready : g.Ready env δ Q C) (hb : 3 ≤ n) (ν : Request (2 * f.π.a) d)
    (copies : WindowCopies h len)
    (block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim))
    (written : g.lead z.1.1.2.1 = block.pad copies)
    (hw : v.weight g.u = (r.round.k i : ℝ) ^ g.α)
    (G : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν))
    (axis : G.Shared → (g.internal z.1.1.2.1).L)
    (he : ∀ l, (g.internal z.1.1.2.1).e (axis l) = block.e l)
    (hS : ∀ l, (g.internal z.1.1.2.1).S (axis l) = block.S l)
    (slot₀ : (g.internal z.1.1.2.1).L → Fin M)
    (ζ : G.Shared → ℂ_[p]) (hζ : ∀ l, ζ l ^ (block.e l : ℕ) = 1)
    (hd : m₀ ∣ (block.e G.time : ℕ)) {θ t₀ : ℂ_[p]} (ht : t₀ ^ m₀ = θ) (hne : θ ≠ 0)
    (hlo : block.S G.time / (r.round.k i : ℝ) ^ g.α ≤ -Real.log ‖θ‖)
    (hhi : -Real.log ‖θ‖ ≤ block.S G.time / (r.round.k i : ℝ) ^ g.α + g.rate)
    (actual trunc : block.L → ℂ_[p]) {ε C₀ : ℝ}
    (hC : C₀ ≤ (r.round.k i : ℝ) ^ ε) (ha : 0 ≤ g.α)
    (hdepth : ∀ l ∈ G.errors, block.S l ≤ C₀ * r.round.k i)
    (hdeep : ∀ l ∈ G.errors, ‖actual l - trunc l‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))))
    (pool : Fountain p) :
    ∃ (x : block.L → ℂ_[p]) (wind : block.L → ℕ) (slot : block.L → Fin M),
      ∀ u : UnitGrid.Torus p M,
        let y := fun l => x l * ReceiverRows.restrict slot u l ^ wind l
        let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
        G.Roots g.α θ (actual - trunc) y ∧
        (∀ b : ℕ, b ∣ m₀ → y G.time ^ ((block.e G.time : ℕ) / b) = t₀ ^ (m₀ / b)) ∧
        (∀ l ∈ G.errors, y l = x l) ∧
        (∀ l ∈ G.errors, y l ^ (block.e l : ℕ) + trunc l = actual l) ∧
        (∀ l : G.Shared, y l = ζ l * (F.x (axis l) *
          ReceiverRows.restrict slot₀ u (axis l) ^ (F.wind (axis l) : ℕ))) ∧
        (∀ l : G.Shared, y l ^ (block.e l : ℕ) =
          (F.x (axis l) * ReceiverRows.restrict slot₀ u (axis l) ^ (F.wind (axis l) : ℕ)) ^
            ((g.internal z.1.1.2.1).e (axis l) : ℕ)) ∧
        (∀ i : Fin len,
          let row := (block.rows i).mark true q
          let σ := (z.1.1.2.2.2 ν).comp block.ι
          let ok := fun A : (Block row.M block.L block.K)ˣ =>
            AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
          (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) ∧
        ∀ (hl : h = H) (terms : Terms H) (box : DenseValueField) (L : LocalPriceExtension p),
          (∀ l, (block.rows (copies.index l)).PositiveAt q box L
            ((z.1.1.2.2.2 ν).comp block.ι) x wind slot
            (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
            u (terms.plus (finCongr hl l))) →
          Nonempty (Specialization g z ν hl terms u Q C) := by
  let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
  obtain ⟨x, wind, slot, hx, hcoord⟩ :=
    G.receiver_roots F hw rfl axis he hS slot₀ ζ hζ hd ht (actual - trunc)
  have herr := G.deep_corrections hC ha hdepth actual trunc hdeep
  refine ⟨x, wind, slot, fun u => ?_⟩
  obtain ⟨hy, hm, hc, hs⟩ := hcoord u
  refine ⟨hy, hm, hc, ?_, hs, ?_, G.absolute_at_roots ready.large ready.admits ready.size
    ready.cheap hne hlo hhi herr hx wind slot u, ?_⟩
  · intro l hl
    rw [hy.error l hl, Pi.sub_apply, sub_add_cancel]
  · intro l
    rw [hs l, mul_pow, hζ l, one_mul, he l]
    rfl
  intro hl terms box L hread
  exact ⟨⟨len, copies, block, written, g.u, hw, G, θ, actual - trunc, x, hx,
    hne, hlo, hhi, herr, wind, slot, box, L, hread⟩⟩

end MarkedCatalogue
end
end SectionConjecture.LogBound
