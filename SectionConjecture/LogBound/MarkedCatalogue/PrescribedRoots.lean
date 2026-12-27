import SectionConjecture.LogBound.MarkedCatalogue.ReceiverSpecialization

/-!
# The positive reading at the prescribed receiver roots

Doubt 4b in #3672. The receiver matching of doubt 4b fixes the time and error roots once per
live success, before the order of the operands and the strike. `FiveData.receiver_of_scores`
returns an existential tuple whose powers are prescribed; its roots need not be the fixed ones.
Here the time and error coordinates are those fixed roots `a`, with zero winding there; the
shared axes keep the coordinates, windings and slots of `receiver_of_scores`. The convergence
proofs and the specialization use this tuple. The specialization takes the positive reading at
this tuple as input; no positive reading at another tuple is transferred.

Two checks remain with the user of this theorem: the positive reading has to be proved at these
same roots, and the agreement of the roots across keys with different exponents belongs to the
producer of the roots.

Sections 23.4–5, addendum Prop. 44, Proof-InternalSpecialization §§1, 6–8.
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

/-- **The positive reading at the prescribed roots** (Proof-InternalSpecialization §§1, 6–8;
doubt 4b in #3672). As `FiveData.receiver_of_scores`, but the time and error coordinates are
the given roots `a`: the time root is a root of the time marking `t₀`, and the error roots
are roots of the actual minus the truncated entries (zero allowed). The winding vanishes on these
axes, so for every tuple of receiver units the time and error coordinates are `a`. The shared
axes are as in `receiver_of_scores`. The convergence proofs hold at this tuple, and the
specialization takes the positive reading at this tuple as input. -/
theorem FiveData.receiver_at_roots [NeZero M] (g : FiveData w P v R n j h q A)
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
    (a : block.L → ℂ_[p]) (hat : a G.time ^ ((block.e G.time : ℕ) / m₀) = t₀)
    (hae : ∀ l ∈ G.errors, a l ^ (block.e l : ℕ) = actual l - trunc l)
    (pool : Fountain p) :
    ∃ (x : block.L → ℂ_[p]) (wind : block.L → ℕ) (slot : block.L → Fin M),
      (∀ l, l = G.time ∨ l ∈ G.errors → x l = a l ∧ wind l = 0) ∧
      ∀ u : UnitGrid.Torus p M,
        let y := fun l => x l * ReceiverRows.restrict slot u l ^ wind l
        let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
        G.Roots g.α θ (actual - trunc) y ∧
        y G.time = a G.time ∧
        (∀ l ∈ G.errors, y l = a l) ∧
        (∀ b : ℕ, b ∣ m₀ → y G.time ^ ((block.e G.time : ℕ) / b) = t₀ ^ (m₀ / b)) ∧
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
  let x' : block.L → ℂ_[p] := fun l => if l = G.time ∨ l ∈ G.errors then a l else x l
  let wind' : block.L → ℕ := fun l => if l = G.time ∨ l ∈ G.errors then 0 else wind l
  have hP (l : block.L) (hl : l = G.time ∨ l ∈ G.errors) : x' l = a l ∧ wind' l = 0 := by
    simp [x', wind', hl]
  have hQ (l : block.L) (hl : ¬(l = G.time ∨ l ∈ G.errors)) :
      x' l = x l ∧ wind' l = wind l := by
    simp [x', wind', hl]
  have hsh (l : G.Shared) : ¬((l : block.L) = G.time ∨ (l : block.L) ∈ G.errors) :=
    fun h => h.elim l.2.1 l.2.2
  have htime : a G.time ^ (block.e G.time : ℕ) = θ := by
    rw [← ht, ← hat, ← pow_mul, Nat.div_mul_cancel hd]
  have hx' : G.Roots g.α θ (actual - trunc) x' :=
    ⟨by rw [(hP _ (Or.inl rfl)).1]; exact htime,
      fun l hl => by rw [(hP l (Or.inr hl)).1]; exact hae l hl,
      fun l h h' => by rw [(hQ l fun e => e.elim h h').1]; exact hx.shared l h h'⟩
  refine ⟨x', wind', slot, hP, fun u => ?_⟩
  obtain ⟨hy, -, -, hs⟩ := hcoord u
  have hyP (l : block.L) (hl : l = G.time ∨ l ∈ G.errors) :
      x' l * ReceiverRows.restrict slot u l ^ wind' l = a l := by
    rw [(hP l hl).1, (hP l hl).2, pow_zero, mul_one]
  have hyQ (l : block.L) (hl : ¬(l = G.time ∨ l ∈ G.errors)) :
      x' l * ReceiverRows.restrict slot u l ^ wind' l =
        x l * ReceiverRows.restrict slot u l ^ wind l := by
    rw [(hQ l hl).1, (hQ l hl).2]
  have hs' (l : G.Shared) :
      x' l * ReceiverRows.restrict slot u l ^ wind' l = ζ l * (F.x (axis l) *
        ReceiverRows.restrict slot₀ u (axis l) ^ (F.wind (axis l) : ℕ)) :=
    (hyQ l (hsh l)).trans (hs l)
  refine ⟨⟨by rw [hyP _ (Or.inl rfl)]; exact htime,
      fun l hl => by rw [hyP l (Or.inr hl)]; exact hae l hl,
      fun l h h' => by rw [hyQ l fun e => e.elim h h']; exact hy.shared l h h'⟩,
    hyP _ (Or.inl rfl), fun l hl => hyP l (Or.inr hl), ?_, ?_, hs', ?_,
    G.absolute_at_roots ready.large ready.admits ready.size ready.cheap hne hlo hhi herr hx'
      wind' slot u, ?_⟩
  · intro b hb'
    beta_reduce
    have hm₀ : 0 < m₀ := Nat.pos_of_dvd_of_pos hd (block.e G.time).pos
    have hdiv : (block.e G.time : ℕ) / m₀ * (m₀ / b) = (block.e G.time : ℕ) / b := by
      rw [Nat.div_mul_div_comm hd hb', Nat.mul_comm _ m₀, Nat.mul_div_mul_left _ _ hm₀]
    rw [hyP _ (Or.inl rfl), ← hat, ← pow_mul, hdiv]
  · intro l hl
    beta_reduce
    rw [hyP l (Or.inr hl), hae l hl, sub_add_cancel]
  · intro l
    beta_reduce
    rw [hs' l, mul_pow, hζ l, one_mul, he l]
  intro hl terms box L hread
  exact ⟨⟨len, copies, block, written, g.u, hw, G, θ, actual - trunc, x', hx',
    hne, hlo, hhi, herr, wind', slot, box, L, hread⟩⟩

end MarkedCatalogue
end
end SectionConjecture.LogBound
