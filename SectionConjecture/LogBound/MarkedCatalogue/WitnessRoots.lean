import SectionConjecture.LogBound.MarkedCatalogue.PrescribedRoots
import SectionConjecture.LogBound.LocalSplitting.FixedRoots

/-!
# Evaluating the lead at the roots of the matching witness

Trchoice 407–425 and Proof-InternalSpecialization §§1, 6–8. Use the time and
error roots of the receiver matching, in their own order. The shared coordinates
are those of the internal test at the lower image of the chosen units. This gives
the two tuple identities used by `LevelWitness.walk_frozen` before the positive
reading of the original window is supplied.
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

variable {h len N : ℕ}

set_option maxHeartbeats 400000 in
/-- The lead and the matched sheets use one root assignment. An embedding of
the named axes identifies the time and all errors, including zero errors. The
windings vanish there. On each shared axis use the internal test itself, with
the identity rotation. The base, slots and windings on the shared cover
include the units, axis map and powers of the internal row's root cover. -/
theorem FiveData.receiver_at_witness [NeZero M] (g : FiveData w P v R n j h q A)
    (ready : g.Ready env δ Q C) (hb : 3 ≤ n) (ν : Request (2 * f.π.a) d)
    (copies : WindowCopies h len)
    (block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim))
    (written : g.lead z.1.1.2.1 = block.pad copies)
    (hw : v.weight g.u = (r.round.k i : ℝ) ^ g.α)
    (G : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν))
    (ρ : LocalSplitting.RootData p) (hσ : ρ.σ = z.1.1.2.2.2 ν)
    (ψ : ρ.A ↪ block.L) (ht : ψ ρ.time = G.time)
    (herr : G.errors = ψ '' {a | a ≠ ρ.time})
    (ho : ∀ a, block.e (ψ a) = ρ.order a)
    (axis : G.Shared → (g.internal z.1.1.2.1).L)
    (he : ∀ l, (g.internal z.1.1.2.1).e (axis l) = block.e l)
    (hS : ∀ l, (g.internal z.1.1.2.1).S (axis l) = block.S l)
    (slot₀ : (g.internal z.1.1.2.1).L → Fin M)
    (cover : Hubs.RootCover p M N) (hne : ρ.θ ≠ 0)
    (hlo : block.S G.time / (r.round.k i : ℝ) ^ g.α ≤ -Real.log ‖ρ.θ‖)
    (hhi : -Real.log ‖ρ.θ‖ ≤ block.S G.time / (r.round.k i : ℝ) ^ g.α + g.rate)
    {ε C₀ : ℝ} (hC : C₀ ≤ (r.round.k i : ℝ) ^ ε) (ha : 0 ≤ g.α)
    (hdepth : ∀ l ∈ G.errors, block.S l ≤ C₀ * r.round.k i)
    (hdeep : ∀ a, a ≠ ρ.time →
      ‖ρ.actual a - ρ.trunc a‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))))
    (pool : Fountain p) :
    ∃ (x : block.L → ℂ_[p]) (wind : block.L → ℕ) (slot : block.L → Fin N),
      (∀ a, x (ψ a) = ρ.a a ∧ wind (ψ a) = 0) ∧
      ∀ u : UnitGrid.Torus p N,
        let y := fun l => x l * ReceiverRows.restrict slot u l ^ wind l
        let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
        (∀ a, y (ψ a) = ρ.a a) ∧
        (∀ l : G.Shared, y l = F.x (axis l) *
          ReceiverRows.restrict slot₀ (cover.lower u) (axis l) ^ (F.wind (axis l) : ℕ)) ∧
        (∀ i : Fin len,
          let row := (block.rows i).mark true q
          let σ := ρ.σ.comp block.ι
          let ok := fun A : (Block row.M block.L block.K)ˣ =>
            AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
          (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) ∧
        ∀ (hl : h = H) (terms : Terms H) (box : DenseValueField) (L : LocalPriceExtension p),
          (∀ l, (block.rows (copies.index l)).PositiveAt q box L (ρ.σ.comp block.ι) x wind slot
            (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
            u (terms.plus (finCongr hl l))) →
          Nonempty (Specialization g z ν hl terms u Q C) := by
  let lift (a : ρ.A → ℂ_[p]) : block.L → ℂ_[p] := Function.extend ψ a 0
  have at_axis (a : ρ.A → ℂ_[p]) (j : ρ.A) : lift a (ψ j) = a j :=
    ψ.injective.extend_apply a 0 j
  have hd : (ρ.order ρ.time : ℕ) ∣ (block.e G.time : ℕ) := by
    simp only [← ht, ho, dvd_refl]
  have hat : lift ρ.a G.time ^ ((block.e G.time : ℕ) / (ρ.order ρ.time : ℕ)) =
      ρ.a ρ.time := by
    rw [← ht, ho, Nat.div_self (ρ.order ρ.time).pos, pow_one, at_axis]
  have hae : ∀ l ∈ G.errors, lift ρ.a l ^ (block.e l : ℕ) =
      lift ρ.actual l - lift ρ.trunc l := by
    rw [herr]
    rintro _ ⟨j, hj, rfl⟩
    rw [at_axis, at_axis, at_axis, ho]
    exact ρ.pow_error j hj
  have deep : ∀ l ∈ G.errors, ‖lift ρ.actual l - lift ρ.trunc l‖ ≤
      Real.exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
    rw [herr]
    rintro _ ⟨j, hj, rfl⟩
    rw [at_axis, at_axis]
    exact hdeep j hj
  obtain ⟨x, wind, slot, hx, hcoord⟩ :=
    g.receiver_at_roots (H := H) (z := z) ready hb ν copies block written hw G axis he hS
      slot₀ (fun _ => 1) (fun _ => one_pow _) hd ρ.pow_time hne hlo hhi (lift ρ.actual)
      (lift ρ.trunc) hC ha hdepth deep (lift ρ.a) hat hae pool
  have fixed (j : ρ.A) : x (ψ j) = ρ.a j ∧ wind (ψ j) = 0 := by
    have hj : ψ j = G.time ∨ ψ j ∈ G.errors := by
      by_cases hj : j = ρ.time
      · exact Or.inl ((congrArg ψ hj).trans ht)
      · rw [herr]
        exact Or.inr ⟨j, hj, rfl⟩
    exact ⟨(hx _ hj).1.trans (at_axis _ j), (hx _ hj).2⟩
  let x' (l) := x l * ReceiverRows.restrict slot cover.unit l ^ wind l
  let wind' (l) := cover.power (slot l) * wind l
  let slot' (l) := cover.axis (slot l)
  have same (u : UnitGrid.Torus p N) :
      (fun l => x' l * ReceiverRows.restrict slot' u l ^ wind' l) =
        (fun l => x l * ReceiverRows.restrict slot (cover.lower u) l ^ wind l) := by
    funext l
    simp only [x', wind', slot', ReceiverRows.restrict, Hubs.RootCover.lower,
      mul_pow, pow_mul, mul_assoc]
  refine ⟨x', wind', slot', ?_, fun u => ?_⟩
  · intro j
    simp only [x', wind', (fixed j).1, (fixed j).2, pow_zero, mul_one, mul_zero, and_self]
  rw [same u]
  obtain ⟨-, -, -, -, -, shared, -, conv, -⟩ := hcoord (cover.lower u)
  refine ⟨fun j => ?_, fun l => ?_, ?_, ?_⟩
  · change x (ψ j) * ReceiverRows.restrict slot (cover.lower u) (ψ j) ^ wind (ψ j) = ρ.a j
    rw [(fixed j).1, (fixed j).2, pow_zero, mul_one]
  · exact (shared l).trans (one_mul _)
  · rw [hσ]
    exact conv
  · intro hl terms box L hread
    rw [hσ] at hread
    exact ⟨⟨len, copies, block, written, g.u, hw, G, ρ.θ, lift ρ.actual - lift ρ.trunc, x',
      (hcoord cover.unit).1, hne, hlo, hhi,
      G.deep_corrections hC ha hdepth (lift ρ.actual) (lift ρ.trunc) deep,
      wind', slot', box, L, hread⟩⟩

end MarkedCatalogue
end
end SectionConjecture.LogBound
