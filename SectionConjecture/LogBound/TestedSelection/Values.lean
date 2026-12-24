import SectionConjecture.LogBound.TestedSelection.Receiver

/-!
# Charging the evaluated receiver environment

Section 23.8 and Lemma 17.1. Identify the actual finite price
in each term before taking the signed combinations.
-/

namespace SectionConjecture.LogBound.TestedSelection

noncomputable section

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection


open RowAssembly ThermalSamples
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


open Schanuel.Presentation PriceRows
variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)
  (ν : Request (2 * f.π.a) d) (b₀ : e.params.Λ)

local notation "τ" => sel ∘ u.index

open Schanuel.ThermalPrice Volume
attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

section

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {pool : Fountain p}
  {K : ℝ} {hk : 2 ≤ K} {n j : ℕ} {v : Suite hk n j}
  {params : Parameters} {b₀ : params.Λ}

/-- Evaluate a finite test at a given lifted price. -/
def evaluated (g : FrostTest params v pool b₀) (ρ : JointSampling.Receive p)
    (L : NonarchimedeanPrice ℂ (params.charge n b₀)) : Fin v.n → ℝ :=
  fun z => (v.T z).vol (t := params.charge n b₀) (f := .frost .full)
    (.frozen .full pool.deluge.lift (ρ.comp v.ι) (pool.swirl g.slot g.wind g.x))
    (pool.deluge.ι ∘ g.w z) L

end

variable [HasFullValueGroup] (pool : Fountain p) (ht : StrictMono sel) (side : ℕ → Side)
  (a : ℕ) {j : ℕ}

/-- The arithmetical comparison uses exactly this list of
numbers, independently of the private phase. -/
theorem values {v : Suite (e.pkt.two F.w) (sel (u.index a)) j}
    (g : FrostTest e.params v pool b₀) (l₀ : ℕ) :
    evaluated g ((e.basePoint sel u).2.2.2 ν)
      ((localEnv e sel u ν b₀ ⟨pool⟩ ht side).price a) =
      g.values (e.pkt.atReceiver F.w d e.params (e.point sel u a l₀) ν) := rfl

variable {A W₀ : ℝ} (l₀ : ℕ)

/-- For each request the listed local row pays for the
evaluated signed error on the very same point. The auxiliary
bound on the charged weight is independent of the phase. -/
theorem paid (V : e.pkt.Label → Suite (e.pkt.two F.w) ((τ) a) j)
    (g : ∀ z, FrostTest e.params (V z) pool b₀)
    (z : Fin F.count)
    (hz : e.cloud.rows ((τ) a) j z = (e.pkt.localRow F.w d e.params R V pool b₀ ν g).row)
    (hw : 5 * W₀ ≤ A * (V (e.basePoint sel u).2.1).Z) :
    Paid (e.cloud.rows ((τ) a) j) (e.point sel u a l₀) W₀ A
      |score (units (e.pkt.two F.w) ((τ) a) j).R
        (evaluated (g (e.basePoint sel u).2.1) ((e.basePoint sel u).2.2.2 ν)
          ((localEnv e sel u ν b₀ ⟨pool⟩ ht side).price a)) - (V (e.basePoint sel u).2.1).target R| := by
  rw [values e sel u ν b₀ pool ht side a (g (e.basePoint sel u).2.1) l₀]
  exact e.pkt.pay_local F.w d e.params R (e.cloud.rows ((τ) a) j)
    (e.point sel u a l₀) V pool b₀ ν g z hz hw

end
end SectionConjecture.LogBound.TestedSelection
