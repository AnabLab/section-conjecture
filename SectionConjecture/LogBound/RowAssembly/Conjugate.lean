import SectionConjecture.LogBound.MarkedCentres.Conjugate
import SectionConjecture.LogBound.RowAssembly.Outcome

/-!
# Fixed diagram at the selected complex place

Proof-GroundFields §§2–4 and Proof-BranchPrograms §6.
Choose a single copy along the outer ultrafilter. It acts on the
constants of the actual selected samples at every cloud index and
replica, simultaneously for all requests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RowAssembly

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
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

namespace Level

open MarkedCentres Division Complexity

variable {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R}
  {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e} {K₀ : IntermediateField ℚ k}
  {F : ℕ → Prescription D} {I : ℕ → ℕ}
  (v : ∀ j, Level r E B t d R (F j) (I j)) (sel : ℕ → ℕ → ℕ)
  (o₀ : ∀ j, ((v j).stage.T.retain (sel j)).experiment.Outcome)
  (C : ∀ j a, Centre (v j).pkt a H)

/-- The embedding seen on the original selected packet. -/
def realized (j : ℕ) : K₀ →ₐ[ℚ] ℂ :=
  let z := (v j).basePoint (sel j) (o₀ j)
  embedding (C j) z.2.2.1 z.2.1

variable [FiniteDimensional ℚ K₀] [Normal ℚ K₀]

/-- Fix the embedding and the copy on a large set of scales.
The intended extension may be specified separately for each
possible restriction of the actual embedding. -/
theorem common_copy (hK : TorusCharts.Contains E K₀) (L : Ultrafilter ℕ)
    (B₀ : IntermediateField ℚ K₀)
    (target : (K₀ →ₐ[ℚ] ℂ) → (K₀ →ₐ[ℚ] ℂ))
    (ht : ∀ (s : K₀ →ₐ[ℚ] ℂ) b, b ∈ B₀ → s b = target s b) :
    ∃ (s : K₀ →ₐ[ℚ] ℂ) (g : K₀ ≃ₐ[ℚ] K₀), (∀ b ∈ B₀, g b = b) ∧
      ∀ᶠ j in L,
        let z := (v j).basePoint (sel j) (o₀ j)
        realized (K₀ := K₀) v sel o₀ C j = s ∧
        (∀ a b, z.2.2.1 ((C j a).ext.toQ (g b).val) = target s b) ∧
        ∀ ν b, z.2.2.2 ν ((C j z.2.1).ext.toQ (g b).val) =
          algebraMap k ℂ_[p] (g b).val := by
  have he : ∀ᶠ j in L, ∃ s ∈ (Set.univ : Set (K₀ →ₐ[ℚ] ℂ)),
      realized (K₀ := K₀) v sel o₀ C j = s :=
    Eventually.of_forall fun j => ⟨_, Set.mem_univ _, rfl⟩
  refine ((Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp he).elim ?_
  intro s hh
  have hs := hh.2
  refine (MarkedCentres.conjugate s (target s) B₀ (ht s)).elim ?_
  intro g hg
  refine ⟨s, g, hg.1, ?_⟩
  filter_upwards [hs] with j hj
  let z := (v j).basePoint (sel j) (o₀ j)
  refine ⟨hj, fun a b => ?_, fun ν b => ?_⟩
  · have hh := same_embedding (C j) hK z.2.2.1 a z.2.1
    exact (DFunLike.congr_fun (hh.trans hj) (g b)).trans (hg.2 b)
  · exact (C j z.2.1).on_ground _ ((v j).records (sel j) (o₀ j) ν) _
      ((show E ≤ Stages.fixedField f E from le_sup_left) (hK _ (g b).property))

end Level
end
end SectionConjecture.LogBound.RowAssembly
