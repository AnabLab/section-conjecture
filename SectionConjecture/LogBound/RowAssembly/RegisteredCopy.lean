import SectionConjecture.LogBound.RowAssembly.Conjugate
import SectionConjecture.LogBound.TorusLevels.BranchPlans

/-!
# Selecting a registered branch by the ground restriction

Proof-GroundFields §4, Proof-BranchPrograms §6. Before constructing
any programs fix the copy of the path coefficients for every
possible complex embedding of the normal coefficient field.
The embedding itself suffices as the finite refinement in
`PricePlan.register`, even if some of the copies coincide.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

/-- The intended embedding agrees with the actual one on the field
of the target geometry, torsion point and marked lifts. -/
structure Targets (K : Type) [Field K] [Algebra ℚ K] where
  fixed : IntermediateField ℚ K
  target : (K →ₐ[ℚ] ℂ) → (K →ₐ[ℚ] ℂ)
  agrees : ∀ s b, b ∈ fixed → s b = target s b

namespace Targets

variable {K : Type} [Field K] [Algebra ℚ K] [Normal ℚ K]
  (T : Targets K) (s : K →ₐ[ℚ] ℂ)

/-- The whole diagram is copied by one automorphism. -/
def copy : K ≃ₐ[ℚ] K :=
  (conjugate s (T.target s) T.fixed (T.agrees s)).choose

theorem fixes : ∀ b ∈ T.fixed, T.copy s b = b :=
  (conjugate s (T.target s) T.fixed (T.agrees s)).choose_spec.1

theorem realizes : ∀ b, s (T.copy s b) = T.target s b :=
  (conjugate s (T.target s) T.fixed (T.agrees s)).choose_spec.2

theorem unique (g : K ≃ₐ[ℚ] K) (h : ∀ b, s (g b) = T.target s b) : T.copy s = g :=
  DFunLike.ext _ _ fun b => s.injective ((T.realizes s b).trans (h b).symm)

end Targets
end
end SectionConjecture.LogBound.MarkedCentres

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


variable [FiniteDimensional ℚ K₀] [Normal ℚ K₀]

set_option maxHeartbeats 400000 in
/-- On the selected levels, a single position in the preassigned
family works at every label and for all receiver embeddings. -/
theorem registered_copy (hK : TorusCharts.Contains E K₀) (L : Ultrafilter ℕ)
    (T₀ : Targets K₀) :
    ∃ s : K₀ →ₐ[ℚ] ℂ, ∀ᶠ j in L,
      let z := (v j).basePoint (sel j) (o₀ j)
      realized (K₀ := K₀) v sel o₀ C j = s ∧
      (∀ a b, z.2.2.1 ((C j a).ext.toQ (T₀.copy s b).val) = T₀.target s b) ∧
      ∀ ν b, z.2.2.2 ν ((C j z.2.1).ext.toQ (T₀.copy s b).val) =
        algebraMap k ℂ_[p] (T₀.copy s b).val := by
  refine (common_copy v sel o₀ C hK L T₀.fixed T₀.target T₀.agrees).imp ?_
  intro s hs
  refine hs.elim ?_
  intro g hg
  filter_upwards [hg.2] with j hj
  let z := (v j).basePoint (sel j) (o₀ j)
  have h : T₀.copy s = g := T₀.unique s g fun b =>
    (DFunLike.congr_fun hj.1 (g b)).symm.trans (hj.2.1 z.2.1 b)
  exact ⟨hj.1, fun a b => by rw [h]; exact hj.2.1 a b,
    fun ν b => by rw [h]; exact hj.2.2 ν b⟩

end Level
end
end SectionConjecture.LogBound.RowAssembly

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)

open Construction ProgramModes

variable [CharZero k] {K₀ : IntermediateField ℚ k} [FiniteDimensional ℚ K₀] [Normal ℚ K₀]
  (T₀ : MarkedCentres.Targets K₀) (z₀ : Regime) (N : ℕ)
  (U₀ : (K₀ →ₐ[ℚ] ℂ) → (K₀ ≃ₐ[ℚ] K₀) →
    ProgramTerms (2 * f.π.a) d (r.window.toBand.ProgramMode g.depth))
  (hU : ∀ s, (U₀ (T₀.target s) (T₀.copy s)).limit ≤ N)

/-- Instantiate the diagram at the intended embedding and precompose
all its coefficients before forming the joint table. -/
def copiedTerms (hU : ∀ s, (U₀ (T₀.target s) (T₀.copy s)).limit ≤ N) :
    ProgramTerms (2 * f.π.a) d (g.register (K₀ →ₐ[ℚ] ℂ) z₀ N).Active :=
  register.terms g z₀ N (fun s => U₀ (T₀.target s) (T₀.copy s)) hU

/-- At the address selected by the actual embedding, both terms
are exactly those of the preassigned conjugate. -/
theorem copied_pair (s : K₀ →ₐ[ℚ] ℂ) (x : r.window.toBand.ProgramMode g.depth)
    (n j : ℕ) (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test) :
    (g.copiedTerms T₀ z₀ N U₀ hU).pair n j ν (register.index g z₀ N (x, s)) k₀ =
      (U₀ (T₀.target s) (T₀.copy s)).pair n j ν x k₀ :=
  register.pair g z₀ N (fun s => U₀ (T₀.target s) (T₀.copy s)) hU x s ν k₀ n j

end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
