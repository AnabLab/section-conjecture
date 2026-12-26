import SectionConjecture.LogBound.TorusSamples.ReservedGeometry
import SectionConjecture.LogBound.JointPlan.Centres.RelativePeriods
import SectionConjecture.LogBound.PeriodBoxes.TraceBasis
import SectionConjecture.LogBound.MarkedLimits.Complex
import SectionConjecture.LogBound.PathReadings.Nominated

/-!
# The period numerator at the marked torsion endpoint

Trperiod 1077–1089 and trmark 382–390. Project the given torsion
translate onto the abelian variety, retaining the embedding of the
marked sample. In the working period box, any logarithm of this
point becomes an integral period after multiplication by the chosen
annihilator. Its cycle coordinates give the numerator of the rational
displacement in the arc marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV OAI.NumberTheory.Transcendence
open Vertical PeriodBoxes TraceRows

namespace JointPlan.Centres.PeriodMarking

variable {g n : ℕ}

/-- The same reindexing of holomorphic coordinates as in `fromBox`. -/
def logFromBox : Trace.Space g ≃ₗ[ℝ] (Fin (2 * g / 2) → ℂ) :=
  LinearEquiv.piCongrLeft ℝ (fun _ => ℂ)
    (finCongr (Nat.mul_div_cancel_left g (by decide : 0 < 2)).symm)

/-- Equality in the torus with zero after multiplying the path by
the annihilator gives the integral vector in the working basis. -/
theorem period_numerator (B : Trace.Basis g) (z : Trace.Space g)
    (hz : project B 0 = project B ((n : ℝ) • z)) :
    ∃ m : Fin (2 * g) → ℤ,
      fromBox B (fun i => (m i : ℝ)) = (n : ℝ) • logFromBox z := by
  obtain ⟨m, hm⟩ := TraceRows.differs B hz
  rw [zero_add] at hm
  refine ⟨m, ?_⟩
  change logFromBox (Trace.period B m) = _
  rw [hm, map_smul]

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F}
    (c : Coordinates A (2 * g)) (u : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))

/-- Every endpoint has a logarithm in the chosen Lie coordinates. -/
theorem exists_box_log (T : A.Point ℂ) :
    ∃ z : Trace.Space g, (model A).exp (base F ℂ) (u z) = points A ℂ T := by
  let := AGp.ExpTheory.assembled
  obtain ⟨y, hy⟩ := (model_abVar A).toGood.exp_surjective (base F ℂ) (points A ℂ T)
  exact ⟨u.symm y, by rw [u.apply_symm_apply, hy]⟩

/-- For every branch of the complex logarithm of a torsion point,
its multiple has integral coordinates in the actual period box. -/
theorem torsion_period {T : A.Point ℂ} (ht : n • T = 0)
    (z : Trace.Space g) (hz : (model A).exp (base F ℂ) (u z) = points A ℂ T) :
    ∃ m : Fin (2 * g) → ℤ,
      fromBox (c.periods u).choose (fun i => (m i : ℝ)) = (n : ℝ) • logFromBox z := by
  apply period_numerator
  apply c.point.injective
  rw [(c.periods u).choose_spec, (c.periods u).choose_spec, map_zero, map_zero,
    Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, hz, ← map_nsmul, ht, map_zero]

end JointPlan.Centres.PeriodMarking

namespace PathReadings

open AV Projection Projection.Geometry Counterexample.Coordinates
open PeriodBounds.ExactCosts MarkedCentres
open JointPlan.Centres.PeriodMarking

attribute [local instance] completedAlgebra PathReadings.base

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ]

section Embedding

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
    {φ : L →ₐ[P.F] ℂ_[p]} (e : Extension k φ.toRingHom)
    (w : qbar →+* ℂ) (ψ : L →ₐ[P.F] ℂ) (hψ : ψ.toRingHom = w.comp (subq L))

/-- The ordinary embedding used at the chosen centre, over the
given embedding of the ground field of the abelian quotient. -/
def archPlace : k →ₐ[P.F] ℂ where
  toRingHom := w.comp e.toQ
  commutes' b := by
    rw [← (source P e).commutes b, ← ψ.commutes b]
    exact (congrArg w (DFunLike.congr_fun e.marked _)).trans (DFunLike.congr_fun hψ.symm _)

/-- This embedding restricts to the original archimedean sample. -/
theorem archPlace_comp :
    (archPlace P e w ψ hψ).comp (source P e) = ψ := by
  ext x
  exact (congrArg w (DFunLike.congr_fun e.marked x)).trans (DFunLike.congr_fun hψ.symm x)

end Embedding

/-- The arc logarithm uses the projection of the same torsion point
as the arithmetic splitting, with the same annihilator. -/
theorem projected_period (V : Family (target P) P.a)
    (ι : k →ₐ[P.F] ℂ) (c : Coordinates P.A (2 * P.a))
    (u : Trace.Space P.a ≃ₗ[ℂ] (model P.A).Lie (Vertical.base P.F ℂ))
    {M : ℕ} {T : V.B k} (ht : M • T = 0) (z : Trace.Space P.a)
    (hz : (model P.A).exp (Vertical.base P.F ℂ) (u z) = points P.A ℂ (P.A.map ι (proj P V T))) :
    ∃ m : Fin (2 * P.a) → ℤ,
      fromBox (c.periods u).choose (fun i => (m i : ℝ)) = (M : ℝ) • logFromBox z := by
  refine torsion_period c u (T := P.A.map ι (proj P V T)) ?_ z hz
  rw [← map_nsmul, ← map_nsmul, ht, map_zero, map_zero]

end PathReadings

namespace MarkedLimits

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  (sel : ℕ → ℕ) (y₀ : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

open JointPlan.Centres.PeriodMarking PathReadings
attribute [local instance] PathReadings.base

variable {a : e.pkt.Label} (C : MarkedCentres.Centre e.pkt a H)

/-- Project the torsion endpoint using the ordinary embedding of
the lift and the restriction selected on the sample field. -/
def archTorsion (T₀ : l.φ.W.family.B k) : f.π.A.Point ℂ :=
  let ι := archPlace f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1 (arch e sel y₀)
    (arch_eq e sel y₀)
  f.π.A.map ι (proj f.π.toProjector l.φ.W.family T₀)

/-- The path numerator for the prescribed box at this actual draw.
The logarithm can already have been chosen on the corresponding lift. -/
theorem archTorsion_period (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))
    {M : ℕ} {T₀ : l.φ.W.family.B k} (ht : M • T₀ = 0) (x₀ : Trace.Space f.π.a)
    (hx : (model f.π.A).exp (Vertical.base f.π.F ℂ) (v x₀) =
      points f.π.A ℂ (archTorsion sel y₀ C T₀)) :
    ∃ m : Fin (2 * f.π.a) → ℤ,
      fromBox (F.w.c.periods v).choose (fun i => (m i : ℝ)) = (M : ℝ) • logFromBox x₀ :=
  projected_period f.π.toProjector l.φ.W.family
    (archPlace f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1 (arch e sel y₀)
      (arch_eq e sel y₀)) F.w.c v ht x₀ hx

/-- Install the actual torsion path in the arc marking. The branch
may be prescribed on the lift. Its period numerator is then forced
by the working basis, and the other side remains unchanged. -/
theorem exists_marked_paths
    (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))
    {M : ℕ} {T₀ : l.φ.W.family.B k} (hM : M ≠ 0) (ht : M • T₀ = 0)
    (x₀ : Trace.Space f.π.a)
    (hx : (model f.π.A).exp (Vertical.base f.π.F ℂ) (v x₀) =
      points f.π.A ℂ (archTorsion sel y₀ C T₀))
    (B₀ : Trace.Basis f.π.a) (z₀ : Trace.Space f.π.a)
    (lower : Bool → Fin (2 * f.π.a) → ℂ) :
    ∃ path : TorusSamples.Reserved.Paths (2 * f.π.a),
      path.basis false = fromBox B₀ ∧ path.basis true = fromBox (F.w.c.periods v).choose ∧
      path.log false = logFromBox z₀ ∧ path.log true = logFromBox x₀ ∧
      path.lower = lower ∧ path.multiple = M := by
  obtain ⟨m, hm⟩ := archTorsion_period sel y₀ C v ht x₀ hx
  exact ⟨{
    basis := fun b => if b then fromBox (F.w.c.periods v).choose else fromBox B₀
    log := fun b => if b then logFromBox x₀ else logFromBox z₀
    lower := lower
    multiple := M
    nonzero := hM
    numerator := m
    period := hm
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MarkedLimits
end
end SectionConjecture.LogBound
