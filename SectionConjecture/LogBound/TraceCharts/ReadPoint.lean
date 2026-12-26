import SectionConjecture.LogBound.TraceCharts.ReadNear
import SectionConjecture.LogBound.TraceCharts.FreeInputs

/-!
# The complex point on the paired chart

Trmark 124–149. Keep the auxiliary and cusp samples while moving the
ordinary roots. Evaluating the ordinary series gives a lift on one open
set for the entire chart. Its ground values stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open MovingGates Specialize LocalSplitting Receiver Filter Topology
open scoped Classical

variable {k R I Z J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype Z] [Fintype J] {q : R →+* qbar} {η : I → Option Z}
  {d : Axes J} {E : IntermediateField ℚ qbar}
  (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z) (τ : qbar →+* ℂ)

/-- A complex point on the whole chart. Outside the set of absolute
convergence take the original point. -/
def readPoint (z : J → ℂ) : R →+* ℂ :=
  if h : ∀ x, Absolute τ z (l.read u x) then
    (evalRingHom τ z).comp ((l.read u).codRestrict (absoluteRing τ z) h)
  else τ.comp q

theorem readPoint_apply {z : J → ℂ} (ha : ∀ x, Absolute τ z (l.read u x)) (x : R) :
    readPoint l u τ z x = eval τ z (l.read u x) := by
  rw [readPoint, dite_eq_left ha]
  rfl

theorem readPoint_zero {z : J → ℂ} (hz : ∀ j ∈ d.free, z j = 0) :
    readPoint l u τ z = τ.comp q := by
  by_cases h : ∀ x, Absolute τ z (l.read u x)
  · exact RingHom.ext fun x => (readPoint_apply l u τ h x).trans (eval_read_zero l u τ hz x)
  exact dite_eq_right h

theorem readPoint_ground (z : J → ℂ) (a : k) :
    readPoint l u τ z (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) =
      τ (ground I q a) := by
  by_cases h : ∀ x, Absolute τ z (l.read u x)
  · rw [readPoint_apply l u τ h, l.read_ground, eval_C]
  rw [readPoint, dite_eq_right h]
  rfl

theorem readPoint_coord {z : J → ℂ} (ha : ∀ x, Absolute τ z (l.read u x)) (i : I) :
    readPoint l u τ z (coord k R i) =
      τ (q (coord k R i)) + (η i).elim 0 (fun j => eval τ z (u.val j)) := by
  rw [readPoint_apply l u τ ha, l.read_coord]
  have h := (absolute_C (q (coord k R i))).neg.add (ha (coord k R i))
  rw [l.read_coord, neg_add_cancel_left] at h
  rw [eval_add (absolute_C _) h, eval_C]
  cases η i <;> simp

variable [Algebra.Etale (MvPolynomial I k) R]

/-- One open set around the sample for all sections and all
polynomial coordinates of the paired chart. -/
theorem readPoint_near (hf : ∀ i, (u.val i).support.Finite)
    {z₀ : J → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0) :
    ∃ D : Set (J → ℂ), IsOpen D ∧ z₀ ∈ D ∧
      (∀ x, DifferentiableOn ℂ (fun z => readPoint l u τ z x) D) ∧
      ∀ z ∈ D, ∀ x, Absolute τ z (l.read u x) := by
  have h := absolute_read_near l u τ (fun r => eventually_inputs u hf τ r hz)
  obtain ⟨D, hD, ho, h₀⟩ := mem_nhds_iff.mp h
  refine ⟨D, ho, h₀, fun x => ?_, fun z h => (hD h).1⟩
  intro z hz
  obtain ⟨c, hc, hlt⟩ := (hD hz).2
  exact ((hc x).holomorphic hlt ((hD hz).1 x).regular).differentiableWithinAt.congr
    (fun w hw => readPoint_apply l u τ (hD hw).1 x) (readPoint_apply l u τ (hD hz).1 x)

end SectionConjecture.LogBound.TraceCharts
