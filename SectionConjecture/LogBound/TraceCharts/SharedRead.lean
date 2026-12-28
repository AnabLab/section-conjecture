import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# A shared Taylor reading below the translated cover

Trmark 124–145 and trmean 205–221. All lifts over a fixed pair give the
same series on the pair chart, hence the same displaced argument below
the translated cover. They need not agree on the cover itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence LocalSplitting.Receiver MovingGates TorusCharts
open LocalSplitting.Receiver.Pullback MarkedCharts
open scoped Classical

variable {k A D I Z J : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D]
  (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]
  (w : I → A) (he : (MvPolynomial.aeval (R := k) w).toRingHom.Etale)
  {q₁ q₂ : Cover m E →+* qbar} {η : I → Option Z}
  (hq : q₁.comp (algebraMap A (Cover m E)) = q₂.comp (algebraMap A (Cover m E)))
  [Fintype Z] [Fintype J] {d : Axes J} {F : IntermediateField ℚ qbar}
  (u : Axes.Inputs d F Z)

local notation "inc" => algebraMap A (Cover m E)

include he hq

/-- Restriction of the two Taylor lifts to the étale pair chart. -/
theorem map_on_pair :
    letI := coordinates (k := k) m E w
    ∀ (l₁ : Lift k q₁ η) (l₂ : Lift k q₂ η),
      l₁.map.comp inc = l₂.map.comp inc := by
  let := coordinates (k := k) m E w
  let := (MvPolynomial.aeval (R := k) w).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial I k) A := he
  let _ : LinearOrder Z := LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective
  intro l₁ l₂
  have ht (q : Cover m E →+* qbar) (l : Lift k q η) :
      Expansion.Through (base (k := k) (q.comp inc) η) (q.comp inc) (l.map.comp inc) :=
    ⟨l.through.1, RingHom.ext fun a => RingHom.congr_fun l.through.2 (inc a)⟩
  have h₁ := ht q₁ l₁
  rw [hq] at h₁
  exact (Expansion.existsUnique _ _ (base_residue (k := k) (q₂.comp inc) η)).unique
    h₁ (ht q₂ l₂)

/-- Substituting a common argument tuple preserves the equality. -/
theorem read_on_pair :
    letI := coordinates (k := k) m E w
    ∀ (l₁ : Lift k q₁ η) (l₂ : Lift k q₂ η),
      (l₁.read u).comp inc = (l₂.read u).comp inc := by
  let := coordinates (k := k) m E w
  intro l₁ l₂
  refine RingHom.ext fun a => ?_
  have e : l₁.map (inc a) = l₂.map (inc a) :=
    RingHom.congr_fun (map_on_pair m E w he hq l₁ l₂) a
  change u.subst.run (l₁.series (inc a)) = u.subst.run (l₂.series (inc a))
  rw [Lift.series, Lift.series, RingHom.comp_apply, RingHom.comp_apply, e]

/-- In particular all sheets have the same reading of the underlying
point, expressed through the right map from the translated cover. -/
theorem read_on_period :
    letI := coordinates (k := k) m E w
    ∀ (l₁ : Lift k q₁ η) (l₂ : Lift k q₂ η) (r : D),
      l₁.read u (fromCover m E (algebraMap D E r)) =
        l₂.read u (fromCover m E (algebraMap D E r)) := by
  let := coordinates (k := k) m E w
  intro l₁ l₂ r
  have e : fromCover m E (algebraMap D E r) = inc (m r) := by
    let := m.toAlgebra
    exact (Algebra.TensorProduct.algebraMap_apply' (A := A) (B := E) r).symm
  rw [e]
  exact RingHom.congr_fun (read_on_pair m E w he hq u l₁ l₂) (m r)

end SectionConjecture.LogBound.TraceCharts
