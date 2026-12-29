import SectionConjecture.LogBound.TorusExpansion.OnTower
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# The tape centre on the pulled-back cover

Trperiod 982–1013. Read the pair origin in the original coordinates
of the tape. The conjugation aligns the ordinary marking on the
coefficient field and leaves the zero perturbation unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.OnTower

noncomputable section

open SAV AV SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith InverseChart
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} {F : FixedField K I}
  {hv : V.Fits B} {hw : Nested W B} {ν : Parameters l.T.origin u} {n : ℕ}
  {A : OnTower F hv hw z ν n}

/-- The designated centre identity for the receiver comparison.
The same automorphism aligns every coefficient of the fixed chart.
This holds for every lift of the pair origin. -/
theorem Centered.pullback (hc : A.Centered) (χ : k →+* qbar) (g : qbar ≃ₐ[ℚ] qbar)
    (hg : ∀ x : F.F, g (F.φ x) = χ x.val)
    {R D E J : Type} [CommRing R] [Algebra k R] [CommRing D] [CommRing E] [Algebra D E]
    (f : D →+* R) (w : ν.J ⊕ J → R) (q : R →ₐ[k] k)
    (a : Sol q.toRingHom (Cover f E))
    (hq : ∀ j, q (w (.inl j)) = l.T.origin (u (ν.index j)))
    (hΔ : ∀ j, q (w (.inr j)) = 0) :
    letI := coordinates (k := k) f E w
    ∀ i : ν.J ⊕ J,
      origin f q (g.symm.toRingEquiv.toRingHom.comp χ) a (coord k (Cover f E) i) =
        i.elim (fun j => F.φ (A.expansion.chart.center (.inl (.inl (ν.index j)))))
          (fun _ => 0) := by
  let := coordinates (k := k) f E w
  intro i
  refine (origin_coord f w q _ a i).trans ?_
  cases i with
  | inl j =>
    change g.symm (χ (q (w (.inl j)))) =
      F.φ (A.expansion.chart.center (.inl (.inl (ν.index j))))
    rw [hq, ← hc (ν.index j), ← hg, AlgEquiv.symm_apply_apply]
  | inr j =>
    rw [hΔ, map_zero]
    rfl

end
end SectionConjecture.LogBound.TorusExpansion.OnTower
