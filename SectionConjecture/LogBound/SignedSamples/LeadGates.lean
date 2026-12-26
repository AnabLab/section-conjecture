import SectionConjecture.LogBound.SignedSamples.LeadPrice

/-!
# Convergence of the positive gates after the deeper specialization

Sections 22.3 and 23.5. Proposition 44 gives the margin at the actual
time coordinate. Apply this to the original budget of both last gates
and all the atom gates before identifying the compiled row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows.LeadPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic Classical
open PriceRows RowMean Scales Volume PriceBounds FullRows

attribute [local instance] primes_fact MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count Z : ℝ} {hk : 2 ≤ k} {b j h o N : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}
  {τ : qbar →+* ℂ_[p.val]} (A : v.LeadPrice B a s G count Z τ)

/-- The local slope of the original gate budget lies strictly below the
actual depth even at the distinguished variable. -/
theorem safe (l : v.L) : v.s.h p (τ.comp v.ι) l < A.depthsAt l := by
  have hS := (v.bounded true ⟨0, v.pos⟩).depth
  have ha := PriceBounds.weight hk A.admits
  have hg := A.orders.factor
  have hk₀ : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hh : ∀ x, k ^ a * v.s.h p (τ.comp v.ι) x ≤ tolerance B k a s G * v.S x := by
    intro x
    apply PriceBounds.slope hk hg A.admits (hS x)
    by_cases hx : x = A.time
    · exact Or.inl (hx.symm ▸ A.zero)
    · exact Or.inr ⟨_, _, ⟨Real.rpow_pos_of_pos hk₀ s,
        A.slopes x hx, A.depths x hx⟩, le_add_of_nonneg_left (by positivity)⟩
  exact (A.arcDepth.margin hS ha (step hk hg A.admits) A.tolerance_lt hh).safe hS
    (zero_lt_one.trans_le ha) l

namespace Tuple

variable [HasFullValueGroup] {A} {box : DenseValueField} {L : LocalPriceExtension p.val}
  (P : A.Tuple box L N) (u : UnitGrid.Torus p.val N)

/-- Ordinary coordinates after lowering the selected common tuple. -/
def twisted (l : v.L) := P.x l * ReceiverRows.restrict P.slot u l ^ P.wind l

/-- The same test works on every carried gate and its inverse. -/
theorem absolute {I : Type} [Fintype I] [DecidableEq I]
    {g : (Matrix I I (Puiseux v.L v.K))ˣ} (hg : v.s.Carries g) :
    AbsoluteM (τ.comp v.ι) (P.twisted u) g.val ∧ AbsoluteM (τ.comp v.ι) (P.twisted u) g.inv := by
  apply absoluteM_of_carries _ _ hg (τ.comp v.ι) (fun _ => rfl) _ A.safe
  apply inside_of_eq_rad
  intro l
  rw [twisted, norm_swirl, P.rad_eq]

/-- The absolute convergence hypotheses of `compiled_plus_eq_marked`
follow together on each of the positive marked windows. -/
theorem gates (i : Fin h) :
    let m := (v.rows i).mark true q
    let ok := fun g : (Block m.M v.L v.K)ˣ =>
      AbsoluteM (τ.comp v.ι) (P.twisted u) g.val ∧ AbsoluteM (τ.comp v.ι) (P.twisted u) g.inv
    (∀ c, ok (m.gate c)) ∧ ok m.L₁ ∧ ok m.L₂ := by
  have hm := v.bounded true i
  exact ⟨fun c => P.absolute u (hm.gate c), P.absolute u hm.L₁, P.absolute u hm.L₂⟩

end Tuple
end
end SectionConjecture.LogBound.SignedSamples.MarkedRows.LeadPrice
