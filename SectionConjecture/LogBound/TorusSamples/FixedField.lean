import SectionConjecture.LogBound.MovingGates.LocalGenerators
import SectionConjecture.LogBound.MovingGates.CompletionDisk

/-!
# The field and digit rule of the actual local tower

Trperiod 766–848, Proof-ArcField §1. The field contains the
prescribed coefficient field. Its completion contains the entire
specified local field. Choose the digit rule in this field before
specifying any tuple. Scaling by a rational integer preserves
membership in the local field.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial IntermediateField

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]

/-- The place corresponding to an embedding into the algebraic closure
of the given local field. -/
abbrev localPlace (ξ : qbar →+* PadicAlgCl p) : Emb qbar := ⟨some ⟨p, Fact.out⟩, ξ⟩

/-- The selected place of F extends the completion map on the
original field, restricted to F. -/
structure FixedField (K : IntermediateField ℚ k) (J : Finset (PadicAlgCl p)) where
  F : IntermediateField ℚ k
  finite : FiniteDimensional ℚ F
  contains : K ≤ F
  φ : F →+* qbar
  ξ : qbar →+* PadicAlgCl p
  agrees : ξ.comp φ = (algebraMap k (PadicAlgCl p)).comp F.val.toRingHom
  local_mem : ∀ x ∈ adjoin ℚ_[p] (J : Set (PadicAlgCl p)),
    x ∈ closure (Set.range (ξ.comp φ))

theorem fixed_field [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (K : IntermediateField ℚ k) [FiniteDimensional ℚ K] (J : Finset (PadicAlgCl p)) :
    Nonempty (FixedField K J) := by
  obtain ⟨F, hK, hF, hx⟩ := Ground.exists_field K J
  let : IsAlgClosure ℚ k := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv ℚ k qbar
  let φ := e.toRingEquiv.toRingHom.comp F.val.toRingHom
  let ξ := (algebraMap k (PadicAlgCl p)).comp e.symm.toRingEquiv.toRingHom
  have he : ξ.comp φ = (algebraMap k (PadicAlgCl p)).comp F.val.toRingHom := by
    ext x
    exact congrArg (algebraMap k (PadicAlgCl p)) (e.symm_apply_apply x.val)
  exact ⟨F, hF, hK, φ, ξ, he, by rwa [he]⟩

namespace FixedField

variable {K : IntermediateField ℚ k} {J : Finset (PadicAlgCl p)} (D : FixedField K J)
  {b : ℕ}

theorem rule (hb : 0 < b) : Nonempty (Ground.Rule D.φ (localPlace D.ξ) ⟨p, Fact.out⟩ b) := by
  have := D.finite
  have : NumberField D.F := NumberField.of_module_finite ℚ _
  exact Ground.exists_rule D.φ rfl hb

/-- Any sufficiently small scaled coordinate in the original local
tower is a valid input to this one digit rule. -/
theorem small (U : Ground.Rule D.φ (localPlace D.ξ) ⟨p, Fact.out⟩ b)
    {x : PadicAlgCl p} (hx : x ∈ adjoin ℚ_[p] (J : Set (PadicAlgCl p))) (a : ℕ)
    (h : ‖x / a‖ < (localPlace D.ξ).abv (D.φ U.t) ^ b) :
    ∃ y : Ground.Small D.φ (localPlace D.ξ) U.t b,
      y.val.val = algebraMap (PadicAlgCl p) ℂ_[p] (x / a) := by
  have := D.finite
  have : NumberField D.F := NumberField.of_module_finite ℚ _
  have hy := D.local_mem _ (div_mem hx (_root_.natCast_mem _ a))
  exact U.small_of_closure (x := x / a) hy h

end FixedField
end
end SectionConjecture.LogBound.TorusSamples
