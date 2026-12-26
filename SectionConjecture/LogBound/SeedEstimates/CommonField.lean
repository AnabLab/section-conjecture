import SectionConjecture.LogBound.SeedEstimates.Mesh

/-!
# A common coefficient field for the marked preparations

Trchoice 6–28 and 89–104. At fixed k take all the coefficient
tests of the two programs and the chosen root for each degree.
These finite lists suffice before the replica or any of its
frequencies is known. The same choices work in any larger field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates
open OAI.AlgebraicGeometry.ZilberPink.Transport Adapter

/-- Each degree has one root, shared by every wire using that degree. -/
def markedRoot (n : ℕ+) : qbar := (HasEnoughRootsOfUnity.exists_primitiveRoot qbar n).choose

/-- The chosen element has the full required order. -/
theorem markedRoot_primitive (n : ℕ+) :
    IsPrimitiveRoot (markedRoot n) (n : ℕ) :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot qbar n).choose_spec

/-- Root and coefficient coverage in a prescribed number field. -/
structure BranchData (p : Pool) (o : Extras) {K : Type} [Field K] (φ : K →+* qbar) where
  ζ : K
  image : φ ζ = markedRoot p.e
  cover : ↑o.2.1 ⊆ Set.range φ

namespace BranchData

variable {p : Pool} {o : Extras} {K : Type} [Field K] {φ : K →+* qbar}
    (b : BranchData p o φ)

/-- Only the two actual depths have to be supplied at this point. -/
def branch (S : Bool → ℝ) : PrescribedBranch K where
  d := p.e
  ζ := b.ζ
  prim := IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot (φ b.ζ) (p.e : ℕ) by rw [b.image]; exact markedRoot_primitive _) φ.injective
  S := S

/-- Coincident degrees give the same rotation at any common place,
even when the sampling depths and the two programs differ. -/
theorem shared {p' : Pool} {o' : Extras} (b' : BranchData p' o' φ)
    (he : p.e = p'.e) (S S' : Bool → ℝ) (σ : K →+* ℂ) :
    (b.branch S).omega σ = (b'.branch S').omega σ := by
  have h : b.ζ = b'.ζ := φ.injective (by rw [b.image, b'.image, he])
  exact Subtype.ext (congrArg σ h)

/-- The common rotation is also preserved if the two preparations
are defined over different fields inside the algebraic closure. -/
theorem shared_at {p' : Pool} {o' : Extras} {L : Type} [Field L]
    {ψ : L →+* qbar} (b' : BranchData p' o' ψ) (he : p.e = p'.e)
    (S S' : Bool → ℝ) (σ : qbar →+* ℂ) :
    (b.branch S).omega (σ.comp φ) = (b'.branch S').omega (σ.comp ψ) := by
  have h : φ b.ζ = ψ b'.ζ := by rw [b.image, b'.image, he]
  exact Subtype.ext (congrArg σ h)

end BranchData

variable {Z : Type} [Finite Z] (p : Z → Pool) (o : Z → Extras)

/-- Include also an arbitrary finite list, for instance the
coefficients of the templates on the same rows. -/
theorem branchField (t : Finset qbar) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∀ {K : Type} [Field K] (φ : K →+* qbar), (F : Set qbar) ⊆ Set.range φ →
        (t : Set qbar) ⊆ Set.range φ ∧ Nonempty (∀ z, BranchData (p z) (o z) φ) := by
  classical
  let W : Z → Set qbar := fun z => insert (markedRoot (p z).e) ((o z).2.1 : Set qbar)
  let V := (t : Set qbar) ∪ ⋃ z, W z
  have hf : V.Finite := t.finite_toSet.union
    (Set.finite_iUnion fun z => (o z).2.1.finite_toSet.insert _)
  let F := IntermediateField.adjoin ℚ V
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨F, {}, ?_⟩
  intro K _ φ hφ
  have h : V ⊆ Set.range φ := (IntermediateField.subset_adjoin ℚ V).trans hφ
  have g (z : Z) : W z ⊆ Set.range φ := fun _ hx => h (.inr (Set.mem_iUnion.mpr ⟨z, hx⟩))
  refine ⟨fun _ hx => h (.inl hx), ⟨fun z => ?_⟩⟩
  have r := g z (Set.mem_insert _ _)
  exact ⟨r.choose, r.choose_spec, fun _ hx => g z (.inr hx)⟩

/-- In particular one number field itself suffices, independently
of the later powers and frequencies. -/
theorem commonBranches (t : Finset qbar) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧ (t : Set qbar) ⊆ (F : Set qbar) ∧
      Nonempty (∀ z, BranchData (p z) (o z) F.val.toRingHom) := by
  obtain ⟨F, nf, h⟩ := branchField p o t
  obtain ⟨ht, b⟩ := h F.val.toRingHom (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  refine ⟨F, nf, fun x hx => ?_, b⟩
  obtain ⟨y, rfl⟩ := ht hx
  exact y.property

end
end SectionConjecture.LogBound.SeedEstimates
