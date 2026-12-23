import SectionConjecture.PartI.Omit
import Mathlib.Topology.Sober
import SectionConjecture.PartI.Cutoff

/-!
# The cutoff for a fixed tower

Given the generation and defect estimates of Proposition 7.2 and the passage
of logarithms to its factors, Proposition 7.4 applies over each generic lift.
Use the finite projection and Noetherian induction to obtain Theorem 7.5
for the tower attached to a fixed family of local marks.
-/

namespace SectionConjecture.PartI

open Topology TopologicalSpace Set

/-- The finite pushdown in draft Theorem 7.5 (`thm:cutoff`). It is enough to
omit a dense open on each component over the generic point. For a finite
morphism the fibers are discrete and the map is closed. Components mapping
into a proper closed subset require no omission estimate. -/
theorem exists_proper_closed_of_omit_fibers {X Y : Type*}
    [TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y]
    {V : Set X} {η : X} (hη : IsGenericPoint η V)
    (π : Y → X) (hπ : Continuous π) (hc : IsClosedMap π)
    (hf : IsDiscrete (π ⁻¹' {η})) (Bad : Set Y)
    (hmiss : ∀ y, π y = η → y ∉ closure (Bad ∩ closure {y})) :
    ∃ Z : Set X, IsClosed Z ∧ Z ⊆ V ∧ Z ≠ V ∧ (π '' Bad) ∩ V ⊆ Z := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (hη.isClosed.preimage hπ)
  let Z := ⋃ C ∈ S, π '' closure (Bad ∩ C)
  have hcZ : IsClosed Z := hSf.isClosed_biUnion fun _ _ ↦ hc _ isClosed_closure
  have hn : η ∉ Z := by
    intro he
    obtain ⟨C, hC, y, hy, heq⟩ := Set.mem_iUnion₂.mp he
    have hyC := closure_minimal inter_subset_right (hSc C hC) hy
    obtain ⟨z, hz⟩ := QuasiSober.sober (hSi C hC) (hSc C hC)
    have hzV : π z ∈ V := by
      change z ∈ π ⁻¹' V
      rw [hS]
      exact Set.mem_sUnion.mpr ⟨C, hC, hz.mem⟩
    have hzy : z ⤳ y := hz.specializes hyC
    have hze : π z = η := ((hzy.map hπ).trans (specializes_of_eq heq)).antisymm
      (hη.specializes hzV) |>.eq
    have : DiscreteTopology (π ⁻¹' {η}) := isDiscrete_iff_discreteTopology.mp hf
    let u : π ⁻¹' {η} := ⟨z, hze⟩
    let v : π ⁻¹' {η} := ⟨y, heq⟩
    have huv : u = v := ((subtype_specializes_iff u v).mpr hzy).eq
    have h : z = y := congrArg Subtype.val huv
    exact hmiss y heq (by rw [← h, hz.def, h]; exact hy)
  refine ⟨Z ∩ V, hcZ.inter hη.isClosed, inter_subset_right,
    fun he ↦ hn (show η ∈ Z ∩ V from he.symm ▸ hη.mem).1, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, h⟩
  have hyV : y ∈ π ⁻¹' V := h
  rw [hS] at hyV
  obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp hyV
  exact ⟨Set.mem_iUnion₂.mpr ⟨C, hC, y, subset_closure ⟨hy, hyC⟩, rfl⟩, h⟩

open SAV AV

/-- The level and factor used on a single nonexceptional irreducible locus
in draft Theorem 7.5. The condition on `π` is used at the generic point `η`.
The last field is passage of the logarithm condition by norm and projection,
at every level above `b`, including `b` itself. -/
structure OmissionLevel {X : Type} [TopologicalSpace X] (Bad : ℕ → Set X) (η : X) where
  /-- The auxiliary level selected for the locus. -/
  b : ℕ
  /-- The space of the product of covers at that level. -/
  Y : Type
  /-- The topology on the cover. -/
  [top : TopologicalSpace Y]
  /-- There are finitely many irreducible components over a closed locus. -/
  [noeth : NoetherianSpace Y]
  /-- Each such component has a generic point. -/
  [sober : QuasiSober Y]
  /-- Projection to the product of the base curves. -/
  π : Y → X
  /-- The projection is continuous. -/
  continuous : Continuous π
  /-- Finiteness of the projection makes it closed. -/
  closedMap : IsClosedMap π
  /-- Points in the generic fiber do not specialize to one another. -/
  discrete : IsDiscrete (π ⁻¹' {η})
  /-- The factor obtained by Weil restriction in Proposition 7.2. -/
  B : AbVar (AlgebraicClosure ℚ)
  /-- The product of the conjugate maps to the factor. -/
  f : Y → B.sch.left
  /-- The map to the factor is continuous. -/
  continuous_f : Continuous f
  /-- The size of the list of generators. -/
  s : ℕ
  /-- Generators of the rational group on the factor, viewed over the algebraic closure. -/
  P : Fin s → B.Point (AlgebraicClosure ℚ)
  /-- The split prime used for the tower. -/
  p : ℕ
  /-- Primality of the auxiliary prime. -/
  [prime : Fact p.Prime]
  /-- The chosen embedding for measuring the rank. -/
  [embedding : Algebra (AlgebraicClosure ℚ) (PadicAlgCl p)]
  /-- The auxiliary prime is odd. -/
  odd : Odd p
  /-- An upper bound on the logarithmic rank at the auxiliary prime. -/
  r : ℕ
  /-- The logarithmic rank estimate. -/
  rank : LogRankLE p P r
  /-- Generation by differences on the image of each dominating component. -/
  generates : ∀ y, π y = η → DifferencesGenerate B (closure {f y})
  /-- The defect exceeds twice the dimension of that image. -/
  defect : ∀ y, π y = η → ∃ e : ℕ, topologicalKrullDim (closure {f y}) = e ∧
    ((r + 2 * e : ℕ) : WithBot ℕ∞) < B.dim
  /-- Transfer of the simultaneous logarithm test from a higher level. -/
  passes : ∀ n ≥ b, ∀ x ∈ Bad n ∩ closure {η}, ∃ y, π y = x ∧
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ))
      (Q : B.Point (PadicAlgCl ℓ)), Odd ℓ ∧ f y = image Q ∧ LogInSpan P Q

attribute [local instance] OmissionLevel.top OmissionLevel.noeth OmissionLevel.sober
  OmissionLevel.prime OmissionLevel.embedding

/-- Draft Theorem 7.5 for one tower. This uses Proposition 7.4 at every
generic lift of a nonexceptional irreducible locus. -/
theorem cutoff_of_omission_levels (hL : LogBound) (hZP : Inputs.RelativeAbelianZP)
    {X : Type} [TopologicalSpace X] [T0Space X] [NoetherianSpace X] [QuasiSober X]
    (Bad : ℕ → Set X) (Exc : Set (Set X))
    (h : ∀ η, closure {η} ∉ Exc → Nonempty (OmissionLevel Bad η)) :
    ∃ N : ℕ, ∃ F : Finset (Set X), (↑F ⊆ Exc) ∧ ∀ n ≥ N, Bad n ⊆ ⋃₀ ↑F := by
  apply noetherian_cutoff_of_forall_ge
  intro V hc hir hex
  obtain ⟨η, hη⟩ := QuasiSober.sober hir hc
  obtain ⟨D⟩ := h η (by rwa [hη.def])
  let T : Set D.Y := {y | ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : Algebra (AlgebraicClosure ℚ)
    (PadicAlgCl ℓ)) (Q : D.B.Point (PadicAlgCl ℓ)), Odd ℓ ∧ D.f y = image Q ∧ LogInSpan D.P Q}
  have homit (y : D.Y) (hy : D.π y = η) : y ∉ closure (T ∩ closure {y}) := by
    obtain ⟨e, he, hδ⟩ := D.defect y hy
    obtain ⟨Z, hZc, hZU, hne, hZ⟩ := prop_omit hL hZP D.B D.P (closure {D.f y})
      isClosed_closure isIrreducible_singleton.closure he (D.generates y hy) D.p D.odd D.rank hδ
    have hs : T ∩ closure {y} ⊆ D.f ⁻¹' Z := by
      rintro z ⟨⟨ℓ, _, _, Q, ho, hz, hlog⟩, hm⟩
      have hmem : D.f z ∈ closure {D.f y} :=
        ((specializes_iff_mem_closure.mpr hm).map D.continuous_f).mem_closure
      change D.f z ∈ Z
      rw [hz] at hmem ⊢
      exact hZ ℓ ho Q hmem hlog
    intro hyT
    exact hne (hZU.antisymm (closure_minimal (singleton_subset_iff.mpr
      (closure_minimal hs (hZc.preimage D.continuous_f) hyT)) hZc))
  obtain ⟨Z, hZ, hsv, hne, hbad⟩ := exists_proper_closed_of_omit_fibers hη D.π D.continuous
    D.closedMap D.discrete T homit
  refine ⟨D.b, Z, hZ, hsv, hne, ?_⟩
  intro n hn x hx
  obtain ⟨y, heq, ht⟩ := D.passes n hn x (by rwa [hη.def])
  exact hbad ⟨⟨y, ht, heq⟩, hx.2⟩

end SectionConjecture.PartI
