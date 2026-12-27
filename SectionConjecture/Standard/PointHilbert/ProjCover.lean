import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
import SectionConjecture.Standard.PointHilbert.Hilbert

/-!
# Quasi-projective schemes have the affine covers needed for the Hilbert scheme of points

In a quasi-projective scheme over an affine scheme every finite set of points lies in an affine
open (`IsQuasiProjective.commonAffine`, openai/math). As the `g`-fold fibre power of `𝒳` is
quasi-compact, finitely many affine opens suffice for all sets of at most `g` points of a fibre
(`PointHilbert.exists_covers`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace SectionConjecture.PointHilbert

/-- The points of a fibre power of a quasi-compact morphism: there is a quasi-compact scheme with
`n` maps to `X` over `S` such that every `n` points of a fibre come from one point. -/
lemma exists_power {X S : Scheme.{0}} (π : X ⟶ S) [QuasiCompact π] [CompactSpace S] (n : ℕ) :
    ∃ (P : Scheme.{0}) (q : P ⟶ S) (pr : Fin n → (P ⟶ X)), CompactSpace P ∧ QuasiCompact q ∧
      ∀ (s : S) (x : Fin n → X), (∀ i, π (x i) = s) → ∃ p, q p = s ∧ ∀ i, pr i p = x i := by
  induction n with
  | zero => exact ⟨S, 𝟙 S, Fin.elim0, ‹_›, inferInstance, fun s _ _ ↦ ⟨s, rfl, fun i ↦ i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨P, q, pr, h1, h2, h3⟩ := ih
    refine ⟨pullback q π, pullback.fst q π ≫ q,
      Fin.cons (pullback.snd q π) fun i ↦ pullback.fst q π ≫ pr i, ?_, inferInstance,
      fun s x hx ↦ ?_⟩
    · exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst q π)
    · obtain ⟨p, hp, hpx⟩ := h3 s (Fin.tail x) fun i ↦ hx i.succ
      obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback p (x 0) (hp.trans (hx 0).symm)
      refine ⟨z, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg q hz).trans hp), fun i ↦ ?_⟩
      refine Fin.cases hz' (fun i ↦ ?_) i
      exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (pr i) hz).trans (hpx i))

variable {R : Type} [CommRing R] (𝒳 : SFT (Spec (.of R)))

/-- An affine open subset gives an `AffOpen`. -/
lemma exists_affOpen {W : 𝒳.X.Opens} (hW : IsAffineOpen W) :
    ∃ U : AffOpen 𝒳, Set.range U.u = W ∧ Algebra.FiniteType R U.A := by
  have := 𝒳.sft
  have hft : LocallyOfFiniteType (hW.fromSpec ≫ 𝒳.π) := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hW.fromSpec ≫ 𝒳.π)
  let := φ.hom.toAlgebra
  refine ⟨⟨Γ(𝒳.X, W), hW.fromSpec, hφ.symm⟩, hW.range_fromSpec, ?_⟩
  rw [← hφ] at hft
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft

/-- **Finitely many affine opens suffice.** -/
theorem exists_covers (h : 𝒳.X.CommonAffine) (g : ℕ) :
    ∃ (ι : Type) (U : ι → AffOpen 𝒳), Covers g U := by
  classical
  have := 𝒳.sft
  obtain ⟨P, q, pr, hP, -, hpr⟩ := exists_power 𝒳.π g
  let W (V : 𝒳.X.affineOpens) : Set P := ⋂ i, pr i ⁻¹' (V : Set 𝒳.X)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W
    (fun V ↦ isOpen_iInter_of_finite fun i ↦ V.1.isOpen.preimage (pr i).continuous) (by
      intro p _
      obtain ⟨V, hV, hVp⟩ := h (Finset.univ.image fun i ↦ pr i p)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, Set.mem_iInter.mpr fun i ↦ hVp (by simp)⟩)
  obtain ⟨V₀, hV₀, -⟩ := h ∅
  let t' := insert ⟨V₀, hV₀⟩ t
  choose U hU hU' using fun V : t' ↦ exists_affOpen 𝒳 V.1.2
  refine ⟨t', U, inferInstance, hU', fun F s hF hg hs ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, Set.empty_subset _⟩
  -- enumerate `F`
  obtain ⟨x, hx⟩ : ∃ x : Fin g → 𝒳.X, Set.range x = F := by
    have := hF.to_subtype
    have : Nonempty F := hne.to_subtype
    let e : F ≃ Fin F.ncard := Finite.equivFinOfCardEq rfl
    let σ : F → Fin g := fun a ↦ Fin.castLE hg (e a)
    have hσ : Function.Injective σ := (Fin.castLE_injective hg).comp e.injective
    refine ⟨fun k ↦ (Function.invFun σ k).1, Set.Subset.antisymm ?_ fun a ha ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (Function.invFun σ k).2
    · exact ⟨σ ⟨a, ha⟩, congrArg Subtype.val (Function.leftInverse_invFun hσ ⟨a, ha⟩)⟩
  obtain ⟨p, -, hp⟩ := hpr s x fun i ↦ hs _ (hx ▸ ⟨i, rfl⟩)
  obtain ⟨V, hVt, hV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  refine ⟨⟨V, Finset.mem_insert_of_mem hVt⟩, ?_⟩
  rw [hU, ← hx]
  rintro _ ⟨i, rfl⟩
  rw [← hp i]
  exact Set.mem_iInter.mp hV i

end SectionConjecture.PointHilbert
