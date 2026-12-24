import SectionConjecture.Standard.TorsionFiniteEtale
import SectionConjecture.LogBound.AffinePackets.Basis

import SectionConjecture.PartI.SplitFactors
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-! # A splitting field for the torsion of the Jacobian (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

/-- Adjoining the affine coordinates of all points killed by a fixed
positive integer makes those points rational over a finite extension (draft §4, lines 99–117). -/
theorem exists_torsion_splitting_field {k Ω : Type} [Field k] [CharZero k] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (A : SAV.AbVar k) {N : ℕ} (hN : 0 < N) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧
      ∀ (σ : Ω ≃ₐ[K] Ω) (P : A.Point Ω), N • P = 0 →
        A.map (σ.restrictScalars k).toAlgHom P = P := by
  classical
  let T := {P : A.Point Ω // N • P = 0}
  have : Finite T := Standard.TorsionFiniteEtale.finite_nsmul_eq_zero A Ω (Nat.cast_ne_zero.mpr hN.ne')
  let c : ∀ P : T, LogBound.Marking.Coordinates P.val :=
    fun P ↦ (LogBound.Marking.Coordinates.exists_for P.val).some
  let S : Set Ω := ⋃ P : T, (c P).entries
  have : Finite S := (Set.finite_iUnion fun P ↦ (c P).finite).to_subtype
  let K := IntermediateField.adjoin k S
  refine ⟨K, IntermediateField.finiteDimensional_adjoin ?_, ?_⟩
  · intro z hz
    obtain ⟨P, hz⟩ := Set.mem_iUnion.mp hz
    exact ((c P).torsion hN P.property z hz).isIntegral
  · intro σ P hP
    refine Eq.trans ?_ (A.map_id P)
    apply ((c ⟨P, hP⟩).agrees _ _).mpr
    intro z hz
    have hzK : z ∈ K := IntermediateField.subset_adjoin k S
      (Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hz⟩)
    exact σ.commutes (⟨z, hzK⟩ : K)

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- Rationality of the points of order dividing `p ^ b` passes to the base-changed Jacobian
(splitlocal.tex l.99–103 and l.115–117). -/
theorem baseChange_torsion_fixed (K : IntermediateField k ℂ_[p]) (b : ℕ)
    {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem)
    (h : ∀ (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) (P : (ofTC 𝒥.J).Point ℂ_[p]),
      p ^ b • P = 0 → (ofTC 𝒥.J).map (σ.restrictScalars k).toAlgHom P = P) :
    ∀ (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) (P : (ofTC (𝒥.baseChange K).J).Point ℂ_[p]),
      p ^ b • P = 0 → (ofTC (𝒥.baseChange K).J).map σ.toAlgHom P = P := by
  intro σ P hP
  let A := ofTC 𝒥.J
  change (A.baseChange K).Point ℂ_[p] at P
  change (p ^ b : ℕ) • P = 0 at hP
  change (A.baseChange K).map σ.toAlgHom P = P
  apply (AV.baseChangePointEquiv A ℂ_[p]).injective
  rw [AV.baseChangePointEquiv_map]
  apply h σ
  rw [← map_nsmul, hP, map_zero]

end SectionConjecture.SplitPieces
