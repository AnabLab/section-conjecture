import OAI.NumberTheory.Transcendence.Arith.Galois
import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.LogBound.Kummer.Constants
import SectionConjecture.Standard.CommutantBaseChange
import SectionConjecture.Standard.MatrixDirections

/-!
# Congruences in the integral Tate representation

For the homothety input of Lemma 8.1 (`lem:avoid`) and Proposition 11.1 (`eq:matrix`),
an endomorphism congruence gives a closed condition on the absolute Galois group.
-/

namespace SectionConjecture.Standard.CompactRoots

/-- An endomorphism congruence on a free module can be tested on vectors. -/
theorem cong_iff_apply {Λ T : Type*} [CommRing Λ] [AddCommGroup T] [Module Λ T]
    [Module.Free Λ T] (N : ℕ) (Y f : Module.End Λ T) :
    Cong N Y f ↔ ∀ x, ∃ y, f x = Y x + N • y := by
  constructor
  · rintro ⟨a, rfl⟩ x
    exact ⟨a x, by rw [LinearMap.add_apply, LinearMap.smul_apply]⟩
  · intro h
    let B := Module.Free.chooseBasis Λ T
    choose y hy using fun i => h (B i)
    refine ⟨B.constr Λ y, B.ext fun i => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, B.constr_basis, hy]

/-- Pointwise continuity on a compact Hausdorff free module makes every endomorphism
congruence a closed condition. -/
theorem isClosed_cong_end {Λ T Γ : Type*} [CommRing Λ] [AddCommGroup T] [Module Λ T]
    [Module.Free Λ T] [TopologicalSpace Γ] [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [ContinuousAdd T] (ρ : Γ → Module.End Λ T)
    (hρ : ∀ x, Continuous (fun γ ↦ ρ γ x)) (N : ℕ) (Y : Module.End Λ T) :
    IsClosed {γ : Γ | Cong N Y (ρ γ)} := by
  have heq : {γ : Γ | Cong N Y (ρ γ)} =
      ⋂ x : T, (fun γ ↦ ρ γ x) ⁻¹' Set.range (fun y : T ↦ Y x + N • y) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range, cong_iff_apply]
    exact forall_congr' fun x ↦ exists_congr fun y ↦ eq_comm
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have h : Continuous (fun y : T ↦ Y x + N • y) :=
    continuous_const.add (continuous_id.const_smul N)
  exact (isCompact_range h).isClosed.preimage (hρ x)

end SectionConjecture.Standard.CompactRoots

namespace SectionConjecture.Standard

open SAV TauCeti OAI.NumberTheory.Transcendence
open scoped Topology

noncomputable section

variable {F : Type} [Field F] (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Galois action on the integral Tate module over the algebraic closure. -/
def integralTateRep :
    Gal(AlgebraicClosure F / F) →* Module.End ℤ_[ℓ] (TateModule ℓ (A.Point (AlgebraicClosure F))) :=
  let M := TateModule ℓ (A.Point (AlgebraicClosure F))
  let a : AddMonoid.End (A.Point (AlgebraicClosure F)) →* Module.End ℤ_[ℓ] M :=
    { toFun := TateModule.mapLinearMap
      map_one' := by ext x n; rfl
      map_mul' := by intro f g; ext x n; rfl }
  a.comp (LogBound.Kummer.absolute (K := AlgebraicClosure F) A)

private theorem isLocallyConstant_algebraicClosurePoint (x : A.Point (AlgebraicClosure F)) :
    IsLocallyConstant fun σ : Gal(AlgebraicClosure F / F) ↦ A.map σ.toAlgHom x := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart x
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := F) (A := C.R)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  have h : ∀ᶠ τ : Gal(AlgebraicClosure F / F) in 𝓝 σ, ∀ a ∈ S, τ (f a) = σ (f a) :=
    (Filter.eventually_all_finset S).mpr fun a _ ↦
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (f a)) σ
  filter_upwards [h] with τ hτ
  rw [AV.Chart.map_point, AV.Chart.map_point]
  exact congrArg C.point (AlgHom.ext_of_adjoin_eq_top hS fun a ha ↦ hτ a ha)

private theorem continuous_integralTate_orbit (x : TateModule ℓ (A.Point (AlgebraicClosure F))) :
    Continuous (fun σ : Gal(AlgebraicClosure F / F) ↦
      TateModule.mapLinearMap (A.map σ.toAlgHom) x) := by
  refine TateModule.continuous_iff.mpr fun n ↦ ?_
  exact IsLocallyConstant.desc _ Subtype.val
    (isLocallyConstant_algebraicClosurePoint A (TateModule.proj n x).val) Subtype.val_injective

/-- A congruence condition on the integral Tate action is closed in the Krull topology. -/
theorem isClosed_integralTateRep_cong [CharZero F]
    (Y : Module.End ℤ_[ℓ] (TateModule ℓ (A.Point (AlgebraicClosure F)))) (n : ℕ) :
    IsClosed {γ : Gal(AlgebraicClosure F / F) | CompactRoots.Cong (ℓ ^ n) Y (integralTateRep A ℓ γ)} := by
  obtain ⟨d, hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have : Module.Free ℤ_[ℓ] (TateModule ℓ (A.Point (AlgebraicClosure F))) :=
    TateModule.free_of_natCard hd
  let (m : ℕ) : Finite (TateModuleLevel ℓ (A.Point (AlgebraicClosure F)) m) :=
    Nat.finite_of_card_ne_zero (by
      rw [hd m]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
  exact CompactRoots.isClosed_cong_end (integralTateRep A ℓ)
    (continuous_integralTate_orbit A ℓ) (ℓ ^ n) Y

end

end SectionConjecture.Standard

/-!
# Transport of Tate homotheties

A rational homothety from the absolute Galois group extends to any algebraically
closed overfield and has the same action on the integral Tate module.
-/

namespace SectionConjecture.Standard

open TauCeti
open LogBound.FixedField

/-- A natural-number homothety on the rational Tate module over an algebraic
closure induces the same homothety on the integral Tate module over any
algebraically closed extension, as in (11.4) (`eq:matrix`). -/
theorem exists_integralTateScalar_of_rational {F L K : Type}
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [Field K] [Algebra F K] [IsAlgClosed K] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (σ : Gal(L/F))
    (hσ : linear A L ℓ (A.map σ.toAlgHom) = n • (1 : Module.End ℚ_[ℓ] (V A L ℓ))) :
    ∃ τ : Gal(K/F), TateModule.mapLinearMap (p := ℓ) (A.map τ.toAlgHom) =
      n • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (A.Point K))) := by
  let D := algebraicClosure F K
  let φ := IsAlgClosure.equiv F L D
  let i := D.val.comp φ.toAlgHom
  let ρ (τ : Gal(K/F)) : Gal(L/F) := φ.symm.autCongr (AlgEquiv.restrictNormalHom D τ)
  have hρ : Function.Surjective ρ := φ.symm.autCongr.surjective.comp
    (surjective_restrict_algebraicClosure (F := F) (K := K))
  obtain ⟨τ, rfl⟩ := hρ σ
  have hcomp : i.comp (ρ τ).toAlgHom = τ.toAlgHom.comp i := by
    refine AlgHom.ext fun x ↦ ?_
    change ((φ (φ.symm ((AlgEquiv.restrictNormalHom D τ) (φ x)))) : K) = τ (φ x : K)
    rw [φ.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes τ D (φ x)
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let e := (tateEquivOfAlgClosed A ℓ i).conjAlgEquiv ℚ_[ℓ]
  have he : e (linear A L ℓ (A.map (ρ τ).toAlgHom)) = linear A K ℓ (A.map τ.toAlgHom) := by
    change (tateEquivOfAlgClosed A ℓ i).conj _ = _
    exact tateEquiv_conj A ℓ i _ _ fun x ↦ by
      change A.map i (A.map (ρ τ).toAlgHom x) = A.map τ.toAlgHom (A.map i x)
      rw [← A.map_comp, ← A.map_comp, hcomp]
  refine ⟨τ, ?_⟩
  obtain ⟨r, hr⟩ := AV.tate_card A K ℓ
  have : Module.Free ℤ_[ℓ] (TateModule ℓ (A.Point K)) := TateModule.free_of_natCard hr
  have hinj : Function.Injective
      (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (A.Point K))) :=
    LinearMap.baseChangeHom_injective ..
  apply hinj
  change linear A K ℓ (A.map τ.toAlgHom) = _
  rw [← he, hσ, map_nsmul, map_one, map_nsmul, map_one]

/-- Eventual rational Tate homotheties over the algebraic closure suffice for
the integral scalar assertion used in Proposition 11.1 (`eq:matrix`). -/
theorem bogomolov_of_rational_scalars
    (h : ∀ (F : Type) [Field F] [NumberField F] (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime],
      ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ σ : Gal(AlgebraicClosure F / F),
        linear A (AlgebraicClosure F) ℓ (A.map σ.toAlgHom) =
          (1 + ℓ ^ b : ℕ) • (1 : Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ))) :
    Bogomolov := by
  intro F K _ _ _ _ _ A ℓ _
  obtain ⟨b₀, h₀⟩ := h F A ℓ
  refine ⟨b₀, fun b hb ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := h₀ b hb
  exact exists_integralTateScalar_of_rational A ℓ (1 + ℓ ^ b) σ hσ

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open TauCeti LogBound.FixedField

/-- Approximating the scalar direction at finite levels over an algebraic closure
suffices for all the homotheties in Proposition 11.1 (`eq:matrix`). -/
theorem bogomolov_of_tate_direction
    (hdir : ∀ (F : Type) [Field F] [NumberField F] (A : SAV.AbVar F)
      (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ), ∃ m ≥ r, ∃ γ : Gal(AlgebraicClosure F / F),
        CompactRoots.Cong (ℓ ^ (m+r)) (1 + ℓ ^ m • 1) (integralTateRep A ℓ γ)) :
    Bogomolov := by
  apply bogomolov_of_rational_scalars
  intro F _ _ A ℓ _
  obtain ⟨d, hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have := TateModule.free_of_natCard hd
  have := TateModule.finite_of_natCard hd
  obtain ⟨b₀, hb⟩ := CompactRoots.exists_homotheties_of_direction (p := ℓ)
    (integralTateRep A ℓ) (fun n Y ↦ isClosed_integralTateRep_cong A ℓ Y n) (hdir F A ℓ)
  refine ⟨b₀, fun b h ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hb b h
  refine ⟨γ, ?_⟩
  change Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] _ (integralTateRep A ℓ γ) = _
  rw [hγ, map_nsmul, map_one]

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open TauCeti LogBound.FixedField CompactRoots

/-- The rational span of the matrix logarithms of Galois elements close to the identity.
Use the limit of normalized powers to define each logarithm. -/
noncomputable def tateLogSpan {F : Type} [Field F] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Submodule ℚ_[ℓ] (Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ)) :=
  let T := TateModule ℓ (A.Point (AlgebraicClosure F))
  let ρ := integralTateRep A ℓ
  Submodule.span ℚ_[ℓ] ((Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T).toLinearMap ''
    {L | ∃ γ, Cong (ℓ ^ 2) 1 (ρ γ) ∧ ∀ k : ℕ,
      Cong (ℓ ^ (2*k+1)) (1 + ℓ ^ k • L) (ρ γ ^ (ℓ ^ k))})

/-- The Lie algebra assertion suffices for the integral homotheties
of Lemma 8.1 (`lem:avoid`) and Proposition 11.1 (`eq:matrix`). -/
theorem bogomolov_of_mem_tateLogSpan
    (h : ∀ (F : Type) [Field F] [NumberField F] (A : SAV.AbVar F)
      (ℓ : ℕ) [Fact ℓ.Prime], 1 ∈ tateLogSpan A ℓ) :
    Bogomolov := by
  apply bogomolov_of_tate_direction
  intro F _ _ A ℓ _
  let T := TateModule ℓ (A.Point (AlgebraicClosure F))
  obtain ⟨d, hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have := TateModule.free_of_natCard hd
  let f := Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T
  have hf : Function.Injective f := LinearMap.baseChangeHom_injective ..
  let ρ := integralTateRep A ℓ
  let S : Set (Module.End ℤ_[ℓ] T) := {L | ∃ γ, Cong (ℓ ^ 2) 1 (ρ γ) ∧ ∀ k : ℕ,
    Cong (ℓ ^ (2*k+1)) (1 + ℓ ^ k • L) (ρ γ ^ (ℓ ^ k))}
  change Direction ℓ ρ 1
  refine direction_of_mem_span f.toLinearMap hf (S := S) ?_ ?_
  · rintro L ⟨γ, -, hL⟩
    exact log_limit_direction ρ hL
  · change f 1 ∈ tateLogSpan A ℓ
    rw [map_one]
    exact h F A ℓ

end SectionConjecture.Standard
