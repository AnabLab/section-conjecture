import SectionConjecture.Foundations.ValuativeLift
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.CentreAbelIso
import SectionConjecture.PartI.TensorCentre
import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.AbelIso

/-!
# Abel–Jacobi values at the centres of places

Let `X` be a curve over `K` with a coherent system of Abel–Jacobi maps `𝒥`, `Ω ⊇ K` an
algebraically closed field and `F_X` a function field of `X_Ω`, given by a flat monomorphism
`η : Spec F_X → X_Ω`. A place `Q` of `F_X/Ω` has a centre on `X_Ω`, a point of `X(Ω)`
(`placeCentre`), and `centreAbel` is the Abel–Jacobi value `ι_z(Q) ∈ J(Ω)` of this centre, for
the Abel embedding `ι_z` based at `z ∈ X(K)`.

* `placeCentre`: the centre of a place on a proper scheme over the constants;
* `centreAbel`: the Abel–Jacobi value at the centre;
* `exists_abelIso_centreAbel`: the values `ι_z(Q)` are Abel data for `F_X` (Abel's theorem and
  Jacobi inversion), and they are equivariant under `Aut(Ω/K)`, acting on `F_X` semilinearly.

These are the data of the Weil pairing used for the special Kummer classes of Lemma 4.1
(`SplitPieces.exists_specialKummerDivisor_of_isUnit`, `SplitKummer.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace SectionConjecture

open AbelKummer

section Centre

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
  (hL : TauCeti.IsFunctionField k L) {Y : Over (Spec (.of k))} [IsProper Y.hom]

/-- **The centre of a place** `R` of `L/k` on a proper scheme `Y` over `k`, for a morphism
`η : Spec L → Y`: the lift `Spec 𝒪_R → Y` of `η` (valuative criterion, `exists_valuativeLift`)
at the closed point, through the residue map `𝒪_R → k` (`R` has degree one, as `k` is
algebraically closed). -/
def placeCentre (η : SAV.spec k L ⟶ Y) (R : TauCeti.Place k L) : SAV.spec k k ⟶ Y :=
  SAV.specMap (ConstantExtension.exists_isLocalHom_residue hL R).choose ≫
    (exists_valuativeLift R.integers η).choose

end Centre

/-- A point of a base change `W_Ω` over `Ω`, as a point of `W` over `K` with values in `Ω`: the
composite `Spec Ω → W_Ω → W`. -/
def toBase {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {W : Over (Spec (.of K))}
    (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj W) : SAV.spec K Ω ⟶ W :=
  Over.homMk (c.left ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    erw [Over.w c]
    simp [SAV.spec])

/-- The base change of a smooth projective curve is proper. -/
instance SmoothProjCurve.isProper_baseChange {K : Type} [Field K] (X : SmoothProjCurve K)
    (L : Type) [Field L] [Algebra K L] : IsProper (X.baseChange L).hom :=
  (X.baseChangeModel L).proper

namespace SplitLocal

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {FX : Type} [Field FX] [Algebra Ω FX]
  (hFX : TauCeti.IsFunctionField Ω FX) (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω)

/-- **The Abel–Jacobi value at the centre of a place.** For a place `Q` of `F_X/Ω`, the value
`ι_z(c_Q) ∈ J(Ω)` of the Abel embedding based at `z` (`SplitLocal.abelValue`) at the centre
`c_Q ∈ X(Ω)` of `Q` (`placeCentre`). -/
def centreAbel (Q : TauCeti.Place Ω FX) : (ofTC 𝒥.J).Point Ω :=
  abelValue 𝒥 z (toBase (placeCentre hFX ηX Q) ≫ (LocalCover.curveSelfIso (X := X)).inv)

/-- **Abel–Jacobi with centres, over an algebraically closed field.** Let `char K = 0`. The
Abel–Jacobi values at the centres (`centreAbel`) are Abel data for `F_X` with values in `J(Ω)`:
they kill principal divisors, a degree-zero divisor with sum zero is principal, and every point of
`J(Ω)` is such a sum. Moreover `Aut(Ω/K)` acts on `F_X` by semilinear automorphisms `aut σ`
extending `σ`, and the Abel sums of degree-zero divisors are equivariant.

Proof: `F_X ≅ Frac(Ω ⊗_K K(X))` over `Ω`, compatibly with the generic points
(`JacobianGenus.exists_genericEquiv`), and the centres correspond to the `tensorCentre`s
(`ConstantExtension.tensorCentre_left_eq`). On `Frac(Ω ⊗_K K(X))` this is
`JacobianData.abel_jacobi` with `σ` acting as `σ ⊗ 1` (`extendConstants`), as in
`Standard.nonempty_galoisAbelData`; the base point `z` changes the values by a constant
(`abelValue_abelJacobi_translate`), which drops out on degree-zero divisors. -/
theorem exists_abelIso_centreAbel [CharZero K] (hηX : Flat ηX.left ∧ Mono ηX.left) :
    ∃ (ab : Standard.AbelIso hFX ((ofTC 𝒥.J).Point Ω)) (aut : (Ω ≃ₐ[K] Ω) → FX ≃+* FX)
      (haut : ∀ σ c, aut σ (algebraMap Ω FX c) = algebraMap Ω FX (σ c)),
      (∀ Q, ab.α Q = centreAbel 𝒥 z hFX ηX Q) ∧
      ∀ σ D, TauCeti.Divisor.degree D = 0 →
        abelSum ab.α (transport σ.toRingEquiv (aut σ) (haut σ) D) =
          (ofTC 𝒥.J).map (σ : Ω →ₐ[K] Ω) (abelSum ab.α D) := by
  obtain ⟨E, _, _, ξ, hflat, hmono⟩ := X.exists_genericPoint
  -- `F_X` is a fraction field of `Ω ⊗_K E`, with generic point `ηX`
  obtain ⟨_, _, _, rfl⟩ := exists_isFractionRing_tensor ξ hflat hmono ηX hηX
  -- the centres are the `tensorCentre`s
  have hc (Q : TauCeti.Place Ω FX) :
      toBase (placeCentre hFX (ConstantExtension.tensorGenericPoint ξ) Q) =
        ConstantExtension.tensorCentre ξ hFX Q := by
    apply Over.OverMorphism.ext
    rw [ConstantExtension.tensorCentre_left_eq ξ hFX Q _
      (exists_valuativeLift Q.integers (ConstantExtension.tensorGenericPoint ξ)).choose_spec _
      (ConstantExtension.exists_isLocalHom_residue hFX Q).choose_spec]
    exact Category.assoc _ _ _
  obtain ⟨q, hq⟩ := exists_abelValue_eq (Ω := Ω) 𝒥 z
  have hα : centreAbel 𝒥 z hFX (ConstantExtension.tensorGenericPoint ξ) = fun Q ↦
      SectionConjecture.abelValue (ofTC 𝒥.J) (𝒥.abelJacobi Ω (X.rationalPointOfSpec q))
        (AlgHom.id K Ω) (ConstantExtension.tensorCentre ξ hFX Q) :=
    funext fun Q ↦ by rw [centreAbel, hc, hq]
  obtain ⟨h₁, h₂, h₃⟩ :=
    𝒥.toJacobianData.abel_jacobi ξ hflat hmono hFX (X.rationalPointOfSpec q)
  refine ⟨⟨centreAbel 𝒥 z hFX (ConstantExtension.tensorGenericPoint ξ), by rwa [hα],
    by rwa [hα], by rwa [hα]⟩, fun σ ↦ ConstantExtension.extendConstants (E := E) (L := FX) σ,
    fun σ c ↦ ConstantExtension.extendConstants_algebraMap_const σ c, fun _ ↦ rfl,
    fun σ D _ ↦ abelSum_transport _ _ _ _ ((ofTC 𝒥.J).map (σ : Ω →ₐ[K] Ω)) (fun Q ↦ ?_) D⟩
  -- `ι_z` is defined over `K`, so it commutes with `σ`
  have hσ := ConstantExtension.tensorCentre_transport ξ hFX σ Q
  change abelValue 𝒥 z (toBase (placeCentre hFX _ _) ≫ _) =
    (ofTC 𝒥.J).map _ (abelValue 𝒥 z (toBase (placeCentre hFX _ Q) ≫ _))
  rw [hc, hc, map_abelValue, ← Category.assoc]
  exact congrArg (fun w ↦ abelValue 𝒥 z (w ≫ (LocalCover.curveSelfIso (X := X)).inv)) hσ

end SplitLocal

end SectionConjecture
