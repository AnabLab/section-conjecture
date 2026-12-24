import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.Foundations.GaloisDense
import SectionConjecture.Foundations.AbelianImage
import SectionConjecture.Standard.AbelianCoverPullback
import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.PartI.DeckGalois

/-!
# The factors `F_n` of Theorem 5.1

Draft §5, splitglobal.tex l.49–57: the retained endomorphism `E_n` of `J_n` over `K̄`
(`CoverTower.retainedEnd`) is defined over `K`, and its image is an abelian variety `F_n` over `K`
with `a : J_n → F_n` surjective and `i : F_n → J_n` a closed immersion, `(i ∘ a)_{K̄} = E_n`. These
are the factors that `metrotower` takes as parameters (its `Fn`, `a`, `i`, `ha`, `hi`, `hai`).

* `CoverTower.galoisConjAut_τ`: Galois conjugation acts on the deck transformations through the
  Galois action on `T_n = J_X[p^n]`: `σ τ_n(t) σ⁻¹ = τ_n(σ t)`. The geometric inputs (deck
  transformations are determined by `π_n` and `φ_n`, and `φ_n ∘ σ - φ_n` is constant) are in
  PartI/DeckGalois.lean.
* `CoverTower.galoisConjEndRing_retainedEnd`: `E_n` is fixed by Galois conjugation, since `σ`
  permutes the translations and the set of retained kernels (`mapAut_retainedNum`,
  `mem_levelSubgroups_map_iff`).
* `CoverTower.exists_factor`: `E_n` descends to `K` (`exists_end_of_galoisTensorHom_injective`),
  its square is `|T_n|` times itself (`retainedNum_mul_self`), so it cuts out a factor
  (`AbelianVariety.exists_factor_of_mul_self`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- The action of `σ ∈ G_K` on `T_n = J_X[p^n]`, as an automorphism. -/
def galLevelEquiv (σ : Gal(K̄/K)) (n : ℕ) : 𝒞.Deck n ≃* 𝒞.Deck n where
  toFun := 𝒞.galLevel σ n
  invFun := 𝒞.galLevel σ⁻¹ n
  left_inv x := DFunLike.congr_fun (𝒞.galLevel_inv_comp σ n) x
  right_inv x := by simpa using DFunLike.congr_fun (𝒞.galLevel_inv_comp σ⁻¹ n) x
  map_mul' := map_mul _

/-- `E_n² = |T_n| E_n`, from `retainedNum² = |T_n| retainedNum`. -/
theorem retainedEnd_mul_self [CharZero K] (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) (n : ℕ) :
    𝒞.retainedEnd ℋ n * 𝒞.retainedEnd ℋ n = Nat.card (𝒞.Deck n) • 𝒞.retainedEnd ℋ n := by
  have := 𝒞.finite_deck n
  let _ : Fintype (𝒞.Deck n) := Fintype.ofFinite _
  unfold retainedEnd
  dsimp only
  rw [← map_mul, GroupRing.retainedNum_mul_self Fact.out, map_zsmul,
    natCast_zsmul]

/-- **The deck transformations are Galois-equivariant**: `σ τ_n(t) σ⁻¹ = τ_n(σ t)` on
`C_{n,K̄}`, for `σ ∈ Gal(K̄/K)` and `t ∈ T_n = J_X[p^n]`.

Proof. By `eq_τ_hom` it suffices that `σ τ_n(t) σ⁻¹` lies over `X_{K̄}` (as `π_n` is defined over
`K`) and that `φ_n ∘ σ τ_n(t) σ⁻¹ = φ_n + σ t`. Write `φ_n ∘ σ = φ_n + c_σ` with `c_σ` constant
(`exists_galoisConjOver_comp_φ`). Then
`φ_n ∘ σ τ_n(t) σ⁻¹ = φ_n + c_σ + σ(t) + σ(c_{σ⁻¹})`, and `c_σ + σ(c_{σ⁻¹}) = 0` from
`σ σ⁻¹ = 1`. -/
theorem galoisConjAut_τ [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (σ : Gal(K̄/K)) (n : ℕ) (t : 𝒞.Deck n) :
    galoisConjAut σ (𝒞.C n).toOver (𝒞.τ n t) = 𝒞.τ n (𝒞.galLevel σ n t) := by
  refine Iso.ext ?_
  rw [galoisConjAut_hom]
  refine 𝒞.eq_τ_hom hF hcont hres hab n _ _ ?_ ?_
  · have hfix : galoisConjHom σ ((baseChangeOver K K̄).map (𝒞.π n)) =
        (baseChangeOver K K̄).map (𝒞.π n) :=
      (galoisConjHom_eq_self_iff σ _).2 (galoisConj_naturality (𝒞.π n) σ)
    calc galoisConjHom σ (𝒞.τ n t).hom ≫ (baseChangeOver K K̄).map (𝒞.π n)
        = galoisConjHom σ (𝒞.τ n t).hom ≫ galoisConjHom σ ((baseChangeOver K K̄).map (𝒞.π n)) := by
          rw [hfix]
      _ = (baseChangeOver K K̄).map (𝒞.π n) := by
          rw [← galoisConjHom_comp, 𝒞.τ_π, hfix]
  · obtain ⟨c, hc⟩ := 𝒞.exists_galoisConjOver_comp_φ σ n
    obtain ⟨c', hc'⟩ := 𝒞.exists_galoisConjOver_comp_φ σ⁻¹ n
    have hcoc : (toSpecOver ((𝒞.C n).baseChange K̄) ≫ c) *
        (toSpecOver ((𝒞.C n).baseChange K̄) ≫ SAV.specMap σ.toAlgHom ≫ c') = 1 := by
      have h := congrArg (galoisConjOver σ (𝒞.C n).toOver ≫ ·) hc'
      rw [← Category.assoc, galoisConjOver_mul_inv, Category.id_comp, MonObj.comp_mul, hc,
        galoisConjOver_toSpecOver_assoc, mul_assoc] at h
      exact mul_eq_left.mp h.symm
    have hpt : SAV.specMap σ.toAlgHom ≫ 𝒞.deckPt t = 𝒞.deckPt (𝒞.galLevel σ n t) := rfl
    have hτ : (Over.map sK̄).map (𝒞.τ n t).hom ≫ 𝒞.φ n =
        𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt t) := 𝒞.τ_φ n t
    rw [map_galoisConjHom, Category.assoc, Category.assoc, hc', MonObj.comp_mul, hτ,
      map_toSpecOver_assoc, MonObj.comp_mul,
      MonObj.comp_mul, hc, galoisConjOver_toSpecOver_assoc, galoisConjOver_toSpecOver_assoc,
      hpt, mul_right_comm (𝒞.φ n * _), mul_assoc (𝒞.φ n), hcoc, mul_one]

/-- **`E_n` is fixed by Galois conjugation**, when `σ τ_n(t) σ⁻¹ = τ_n(σ t)` and `ℋ` is
`G_K`-stable: `σ` permutes the deck transformations through `galLevel σ`, which preserves the set
of retained kernels (`mem_levelSubgroups_map_iff`), so it fixes `retainedNum`
(`mapAut_retainedNum`). -/
theorem galoisConjEndRing_retainedEnd [CharZero K]
    (hτ : ∀ (σ : Gal(K̄/K)) (n : ℕ) (t : 𝒞.Deck n),
      galoisConjAut σ (𝒞.C n).toOver (𝒞.τ n t) = 𝒞.τ n (𝒞.galLevel σ n t))
    {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (σ : Gal(K̄/K)) (n : ℕ) :
    galoisConjEndRing (𝒞.𝒥 n).J σ (𝒞.retainedEnd ℋ n) = 𝒞.retainedEnd ℋ n := by
  have := 𝒞.finite_deck n
  let _ : Fintype (𝒞.Deck n) := Fintype.ofFinite _
  unfold retainedEnd
  dsimp only
  set ψ := ((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n)).comp (𝒞.τ n)
  have h : (galoisConjEndRing (𝒞.𝒥 n).J σ).toRingHom.comp
      (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange K̄)) (𝒞.Deck n) ψ).toRingHom =
      (MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange K̄)) (𝒞.Deck n)
        ψ).toRingHom.comp (GroupRing.mapAut (𝒞.galLevelEquiv σ n)) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [MonoidAlgebra.lift_single]
    · intro t
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, one_smul]
      rw [galoisConjEndRing_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
        ← SmoothProjCurve.AbelJacobiSystem.autAction_galoisConjAut, hτ]
      rfl
  have h' := congrArg (· (GroupRing.retainedNum p n (𝒞.levelSubgroups ℋ n))) h
  simp only [RingHom.coe_comp, Function.comp_apply] at h'
  refine h'.trans ?_
  rw [GroupRing.mapAut_retainedNum (𝒞.galLevelEquiv σ n)
    (𝒞.mem_levelSubgroups_map_iff hℋG σ n)]
  rfl

/-- **The factor `F_n`** (splitglobal.tex l.49–57): an abelian variety over `K` with
`a : J_n → F_n` surjective and `i : F_n → J_n` a closed immersion such that `(i ∘ a)_{K̄}` is the
retained endomorphism `E_n`. `E_n` is fixed by Galois conjugation
(`galoisConjEndRing_retainedEnd`), so it is the base change of an endomorphism `e` of `J_n` over
`K` (`exists_end_of_galoisTensorHom_injective`), with `e² = |T_n| e` (`retainedEnd_mul_self`);
its image is `F_n` (`AbelianVariety.exists_factor_of_mul_self`). -/
theorem exists_factor [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ) (n : ℕ) :
    ∃ (Fn : AbelianVariety K) (a : (𝒞.𝒥 n).J ⟶ Fn) (i : Fn ⟶ (𝒞.𝒥 n).J),
      AlgebraicGeometry.Surjective (Hom.toOverHom a).left ∧
      IsClosedImmersion (Hom.toOverHom i).left ∧
      Hom.baseChange (a ≫ i) K̄ = End.toHom (𝒞.retainedEnd ℋ n) := by
  obtain ⟨e, he⟩ := exists_end_of_galoisTensorHom_injective
    (Standard.galoisTensorHom_injective K K̄) (𝒞.𝒥 n).J (𝒞.retainedEnd ℋ n)
    (𝒞.galoisConjEndRing_retainedEnd (𝒞.galoisConjAut_τ hF hcont hres hab) hℋG · n)
  have hsq : e * e = Nat.card (𝒞.Deck n) • e := by
    apply End.toHom_injective
    apply AbelianVariety.baseChange_injective (L := K̄)
    rw [← End.toHom_baseChange, ← End.toHom_baseChange, map_mul, map_nsmul, he,
      𝒞.retainedEnd_mul_self]
  obtain ⟨B, a, i, hai, -, ha, hi⟩ := AbelianVariety.exists_factor_of_mul_self e _ hsq
  exact ⟨B, a, i, ha, hi, by rw [hai, ← End.toHom_baseChange, he]⟩

end CoverTower

end SectionConjecture
