import SectionConjecture.PartI.RetainedFactor
import SectionConjecture.PartI.SplitField.Image

/-!
# The deck action on the factors `F_n`

Draft §7, layerfinite.tex l.101–110 (proof of Proposition 7.2): the deck transformations of the
cover act on the factor `F_n` of `J_n` cut out by the retained endomorphism `E_n`
(`CoverTower.exists_factor`), compatibly with `a : J_n → F_n`, and an element of the group ring
that kills `retainedNum` acts on `F_n` as `0`. This is what makes the coordinates of the image of
the cover space in `∏_σ F_n^σ` carry the retained characters only.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The factor `F_n` inherits the deck action** (layerfinite.tex l.101–110). Let `F_n` be a
factor of `J_n` with `a : J_n → F_n` surjective, `i : F_n → J_n` a closed immersion and
`(i ∘ a)_{K̄} = E_n`, the retained endomorphism. Then the deck action `ρ` of `T_n` on `J_n`
over `K̄` (through `𝒞.τ n` and `autAction`) descends to an action `β` on `F_n` over `K̄` with
`β(t) ∘ a = a ∘ ρ(t)`, and every element of `ℤ[T_n]` that kills `retainedNum` acts on `F_n`
as `0`.

Proof:
* `ρ(t)` commutes with `E_n`, the image of `retainedNum` in the commutative ring `ℤ[T_n]`. So
  `ρ(t) ∘ i` maps `F_n` into the image of `E_n`, which is `i(F_n)`. As `F_{n,K̄}` is reduced,
  it factors through the closed immersion `i` (Stacks 0356, `IsClosedImmersion.lift`; compare
  the private `lift_abelian_closed_immersion` in PartI/SplitField/Image.lean) as `i ∘ β(t)`. Then
  `i ∘ β(t) ∘ a = ρ(t) ∘ E_n = E_n ∘ ρ(t) = i ∘ a ∘ ρ(t)`, and `i` is a monomorphism, so
  `β(t) ∘ a = a ∘ ρ(t)`. This determines `β(t)`, as `a` is an epimorphism, so `β` is a
  homomorphism.
* By linearity `β(r) ∘ a = a ∘ ρ(r)` for `r ∈ ℤ[T_n]`. If `r · retainedNum = 0`, then
  `i ∘ a ∘ ρ(r) = E_n ∘ ρ(r)` is the image of `retainedNum · r = 0`. So `a ∘ ρ(r) = 0`, as `i` is a
  monomorphism; hence `β(r) ∘ a = 0` and `β(r) = 0`, as `a` is an epimorphism.

The base changes of `a` and `i` to `K̄` are again surjective and a closed immersion
(`SplitPieces.baseChangeHom_isPullback`). -/
theorem exists_factorAction [CharZero K] (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) (n : ℕ)
    (Fn : AbelianVariety K) (a : (𝒞.𝒥 n).J ⟶ Fn) (i : Fn ⟶ (𝒞.𝒥 n).J)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (hi : IsClosedImmersion (Hom.toOverHom i).left)
    (hai : Hom.baseChange (a ≫ i) K̄ = End.toHom (𝒞.retainedEnd ℋ n)) :
    haveI := 𝒞.finite_deck n
    letI := Fintype.ofFinite (𝒞.Deck n)
    ∃ β : 𝒞.Deck n →* AbelianVariety.End (Fn.baseChange K̄),
      (∀ t, Hom.baseChange a K̄ ≫ End.toHom (β t) =
        End.toHom ((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n) (𝒞.τ n t)) ≫ Hom.baseChange a K̄) ∧
      ∀ r : MonoidAlgebra ℤ (𝒞.Deck n),
        r * GroupRing.retainedNum p n (𝒞.levelSubgroups ℋ n) = 0 →
          MonoidAlgebra.lift ℤ (AbelianVariety.End (Fn.baseChange K̄)) (𝒞.Deck n) β r = 0 := by
  have := 𝒞.finite_deck n
  let := Fintype.ofFinite (𝒞.Deck n)
  -- the data over `K̄`
  set aK := Hom.baseChange a K̄
  set iK := Hom.baseChange i K̄
  let ρ := ((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n)).comp (𝒞.τ n)
  let num := GroupRing.retainedNum p n (𝒞.levelSubgroups ℋ n)
  let E := MonoidAlgebra.lift ℤ (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange K̄)) (𝒞.Deck n) ρ num
  have hE : aK ≫ iK = End.toHom E := by
    rw [← Hom.baseChange_comp]
    exact hai
  have haK : Surjective (Hom.toSchemeHom aK) :=
    MorphismProperty.of_isPullback (SplitPieces.baseChangeHom_isPullback (K := K̄) a).flip ha
  have hiK : IsClosedImmersion (Hom.toSchemeHom iK) :=
    MorphismProperty.of_isPullback (SplitPieces.baseChangeHom_isPullback (K := K̄) i).flip hi
  -- `aK` is an epimorphism and `iK` a monomorphism
  have hepi {C : AbelianVariety K̄} (g h : Fn.baseChange K̄ ⟶ C) (hgh : aK ≫ g = aK ≫ h) :
      g = h := by
    apply AbelianVariety.Hom.ext
    have h' := congrArg AbelianVariety.Hom.toSchemeHom hgh
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at h'
    refine ext_of_isDominant_of_isSeparated C.toOver.hom ?_
      (AbelianVariety.Hom.toSchemeHom aK) h'
    simp only [AbelianVariety.Hom.toSchemeHom_comp_hom]
  have hmono {C : AbelianVariety K̄} (g h : C ⟶ Fn.baseChange K̄) (hgh : g ≫ iK = h ≫ iK) :
      g = h := by
    apply AbelianVariety.Hom.ext
    have h' := congrArg AbelianVariety.Hom.toSchemeHom hgh
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at h'
    exact (cancel_mono _).mp h'
  -- `E` commutes with the image of the group ring
  have hcomm (x : MonoidAlgebra ℤ (𝒞.Deck n)) :
      MonoidAlgebra.lift ℤ _ (𝒞.Deck n) ρ x * E = E * MonoidAlgebra.lift ℤ _ (𝒞.Deck n) ρ x := by
    simp only [E, ← map_mul, mul_comm]
  have hρ (t : 𝒞.Deck n) : MonoidAlgebra.lift ℤ _ (𝒞.Deck n) ρ (MonoidAlgebra.of ℤ _ t) = ρ t :=
    MonoidAlgebra.lift_of ρ t
  -- `ρ(t) ∘ iK` factors through `iK`
  have hdom := IsSchemeTheoreticallyDominant.of_isDominant (Hom.toSchemeHom aK)
  have hker {C : AbelianVariety K̄} (g : Fn.baseChange K̄ ⟶ C) :
      (Hom.toSchemeHom (aK ≫ g)).ker = (Hom.toSchemeHom g).ker := by
    rw [Hom.toSchemeHom_comp, Scheme.Hom.ker_comp, hdom.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
  have hlift (t : 𝒞.Deck n) : ∃ b : Fn.baseChange K̄ ⟶ Fn.baseChange K̄,
      b ≫ iK = iK ≫ End.toHom (ρ t) := by
    refine AbelianVariety.exists_comp_eq_of_ker_le _ _ ?_
    rw [← hker iK, ← hker (iK ≫ End.toHom (ρ t)), ← Category.assoc, hE, ← End.toHom_mul,
      ← hρ t, hcomm, End.toHom_mul]
    exact Scheme.Hom.le_ker_comp _ _
  choose b hb using hlift
  have hab (t : 𝒞.Deck n) : aK ≫ b t = End.toHom (ρ t) ≫ aK := by
    apply hmono
    rw [Category.assoc, hb, ← Category.assoc, hE, ← End.toHom_mul, ← hρ t, hcomm, End.toHom_mul,
      hρ t, Category.assoc, hE]
  let β : 𝒞.Deck n →* AbelianVariety.End (Fn.baseChange K̄) :=
    { toFun := fun t ↦ End.ofHom (b t)
      map_one' := by
        rw [← End.toHom_inj, End.toHom_ofHom, End.toHom_one]
        apply hepi
        rw [hab, map_one, End.toHom_one, Category.id_comp, Category.comp_id]
      map_mul' := fun s t ↦ by
        rw [← End.ofHom_comp]
        congr 1
        apply hepi
        rw [hab, map_mul, End.toHom_mul, Category.assoc, ← hab, ← Category.assoc, ← hab,
          Category.assoc] }
  have hβ (t : 𝒞.Deck n) : End.toHom (β t) = b t := rfl
  refine ⟨β, fun t ↦ by rw [hβ]; exact hab t, fun r hr ↦ ?_⟩
  -- linearity of `aK ≫ β(·) = ρ(·) ≫ aK`
  have hlin (x : MonoidAlgebra ℤ (𝒞.Deck n)) :
      aK ≫ End.toHom (MonoidAlgebra.lift ℤ _ (𝒞.Deck n) β x) =
        End.toHom (MonoidAlgebra.lift ℤ _ (𝒞.Deck n) ρ x) ≫ aK := by
    induction x using MonoidAlgebra.induction_on with
    | of t => rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, hβ]; exact hab t
    | add x y hx hy => rw [map_add, map_add, End.toHom_add, End.toHom_add,
      Hom.comp_mul, Hom.mul_comp, hx, hy]
    | smul z x hx => rw [map_zsmul, map_zsmul, End.toHom_zsmul, End.toHom_zsmul,
      Hom.comp_zpow, Hom.zpow_comp, hx]
  -- `ρ(r) ∘ aK = 0`, as `iK` is a monomorphism and `E ρ(r) = ρ(num r) = 0`
  have hρr : End.toHom (MonoidAlgebra.lift ℤ _ (𝒞.Deck n) ρ r) ≫ aK = 1 := by
    apply hmono
    rw [Category.assoc, hE, ← End.toHom_mul, ← map_mul, mul_comm, hr, map_zero, End.toHom_zero,
      Hom.one_comp]
  rw [← End.toHom_inj, End.toHom_zero]
  apply hepi
  rw [hlin, hρr, Hom.comp_one]

end CoverTower

end SectionConjecture
