import SectionConjecture.PartI.CentreAbel
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.Standard.WeilPairingDeck

/-!
# The Kummer root in the cyclic cover

Step (E) of `SplitPieces.exists_specialKummerDivisor_of_isUnit` (`SplitKummer.lean`;
`splitlocal.tex` l.98–104): if `div a = p D` on `F_X` and the Weil pairing of `[D] ∈ J[p]` with
`p^{b-1} ker χ'` vanishes, then `a` has a `p`-th root in the function field of `D_χ = C_b / ker χ'`.

* `SplitPieces.exists_root_of_weilPairing_eq_zero`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **A Kummer class orthogonal to `ker χ'` is split by `D_χ`** (`splitlocal.tex` l.98–104).
Let `F_X ⊆ F_{D_χ}` be the function fields over `ℂ_p` of `X` and of `D_χ = C_b / ker χ'`, `α` the
Abel–Jacobi values at the centres of the places of `F_X` (`centreAbel`, Abel data by `hα`), and
`a ∈ F_X` with `div a = p D`, where `P = Σ_α D ∈ J[p]`. If `e_p(p^{b-1} s, P) = 0` for every
`s ∈ ker χ'`, then `a` is a `p`-th power in `F_{D_χ}`.

Proof. Let `F_C ⊇ F_{D_χ}` be the function field of `(C_b)_{ℂ_p}`, which is Galois over `F_{D_χ}`
with group `ker χ'` acting by the translations (`CoverQuotient.exists_functionField_cover`,
`CoverQuotient.isGalois_functionField`), and `L` a Galois closure over `F_{D_χ}` of `F_C(a^{1/p})`.
The generic point of `C_b` gives `Φ ∈ J(F_C)` with `p^b Φ = ι_z`; its values `β(R)` at the centres
of the places `R` of `L` kill principal divisors (`AbelKummer.abelSum_principal_of_specializesAt`),
`p^b β(R) = α(R|_{F_X})`, and `β(τ R) = β(R) + t` when `τ` acts on `F_C` as the translation by
`t ∈ ker χ'`. By the deck formula (`Standard.apply_root_eq_of_weilPairing_eq_zero`, with
`m = p^{b-1}`, `n = p`), every `τ ∈ Gal(L/F_{D_χ})` fixes the root `u` of `a`, so `u ∈ F_{D_χ}`. -/
theorem exists_root_of_weilPairing_eq_zero (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K} {b : ℕ} (hb : 1 ≤ b)
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ab : Standard.AbelIso hFX ((ofTC 𝒥.J).Point ℂ_[p]))
    (hα : ∀ Q, ab.α Q = centreAbel 𝒥 z hFX ηX Q)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX)
    [NeZero ((p : ℕ) : ℂ_[p])] {a : FXˣ} {D : TauCeti.Divisor ℂ_[p] FX}
    (ha : TauCeti.Divisor.principal hFX a = (p : ℤ) • D)
    (P : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ))
    (hP : (P : (ofTC 𝒥.J).Point ℂ_[p]) = AbelKummer.abelSum ab.α D)
    (h : ∀ s : Torsion 𝒥 ℂ_[p] (p ^ b), χ' s = 0 →
      ∀ x : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ),
        (x : (ofTC 𝒥.J).Point ℂ_[p]) = p ^ (b - 1) • (s : (ofTC 𝒥.J).Point ℂ_[p]) →
          ab.weilPairing p x P = 0) :
    ∃ y : FDχ, y ^ p = algebraMap FX FDχ a := by
  sorry

end SectionConjecture.SplitPieces
