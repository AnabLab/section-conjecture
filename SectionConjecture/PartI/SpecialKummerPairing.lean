import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.SpecialKummerPairingPoint
import SectionConjecture.PartI.SplitLocal
import SectionConjecture.Standard.ConnectedInertia
import SectionConjecture.Standard.MultiplicativeTate
import SectionConjecture.Standard.AbelIso

/-!
# The class of a special Kummer cover

Step (B)–(C) of `SplitPieces.exists_specialKummerDivisor_of_isUnit` (`SplitKummer.lean`;
`splitlocal.tex` l.98–104, `metrodisks.tex` l.28–47): a character `χ'` of `J[p^b]` that takes a
unit value on `T_mult` gives a point `P ∈ J[p]` whose Weil pairing with `p^{b-1} J[p^b]` is `χ'`
modulo `p`, and which does not reduce to `0`.

* `SplitPieces.exists_weilPairing_point`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The point of a character nonzero on `T_mult`** (`splitlocal.tex` l.98–104,
`metrodisks.tex` l.28–47). Let `χ'` be a character of `J[p^b](ℂ_p)` that takes a unit value on
the image of some `t ∈ T_mult`, and let `α` be Abel data for a function field `F/ℂ_p` with values
in `J(ℂ_p)` whose Abel sums of degree-zero divisors are equivariant under `Aut(ℂ_p/K)`. Then there
is `P ∈ J[p](ℂ_p)` that does not reduce to `0` on the good model, such that the Weil pairing
`e_p(p^{b-1} s, P)` vanishes for every `s ∈ ker χ'`.

Proof. The levels `e_{p^m}` of the Weil pairing of `α` form a pairing `T × T → ℤ_p(1)`, which is
equivariant (`AbelIso.weilPairing_transport`); `σ` acts on `ℤ_p(1)` by the cyclotomic character.
For `t ∈ T_mult` the form `x ↦ e(x, t)` is therefore invariant under inertia, so it vanishes on
the connected part `L` (`Standard.eq_zero_of_mem_connectedTate_of_inertia`): `T_mult ⊆ L^⊥`.
Next, `χ' mod p` factors through `p^{b-1} : J[p^b] → J[p]`, and `e_p` is nondegenerate and
alternating on the `𝔽_p`-vector space `J[p]`, so `χ' mod p = e_p(p^{b-1} ·, P)` for some `P`.
If `P` reduced to `0`, it would be the image of some `l ∈ L` (lift `P` to `T`, and correct it by
`p` times a lift of the reduction, `Standard.tateReduction_surjective`), so
`e_p(t_1, P) = e(t, l) mod p = 0`, against `χ'(t_b)` being a unit. -/
theorem exists_weilPairing_point (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {b : ℕ} (hb : 1 ≤ b)
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (hunit : ∃ t ∈ Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p,
      IsUnit (χ' (torsionPoint 𝒥 p b t)))
    {F : Type} [Field F] [Algebra ℂ_[p] F] {hF : TauCeti.IsFunctionField ℂ_[p] F}
    (ab : Standard.AbelIso hF ((ofTC 𝒥.J).Point ℂ_[p]))
    (aut : (ℂ_[p] ≃ₐ[K] ℂ_[p]) → F ≃+* F)
    (haut : ∀ σ c, aut σ (algebraMap ℂ_[p] F c) = algebraMap ℂ_[p] F (σ c))
    (hab : ∀ σ D, TauCeti.Divisor.degree D = 0 →
      AbelKummer.abelSum ab.α (AbelKummer.transport σ.toRingEquiv (aut σ) (haut σ) D) =
        (ofTC 𝒥.J).map (σ : ℂ_[p] →ₐ[K] ℂ_[p]) (AbelKummer.abelSum ab.α D))
    [NeZero ((p : ℕ) : ℂ_[p])] :
    ∃ P : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ),
      𝒢.jac.reduction (comap_padicComplexInt p) (P : (ofTC 𝒥.J).Point ℂ_[p]) ≠ 0 ∧
      ∀ s : Torsion 𝒥 ℂ_[p] (p ^ b), χ' s = 0 →
        ∀ x : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ),
          (x : (ofTC 𝒥.J).Point ℂ_[p]) = p ^ (b - 1) • (s : (ofTC 𝒥.J).Point ℂ_[p]) →
            ab.weilPairing p x P = 0 := by
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  obtain ⟨t, ht, hu⟩ := hunit
  exact Standard.exists_weilPairing_point_of_orthogonal 𝒢.jac (comap_padicComplexInt p) p hb χ' ab
    (fun _ hl ↦ ab.tateForm_eq_zero_of_mem_multTate p 𝒢.jac (comap_padicComplexInt p) aut haut hab
      hl ht) hu

end SectionConjecture.SplitPieces
