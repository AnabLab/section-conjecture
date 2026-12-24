import SectionConjecture.PartI.MetroClasses
import SectionConjecture.Standard.GaloisLocalization
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# The local pairing in the regular representation is perfect (P2)

Draft §5, splitglobal.tex l.328–346, step P2 (#707) of the plan for Theorem 5.1. For a finite
extension `k` of `ℚ_ℓ` over `K` (in the draft `k = K_v`), the local group `Π_v` is the pullback of
`Π` along the decomposition map `G_k → G_K → G`. For an open subgroup `P` of `Γ` (in the draft
`P_j`), the coefficients are `ℚ_p[Γ/P](1)`, restricted to `Π_v`: "Use on this local group the cup
pairing from the regular dot product, followed by the trace `H⁴(Π_v, ℚ_p(2)) ≃ ℚ_p`. […] It is
perfect."

* `ratPermRep s χ P`: the representation `ℚ_p[Γ/P](1)` of `Π`, functions on `Γ/P` with `Π`
  acting through `Γ` by translation and twisted by `χ`.
* `ratTwistRep χ e`: the representation `ℚ_p(χ^e)` of `Π`. For `e = 2` and the cyclotomic `χ`
  this is `ℚ_p(2)`.
* `dotPairing s χ P`: the regular dot product `ℚ_p[Γ/P](1) × ℚ_p[Γ/P](1) → ℚ_p(2)`,
  `(φ, ψ) ↦ ∑ₓ φ(x) ψ(x)`, as a `TopPairing`.
* `localPairing_perfect` (`sorry`): restricted to `Π_v`, `H²` is finite dimensional, `H⁴` with
  coefficients `ℚ_p(2)` is one dimensional, and the cup product `H² × H² → H⁴` is perfect.
  Perfectness is stated without the trace: both kernels of the pairing are zero. Since `H⁴` is
  a line, any isomorphism `H⁴ ≃ ℚ_p` then gives a perfect pairing into `ℚ_p`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Rep

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

/-- The character `χ` with values in `ℚ_p`. -/
def ratChar (χ : G →* ℤ_[p]ˣ) : G →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp χ

/-- The action of `Γ` on `ℚ_p`-valued functions on `Γ ⧸ H`: `(γ • φ)(x) = φ(γ⁻¹ • x)`. -/
def ratPermAction (H : Subgroup (Gamma ρ)) :
    Gamma ρ →* ((Gamma ρ ⧸ H → ℚ_[p]) →L[ℚ_[p]] (Gamma ρ ⧸ H → ℚ_[p])) where
  toFun g := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_smul]

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **The permutation module `ℚ_p[Γ/P](1)`** as a representation of `Π` (draft §5,
splitglobal.tex l.313–319): functions on `Γ/P`, with `Π` acting through `Γ` by translation,
twisted by `χ`. -/
abbrev ratPermRep (P : Subgroup (Gamma ρ)) : TopRep ℚ_[p] (OuterPullback ρ) :=
  twistRep ((ratChar p χ).comp (OuterPullback.proj ρ))
    (TopRep.res (AbelianSplitting.toGammaHom ρ s)
      (TopRep.of (ContRepresentation.ofMonoidHom (ratPermAction p P))))

/-- The representation `ℚ_p(χ^e)` of `Π`. -/
abbrev ratTwistRep (e : ℕ) : TopRep ℚ_[p] (OuterPullback ρ) :=
  twistRep (((ratChar p χ) ^ e).comp (OuterPullback.proj ρ))
    (trivialRep ℚ_[p] ℚ_[p] (OuterPullback ρ))

open scoped Classical in
/-- **The regular dot product** `ℚ_p[Γ/P](1) × ℚ_p[Γ/P](1) → ℚ_p(2)`, `(φ, ψ) ↦ ∑ₓ φ(x) ψ(x)`
(draft §5, splitglobal.tex l.328–330), for `P` of finite index. -/
def dotPairing (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] :
    TopPairing (ratPermRep p s χ P) (ratPermRep p s χ P) (ratTwistRep p χ 2) :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ P)
  { bil := LinearMap.mk₂ ℚ_[p] (fun φ ψ : Gamma ρ ⧸ P → ℚ_[p] ↦ ∑ x, φ x * ψ x)
      (fun φ φ' ψ ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_left_comm])
    cont := by
      refine continuous_finsetSum _ fun x _ ↦ ?_
      exact ((continuous_apply x).comp continuous_fst).mul
        ((continuous_apply x).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      set c := ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p])
      set γ := AbelianSplitting.toGammaHom ρ s g
      change ∑ x, (c • φ (γ⁻¹ • x)) * (c • ψ (γ⁻¹ • x)) =
        (((ratChar p χ ^ 2) (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) • ∑ x, φ x * ψ x
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun x ↦ ?_
      simp only [MulAction.toPerm_apply, smul_eq_mul, pow_two, Units.val_mul,
        MonoidHom.mul_apply, c]
      ring }

end Rep

section Perfect

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]
  [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The local outer action `G_k → G_K → G → Out(Δ)` along the decomposition map of `ι`. -/
abbrev localOuter : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p) :=
  ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)

/-- The map `Π_v → Π` of the local group into the global one. -/
abbrev localToGlobal : OuterPullback (localOuter p π k ι (ρ := ρ)) →* OuterPullback ρ :=
  OuterPullback.comap ρ (π.comp (Standard.decompHom ι).toMonoidHom)

include ℓ in
/-- **The local pairing in the regular representation is perfect** (draft §5, splitglobal.tex
l.328–346). Let `F/K` be the function field of a curve of genus `g ≥ 1` over a number field, and
`ρ : G → Out(Δ)` an outer action on `Δ = GeomProP K F p` through which the outer action of
`π₁(X)` descends along `π : G_K → G`, with `χ ∘ π` the cyclotomic character. Let `k` be a finite
extension of `ℚ_ℓ` over `K`, `ι : K̄ → k̄` an embedding, `Π_v → Π` the pullback along the
decomposition map, and `P ≤ Γ` an open subgroup of finite index. With coefficients `ℚ_p[Γ/P](1)`
restricted to `Π_v`:
* `H²(Π_v, ℚ_p[Γ/P](1))` is finite dimensional;
* `H⁴(Π_v, ℚ_p(2))` is one dimensional (geometric trace followed by the local invariant);
* the cup product `H² × H² → H⁴` of the dot product has zero left and right kernels.

Proof sketch (l.331–346). By Shapiro, the pairing is the sum of the pairings on
`H²(Π_w, ℚ_p(1))` for the open subgroups `Π_w` of `Π_v` given by the double cosets
`Π_v \ Π / s⁻¹ P`. Each `Π_w` is the group of a curve `C_w` over a finite extension `L_w` of `k`.
Its Hochschild–Serre filtration has graded pieces `H²(L_w, ℚ_p(1))`, `H¹(L_w, V_pJ_{C_w})` and
`H⁰(L_w, ℚ_p)`. The outer pieces are lines in perfect duality. The middle piece carries the
local Tate pairing, which is perfect through the polarization. `H⁰(L_w, V_pJ) = 0`, since local
torsion is finite, and `H²(L_w, V_pJ) = 0` by duality, so no differential affects the outer
pieces. -/
theorem localPairing_perfect (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] :
    let v := localToGlobal (ρ := ρ) p π k ι
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (TopRep.res v (ratPermRep p s χ P))) ∧
      Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (TopRep.res v (ratTwistRep p χ 2))) = 1 ∧
      Function.Injective (((dotPairing p s χ P).res v).cup 2 2) ∧
      Function.Injective (((dotPairing p s χ P).res v).cup 2 2).flip := by
  sorry

end Perfect

end SectionConjecture

end
