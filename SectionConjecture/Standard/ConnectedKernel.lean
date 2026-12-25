import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Henselian
import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Points of connected and étale kernels under reduction

Let `𝒜` be a good model of an abelian variety `A` over a valuation subring `O` of `k`, let `Ω/k`
be an extension and `W` a valuation subring of `Ω` over `O`. For a homomorphism `φ : 𝒜 → 𝒜'` of
group schemes over `O`, the two halves of the connected–étale sequence behave differently under
the reduction of points `A(Ω) → 𝒜(κ(W))` (`GoodModel.reduction`):

* `Standard.reduction_eq_zero_of_comp_eq_one`: if `O` is henselian and the kernel of `φ` is
  finite and connected, then every point of `A(Ω)` that `φ` kills reduces to zero;
* `Standard.comp_eq_one_of_reduction_eq_zero`: if `φ ≫ ψ = [N]` with `ψ` étale, then every
  `N`-torsion point that reduces to zero is killed by `φ`.

Draft §4, `splitlocal.tex` l.15–26: with the connected–étale sequence `0 → G⁰ → G → G^ét → 0` of
`G = 𝒜[p^n]`, `[p^n] = ψ ∘ φ` (`AV.exists_etaleFactor_pow`), these show that the points of the
kernel of `φ` are the points of `A[p^n]` that reduce to zero (used in
`PartI/SplitNear/EtaleTower.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O)

/-- **Standard result.** (Points of a connected kernel reduce to zero.) Let `O` be a henselian
valuation ring and `φ : 𝒜 → 𝒜'` a finite homomorphism of group schemes over `O`, with `𝒜'`
separated and with connected kernel `K`. If `φ` kills a point `t ∈ A(Ω)`, then `t` reduces to
zero in `𝒜(κ(W))`.

As a base change of `φ`, `K = Spec B` is finite over `O`. A finite algebra over a henselian
local ring is a product of local rings (Stacks Project, Lemma 10.153.3, Tag 04GG), so `B` is
local, as `K` is connected. The unit section `B → O` shows that the residue field of `B` is the
residue field of `O`. Hence `K` has only one `κ(W)`-point over `O`: the reduction of the unit.
Since `𝒜'` is separated, the extension of `t` over `W` (valuative criterion) is a `W`-point of
`K`, so its reduction is the unit. This is the connected part of the connected–étale sequence:
J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§1.4.

Searched Mathlib, TauCeti and openai/math. None of them has the reduction of points of a
connected finite group scheme. -/
theorem reduction_eq_zero_of_comp_eq_one [HenselianLocalRing O] {𝒜' : Over (Spec (.of O))}
    [GrpObj 𝒜'] [IsSeparated 𝒜'.hom] (φ : 𝒜.sch ⟶ 𝒜') [IsMonHom φ] [IsFinite φ.left]
    (hφ : ConnectedSpace (pullback φ η[𝒜']).left)
    (t : A.Point Ω) (ht : Additive.toMul (𝒜.genericPoint t) ≫ φ = 1) :
    𝒜.reduction hW t = 0 := by
  sorry

/-- **Standard result.** (Points of an étale kernel are determined by their reduction.) Let
`φ : 𝒜 → 𝒜'` and `ψ : 𝒜' → 𝒜` be homomorphisms of group schemes over `O` with `ψ` étale and
`φ ≫ ψ = [N]`. If `t ∈ A(Ω)` is an `N`-torsion point that reduces to zero in `𝒜(κ(W))`, then
`φ` kills `t`.

The extension `x` of `t` over `W` (valuative criterion) is killed by `[N]`, so `φ ∘ x` is a
`W`-point of the kernel `E` of `ψ`, which is étale over `O`. Its reduction is `φ` of the reduction
of `x`, the unit. The diagonal of the unramified morphism `E → Spec O` is an open immersion
(Stacks Project, Lemma 29.35.13), so the locus where `φ ∘ x` and the unit section agree is an open
subset of `Spec W`. It contains the closed point, so it is all of the local scheme `Spec W`, and
`φ ∘ x` is the unit. Compare SGA 1, Exposé I, Corollaire 5.3: two sections of an unramified
separated scheme over a connected base that agree at one point are equal. This is the étale part
of the connected–étale sequence: J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields
(Driebergen, 1966), Springer 1967, §1.4.

Searched Mathlib, TauCeti and openai/math. Mathlib has that unramified morphisms locally of finite
type have open diagonal (`FormallyUnramified.isOpenImmersion_diagonal`), but none of them has
this statement about the reduction of points. -/
theorem comp_eq_one_of_reduction_eq_zero {𝒜' : Over (Spec (.of O))} [GrpObj 𝒜']
    (φ : 𝒜.sch ⟶ 𝒜') (ψ : 𝒜' ⟶ 𝒜.sch) [IsMonHom φ] [IsMonHom ψ] [Etale ψ.left] {N : ℕ}
    (h : φ ≫ ψ = 𝟙 𝒜.sch ^ N) (t : A.Point Ω) (htN : N • t = 0)
    (ht : 𝒜.reduction hW t = 0) : Additive.toMul (𝒜.genericPoint t) ≫ φ = 1 := by
  sorry

end SectionConjecture.Standard
