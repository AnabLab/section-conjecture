import SectionConjecture.Foundations.Jacobian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Pullbacks of multiplication by `N` along an Albanese map of a curve are connected

Draft §2, `intnorms.tex` l.13–15: "These are geometrically connected curves. Indeed the Abel map
induces an isomorphism on geometric abelianized fundamental groups." Applied to the Abel map of
`LocalCover`, this is the one input of `LocalCover.exists_smoothProjCurve`
(`PartI/LocalCoverCurve.lean`) that is not proved there.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a field
`k` of characteristic zero, `x₀ ∈ X(k)`, and `a : X → A` an Albanese morphism for `(X, x₀)` (so
`A` is the Jacobian of `X` and `a` the Abel map at `x₀`). Then for every `N ≥ 1` the fibre product
`X ×_{A,[N]} A` of `a` and multiplication by `N` is geometrically connected over `k`.

Proof. The Albanese variety of `(X, x₀)` is the Jacobian, which commutes with extension of the
base field, so after base change to `k̄` the morphism `a` is still the Abel map at `x₀`, and the
fibre product becomes the pullback of `[N]` by it. In characteristic zero
`[N] : A_{k̄} → A_{k̄}` is a connected finite étale Galois cover with group `A[N]`, and the Abel
map induces an isomorphism `π₁(X_{k̄})^{ab} ≅ π₁(A_{k̄})`, in particular a surjection; hence the
pulled back `A[N]`-torsor over the connected `X_{k̄}` is connected. Connectedness over `k̄`
implies geometric connectedness (Stacks Project, Tag 0363). For genus `0`, `A` is trivial and
the fibre product is `X`. References: S. Lang, *Abelian varieties*, Interscience, 1959,
Chapter VI, Theorem 3; J.-P. Serre, *Algebraic groups and class fields*, Springer, 1988,
Chapter VI, Proposition 9; J. S. Milne, *Jacobian varieties*, in *Arithmetic geometry*,
Springer, 1986, Proposition 9.1.

Searched for a Lean proof in Mathlib, openai/math and TauCeti (étale fundamental groups,
Albanese and Jacobian files): they have étaleness of `[N]` (`SAV.AbVar.times_etale`) but no
comparison of fundamental groups or connectedness of such covers. -/
theorem geometricallyConnected_pullback_mulBy {k : Type} [Field k] [CharZero k]
    (X : SmoothProjCurve k) (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) (A : AbelianVariety k)
    (a : X.toOver ⟶ A.toOver) (ha : AbelianVariety.IsAlbanese x₀ a) {N : ℕ} (hN : 0 < N) :
    GeometricallyConnected
      (pullback a (AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy A N))).hom := by
  sorry

end SectionConjecture.Standard
