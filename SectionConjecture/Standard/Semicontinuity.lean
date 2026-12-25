import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The semicontinuity theorem

For a proper morphism `f : X → Spec A` with `A` noetherian and a coherent sheaf `M` on `X` that is
flat over `A`, the dimension of `H^i(X_p, M_p)` is an upper semicontinuous function of
`p ∈ Spec A`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture

/-- **Standard result.** The semicontinuity theorem: let `A` be a noetherian ring,
`f : X → Spec A` a proper morphism and `M` a coherent `𝒪_X`-module that is flat over `A`. For all
`i` and `n`, the points `p ∈ Spec A` with `dim_{κ(p)} H^i(X_p, M_p) < n` form an open set, where
`X_p` is the fibre and `M_p` the pullback of `M` to it.

EGA III₂, Théorème 7.7.5 (I); R. Hartshorne, *Algebraic Geometry*, Theorem III.12.8 (for `f`
projective); D. Mumford, *Abelian Varieties*, §5, Corollary (a); The Stacks Project,
Lemma 36.32.1 (Tag 0BDN).
Searched Mathlib and openai/math: openai/math's `ModSh.FiberDim.baseChange` and
`ModSh.FiberDim.of_closed` treat a dimension that is constant on all fibres over a noetherian
affine base; no semicontinuity statement. -/
theorem isOpen_setOf_h_fiber_lt {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (f : X ⟶ Sp A) [IsProper f] {M : X.Mod} (hM : M.FP) (hf : M.FlatOver f) (i : ℤ) (n : ℕ) :
    IsOpen {p : Sp A |
      (M.pb (f.fiberι p)).h (k := (Sp A).residueField p) (f.fiberToSpecResidueField p) i < n} := by
  sorry

end SectionConjecture
