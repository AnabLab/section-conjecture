import SectionConjecture.Standard.Semicontinuity.Complex
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness
import Mathlib.AlgebraicGeometry.Fiber

/-!
# The semicontinuity theorem

For a proper morphism `f : X → Spec A` with `A` noetherian and a coherent sheaf `M` on `X` that is
flat over `A`, the dimension of `H^i(X_p, M_p)` is an upper semicontinuous function of
`p ∈ Spec A`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture

/-- **The semicontinuity theorem.** Let `A` be a noetherian ring,
`f : X → Spec A` a proper morphism and `M` a coherent `𝒪_X`-module that is flat over `A`. For all
`i` and `n`, the points `p ∈ Spec A` with `dim_{κ(p)} H^i(X_p, M_p) < n` form an open set, where
`X_p` is the fibre and `M_p` the pullback of `M` to it.

EGA III₂, Théorème 7.7.5 (I); R. Hartshorne, *Algebraic Geometry*, Theorem III.12.8 (for `f`
projective); D. Mumford, *Abelian Varieties*, §5, Corollary (a); The Stacks Project,
Lemma 36.32.1 (Tag 0BDN).

Properness gives bounded finite cohomology, and flatness gives derived base change to
the residue fields. Apply `Semicontinuity.isOpen_fibreDimension_lt` to derived global
sections. -/
theorem isOpen_setOf_h_fiber_lt {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (f : X ⟶ Sp A) [IsProper f] {M : X.Mod} (hM : M.FP) (hf : M.FlatOver f) (i : ℤ) (n : ℕ) :
    IsOpen {p : Sp A |
      (M.pb (f.fiberι p)).h (k := (Sp A).residueField p) (f.fiberToSpecResidueField p) i < n} := by
  have := f.noetherian_dom
  let K (p : Sp A) : Type := (Sp A).residueField p
  let F (p : Sp A) : Field (K p) := by unfold K; infer_instance
  let alg (p : Sp A) : Algebra A (K p) := ((Sp A).ptRes p).toRingHom.toAlgebra
  have hk (p : Sp A) : p.asIdeal = RingHom.ker (algebraMap A (K p)) :=
    (Sp.ker_ptRes p).symm
  let := M.scalar f.spSections
  have fin := PeriodRelations.Proper.finite_proper f hM
  refine @Semicontinuity.isOpen_fibreDimension_lt A _ _ _ _ K F alg hk fin i
    (fun p : Sp A ↦ (M.pb (f.fiberι p)).h (k := (Sp A).residueField p)
      (f.fiberToSpecResidueField p) i) ?_ n
  intro p
  change Sp A at p
  let := (M.pb (f.fiberι p)).scalar (f.fiberToSpecResidueField p).spSections
  have sq : IsPullback (f.fiberι p) (f.fiberToSpecResidueField p) f
      (Sp.map (algebraMap A (K p))) := by
    change IsPullback _ _ _ (Spec.map (Spec.preimage ((Sp A).fromSpecResidueField p)))
    rw [Spec.map_preimage]
    exact IsPullback.of_hasPullback _ _
  exact ⟨_, _, _, (M.isBC_unit _).rbc sq hM.qc hf, rfl⟩

end SectionConjecture
