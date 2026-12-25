import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# A scheme representing `Pic⁰` over an algebraically closed field is connected

Let `K` be an algebraically closed field and `D` a group scheme representing the rigidified
`Pic⁰` of a pointed `K`-scheme `X` (`PicCore.RepresentsZero`). A `K`-point of `D` is an
algebraically trivial class, so it is joined to `0` by a family over a connected `K`-scheme of
finite type. The classifying map of the family joins the point to the zero point inside `D`.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.PicZeroConnected

open PicCore

variable {K : Type} [Field K] [IsAlgClosed K] {X : SchFT K} {x : star K ⟶ X} {D : AGp (Sp K)}
  {P : Lines X (PicCore.over D.alg)}

omit [IsAlgClosed K] in
/-- A `K`-point of a scheme representing `Pic⁰` is determined by its class. -/
theorem ratPoint_ext (r : RepresentsZero X x D P) {d d' : star K ⟶ D.alg}
    (h : atRat d P = atRat d' P) : d = d' := by
  have e (a : star K ⟶ D.alg) :
      specializeLine X (toOver a) P = (fiberEquiv (.id X)).symm (atRat a P) := by
    rw [AddEquiv.eq_symm_apply]
    exact fiberEquiv_specialize _ _ _
  have : Unique (PicCore.over (star K)).left := inferInstanceAs (Unique (Sp K))
  obtain ⟨f, -, hf⟩ := r.universal (specializeLine X (toOver d) P) (Neutral.specialize r.neutral _)
    (based_of_unique _)
  have h₁ := hf (toOver d) rfl
  have h₂ := hf (toOver d') (by beta_reduce; rw [e, e, h])
  exact SFT.Hom.ext (congrArg CommaMorphism.left (h₁.trans h₂.symm))

/-- Every `K`-point of a scheme representing `Pic⁰` lies in the connected component of a point
with trivial class. -/
theorem exists_joined (r : RepresentsZero X x D P) (d : star K ⟶ D.alg) (z : Sp K) :
    ∃ d₀ : star K ⟶ D.alg, atRat d₀ P = 0 ∧
      d.hom z ∈ connectedComponent (d₀.hom z) := by
  have hd : AlgTrivial X (atRat d P) := Neutral.alg r.neutral _ _
  obtain ⟨T, hT, F, s, t, hs, ht⟩ := algTrivial_iff.mp hd
  have : GeometricallyConnected T.π := T.π.geometricallyConnected_iff_of_algClosed.mpr hT
  obtain ⟨f, hf, -⟩ := r.universal (normalize x F)
    ((neutral_normalize x F).mpr (neutral_of_conn ht)) (based_normalize x F)
  let g : T ⟶ D.alg := ⟨f.left, Over.w f⟩
  have hg (a : star K ⟶ T) : atRat (a ≫ g) P = atRat a F := by
    rw [← atRat_specialize]
    change atRat a (specializeLine X f P) = _
    rw [hf]
    exact fiber_normalize _ _ _ _
  have hds : s ≫ g = d := ratPoint_ext r (by rw [hg, hs])
  refine ⟨t ≫ g, by rw [hg, ht], ?_⟩
  subst hds
  have hc : _root_.IsPreconnected (Set.range g.hom) := isPreconnected_range g.hom.continuous
  exact hc.subset_connectedComponent ⟨t.hom z, rfl⟩ ⟨s.hom z, rfl⟩

/-- **A scheme representing the rigidified `Pic⁰` over an algebraically closed field is
connected.** S. L. Kleiman, *The Picard scheme*, Proposition 5.10 in the arXiv numbering. -/
theorem connectedSpace (r : RepresentsZero X x D P) : ConnectedSpace D.alg.X := by
  let z : Sp K := (⊥ : PrimeSpectrum K)
  let d₀ : star K ⟶ D.alg := D.zeroHom
  obtain ⟨o, ho, -⟩ := exists_joined r d₀ z
  have : JacobsonSpace D.alg.X := LocallyOfFiniteType.jacobsonSpace D.alg.π
  -- The connected component of `o` contains every closed point.
  have hcl (y : D.alg.X) (hy : IsClosed {y}) : y ∈ connectedComponent (o.hom z) := by
    let d : star K ⟶ D.alg :=
      ⟨pointOfClosedPoint D.alg.π y hy, pointOfClosedPoint_comp D.alg.π y hy⟩
    obtain ⟨o', ho', h⟩ := exists_joined r d z
    rw [ratPoint_ext r (ho'.trans ho.symm)] at h
    rwa [show d.hom z = y from pointOfClosedPoint_apply D.alg.π y hy z] at h
  have huniv : connectedComponent (o.hom z) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← closure_closedPoints]
    exact closure_minimal hcl isClosed_connectedComponent
  have : PreconnectedSpace D.alg.X := ⟨huniv ▸ isPreconnected_connectedComponent⟩
  exact { toNonempty := ⟨o.hom z⟩ }

end SectionConjecture.PicZeroConnected
