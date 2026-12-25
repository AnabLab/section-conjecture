import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import SectionConjecture.Standard.GenericLocalPoint.Analytic
import SectionConjecture.Standard.GenericLocalPoint.Chart

/-!
# A curve with a local point has a local point at its generic point

For `exists_mem_specialInertia_conj_mem_coverSubgroup` (draft §5, splitglobal.tex l.15–17): a
point of the cover `C_n` over the completion `K_w` may be moved to the generic point, so that it
becomes a `K`-embedding of the function field of `C_n` into `K_w`.

On a standard smooth affine chart, the implicit function theorem lets one coordinate
vary in an open neighbourhood. A transcendental value gives an injective chart point,
which extends to the function field.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField

/-- **Standard result.** A smooth projective curve `C` over a number field `K` with a point over
the completion `K_w` at a finite place `w` has a point over `K_w` at its generic point: the
function field `L` of `C` (here `ηC : Spec L → C` is a flat monomorphism, the inclusion of the
generic point) has a `K`-embedding into `K_w`.

By the implicit function theorem over the complete field `K_w`, the smooth `K_w`-point `z` has a
neighbourhood in `C(K_w)` homeomorphic to an open subset of `K_w`, so `C(K_w)` is uncountable
(J.-I. Igusa, *An introduction to the theory of local zeta functions*, AMS/IP Studies in
Advanced Mathematics 14, 2000, Chapter 2, §2.1 and §2.4). As `K` is countable, `C` has countably
many closed points, and each closed point `P` gives only finitely many points of `C(K_w)`, one for
each `K`-embedding of the number field `κ(P)` into `K_w`. So some point of `C(K_w)` lies over the
generic point, which is a `K`-embedding `L → K_w`. -/
theorem nonempty_algHom_adicCompletion_of_point {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [Algebra K L] (C : SmoothProjCurve K) (ηC : SAV.spec K L ⟶ C.toOver)
    (hflat : Flat ηC.left) (hmono : Mono ηC.left) (w : HeightOneSpectrum (𝓞 K))
    (z : SAV.spec K (w.adicCompletion K) ⟶ C.toOver) :
    Nonempty (L →ₐ[K] w.adicCompletion K) := by
  let : NontriviallyNormedField (w.adicCompletion K) :=
    Valued.toNontriviallyNormedField (w.adicCompletion K) (WithZero (Multiplicative ℤ))
  have : Countable K := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ K).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  apply nonempty_algHom_of_smooth_chart C ηC hflat hmono z
  intro S _ _ _ _ _ _
  exact exists_injective_of_standardSmooth S

end SectionConjecture.Standard
