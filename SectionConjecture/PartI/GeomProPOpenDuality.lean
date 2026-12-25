import SectionConjecture.PartI.GeomProPOpenCohomology
import SectionConjecture.Standard.PermutationModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# Rational Poincaré duality in degree one for open subgroups of `Δ`

For a curve of genus `g ≥ 1` and an open subgroup `V` of `Δ = GeomProP K F p`, the cup product
`H¹(V, ℚ_p) × H¹(V, ℚ_p) → H²(V, ℚ_p)`, for the trivial action, has zero left kernel
(`exists_cup_ne_zero_of_isOpen`). With the trace `H²(V, ℚ_p) ≅ ℚ_p` (`finrank_H2_rat_of_isOpen`)
this is the perfect pairing on `H¹(Δ_U, ℚ_p(1))` of draft §5 (splitglobal.tex l.340–342, "The
canonical polarization identifies the dual"), used in `exists_H1_geomSub_selfDual`.
-/

namespace SectionConjecture

open CategoryTheory TauCeti PartI Standard

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]

/-- **The product** `ℚ_p × ℚ_p → ℚ_p` on the trivial representation of `G` on `ℚ_p`. -/
noncomputable def trivialMulPairing (G : Type) [Group G] [TopologicalSpace G] :
    TopPairing (trivialRep ℚ_[p] ℚ_[p] G) (trivialRep ℚ_[p] ℚ_[p] G)
      (trivialRep ℚ_[p] ℚ_[p] G) where
  bil := LinearMap.mul ℚ_[p] ℚ_[p]
  cont := continuous_mul
  equivariant _ _ _ := rfl

/-- **Rational Poincaré duality in degree one for open subgroups of `Δ`** (draft §5,
splitglobal.tex l.340–342, "The middle piece is `H¹(L_{j,w}, V_p J_n)` with its local Tate
pairing. The canonical polarization identifies the dual."; in terms of `Δ_U` the form is the cup
product followed by the trace). Let the curve have genus `g ≥ 1` and let `V` be an open subgroup
of `Δ = GeomProP K F p`. Then for every nonzero `x ∈ H¹(V, ℚ_p)`, for the trivial action, there
is `y ∈ H¹(V, ℚ_p)` with `x ⌣ y ≠ 0` in `H²(V, ℚ_p)`.

`V` is the geometric pro-`p` fundamental group of a finite cover of the curve, a pro-`p` surface
group of genus `1 + (g − 1)[Δ : V]` (an open subgroup of `Δ ≅ SurfaceProP p g`,
`nonempty_continuousMulEquiv_geomProP`): a Demushkin group with `q = 0`, so `H²(V, ℤ_p) ≅ ℤ_p`
(as in `finrank_H2_rat_of_isOpen`). Proof sketch: write `x` as the class of a continuous
homomorphism `f : V → ℚ_p` (`cocycleClass_surjective`), scaled so that `f(V) ⊆ ℤ_p` and `f` is
nonzero mod `p`. The mod `p` cup product of the Demushkin group `V` is nondegenerate (TauCeti's
`IsDemushkin.nondegenerate_cupForm`), which gives `ḡ : V → 𝔽_p` with `f̄ ⌣ ḡ ≠ 0`. Lift `ḡ` to
`g : V → ℤ_p` (the abelianization of `V` is a free `ℤ_p`-module, from the Demushkin relation with
`q = 0`). Then `f ⌣ g ∈ H²(V, ℤ_p) ≅ ℤ_p` is nonzero mod `p`, hence nonzero in `H²(V, ℚ_p)`.
J.-P. Serre, *Galois Cohomology*, Springer, 1997, Ch. I, §4.5 (Demuškin groups); J.-P. Serre,
*Structure de certains pro-p-groupes (d'après Demuškin)*, Séminaire Bourbaki, exp. 252 (1962/63);
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Ch. III, §9. No Lean proof was found in Mathlib or TauCeti: TauCeti has the mod `p` statement
(`IsDemushkin.nondegenerate_cupForm`), and its comparison of `H¹`, `H²` with explicit cocycles is
only for discrete coefficients. Needs further decomposition. -/
theorem exists_cup_ne_zero_of_isOpen (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (V : Subgroup (GeomProP K F p)) (hV : IsOpen (V : Set (GeomProP K F p)))
    (x : continuousCohomology 1 (trivialRep ℚ_[p] ℚ_[p] V)) (hx : x ≠ 0) :
    ∃ y, (trivialMulPairing p V).cup 1 1 x y ≠ 0 := by
  sorry

end SectionConjecture
