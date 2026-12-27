import SectionConjecture.PartI.MetroClassesCore

/-!
# The difference product and its classes at finite levels

The coefficients in draft §5, `splitglobal.tex` l.426–450, enter both the measure construction
in `PairMeasure` (P5) and the retained classes in `RetainedClasses` (K1).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti
open scoped Semidirect

section Helpers

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalRing R] in
theorem ite_proj_apply {X : Type} (c : Prop) [Decidable c] (x : X) (φ : X → R) :
    (if c then ContinuousLinearMap.proj x else 0 : (X → R) →L[R] R) φ = if c then φ x else 0 := by
  split_ifs <;> rfl

end Helpers

section Push

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}

omit [IsTopologicalGroup G] in
/-- The right component of `Π → Γ` is the image of `G` in `Aut T`. -/
theorem toGammaHom_right (s : AbelianSplitting ρ) (y : OuterPullback ρ) :
    (AbelianSplitting.toGammaHom ρ s y).right =
      ((outerAb D).comp ρ).rangeRestrict (OuterPullback.proj ρ y) :=
  Subtype.ext (by simp [AbelianSplitting.toGammaHom])

variable (p : ℕ) [Fact p.Prime]

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem gammaPush_apply_eq {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    (φ : Gamma ρ ⧸ H → ℤ_[p]) (y : Gamma ρ ⧸ H') :
    (gammaPush p h).hom.toContinuousLinearMap φ y =
      ∑ x ∈ @Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ H)),
        if Subgroup.quotientMapOfLE h x = y then φ x else 0 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  change (∑ x, (if Subgroup.quotientMapOfLE h x = y then ContinuousLinearMap.proj x else 0 :
      (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) φ = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [ite_proj_apply]

end Push

section DiffProd

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

variable (ρ) in
/-- **`R_ℋ = ∏_{H ∈ ℋ}(δ_{a_H} − 1)`** (`eq:diffprod`, splitglobal.tex l.426–432) for a list `as`
of translations `a_H ∈ T`. "All the factors commute in the translation subgroup." -/
def diffProd (as : List (TopologicalAbelianization D)) : Lam ρ p :=
  (as.map fun a ↦ completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (SemidirectProduct.inl a) - 1).prod

end DiffProd

section Classes

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The classes `c_{n,x}`** (splitglobal.tex l.444–450): "For a standard basis vector `x` of
`ℚ_p[T_n]` the map `δ_β ↦ ρ_n(β)x` specializes `c'` to the permutation specialization at `n` of a
right translate of `c'`. Denote the integral edge of this specialization by `c_{n,x}` and extend
linearly to `x ∈ M_n = ℤ_p[T_n]`." Here `c' = c·R_ℋ` (`eq:diffprod`), `q = p^n`, and the class is
the system over `m` of `metroClassSystem` at the vector `x`, which is linear in `x`. -/
def pairClassSystem (as : List (TopologicalAbelianization D)) (c : metroCohomology p s χ) :
    ∀ m, LevelEdgeH p s χ (gammaLevel ρ q) hρ hχ hq m :=
  metroClassSystem p s χ q hρ hχ hq U hU x
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ (diffProd ρ p as)) 2 c)

end Classes

end SectionConjecture

end
