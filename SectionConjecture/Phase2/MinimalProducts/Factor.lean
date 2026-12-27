import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.Phase2.FiniteProjection.Cone
import SectionConjecture.Phase2.MinimalProducts.Small

/-!
# Factors from homogeneous prime ideals

Let sections `ξ` of a line bundle embed the abelian variety `G` in projective space over an
algebraically closed field. A homogeneous prime ideal `p` which contains the ideal of the cone of
a closed subset `Y` and has a nonzero zero is the ideal of the cone of the closed subset
`zeroSet ξ p` of `Y`, which is irreducible, of dimension `card σ - 1 - height p`, and in which the
points whose coordinates are small points of `p` are dense. This translates the admissible
products of §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`) from
homogeneous coordinates to closed subsets of `G`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

open Scheme LineBundle FiniteProjection AV

variable {k : Type} [Field k] {G : AbVar k} {σ : Type} {L : G.sch.left.Line}
  {ξ : σ → G.sch.left.Raw}

/-- The common zeros in `G` of the forms of a homogeneous ideal. -/
def zeroSet (ξ : σ → G.sch.left.Raw) (p : Ideal (MvPolynomial σ k)) : Set G.sch.left :=
  ⋂ P : {P : MvPolynomial σ k // P ∈ p ∧ ∃ n, P.IsHomogeneous n},
    ((G.sch.left.unitOpen (G.sch.hom.polyRaw ξ P.1) : Set G.sch.left))ᶜ

theorem isClosed_zeroSet (p : Ideal (MvPolynomial σ k)) : IsClosed (zeroSet ξ p) :=
  isClosed_iInter fun _ => (G.sch.left.unitOpen _).isOpen.isClosed_compl

theorem mem_zeroSet (hξ : L.Generates ξ) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (x : G.Point k) : image x ∈ zeroSet ξ p ↔ projCoords ξ x ∈ zeroLocus k p := by
  have h1 (P : MvPolynomial σ k) (n : ℕ) (hP : P.IsHomogeneous n) :
      image x ∈ ((G.sch.left.unitOpen (G.sch.hom.polyRaw ξ P) : Set G.sch.left))ᶜ ↔
        eval (projCoords ξ x) P = 0 := by
    rw [← eval_polyRaw_point, eval_eq_zero_iff, Set.mem_compl_iff, SetLike.mem_coe,
      (G.sch.hom.reg_polyRaw hP hξ.reg _).mem_unitOpen]
  rw [zeroSet, Set.mem_iInter]
  constructor
  · intro h P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact (h1 _ n (homogeneousComponent_isHomogeneous n P)).mp
      (h ⟨_, hh P hP n, n, homogeneousComponent_isHomogeneous n P⟩)
  · rintro h ⟨P, hP, n, hn⟩
    exact (h1 P n hn).mpr (h P hP)

variable [Fintype σ] [IsAlgClosed k]

/-- **The cone over a closed subset is closed** (projective Nullstellensatz for the embedding
given by `ξ`; R. Hartshorne, *Algebraic Geometry*, Exercise I.2.4 and Theorem II.4.9). The image
of the closed subset `Y` of the projective variety `G` in projective space is closed, and its
`k`-points are the images of the `k`-points of `Y`. So a nonzero common zero of the forms which
vanish on the cone of `Y` is a multiple of the coordinates of a point of `Y`. -/
theorem exists_eq_smul_projCoords (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {v : σ → k}
    (hv : v ∈ zeroLocus k (vanishingIdeal k (cone ξ Y))) (hv0 : v ≠ 0) :
    ∃ x : G.Point k, image x ∈ Y ∧ ∃ c : k, v = c • projCoords ξ x := by
  sorry

/-- The forms of a homogeneous prime ideal containing the ideal of the cone of a closed subset `Y`
vanish only at multiples of the coordinates of points of `zeroSet ξ p`. -/
theorem exists_mem_zeroSet (hξ : L.Generates ξ) (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) {v : σ → k} (hv : v ∈ zeroLocus k p) (hv0 : v ≠ 0) :
    ∃ x : G.Point k, image x ∈ zeroSet ξ p ∧ ∃ c : k, c ≠ 0 ∧ v = c • projCoords ξ x := by
  obtain ⟨x, -, c, rfl⟩ := exists_eq_smul_projCoords hξ hi hY (zeroLocus_anti_mono hle hv) hv0
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv0 (zero_smul _ _)
  refine ⟨x, (mem_zeroSet hξ hh x).mpr ?_, c, hc, rfl⟩
  have := hh.isCone _ hv c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- The zero set lies in `Y`. -/
theorem zeroSet_subset (hξ : L.Generates ξ) (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) : zeroSet ξ p ⊆ Y := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine closed_subset_of_points (isClosed_zeroSet p) hY fun x hx => ?_
  by_contra hxY
  obtain ⟨n, P, hP, hPx, hPY⟩ := exists_form_separating hξ hY hxY
  exact hPx ((mem_zeroSet hξ hh x).mp hx P
    (hle ((mem_vanishingIdeal_cone_of_isHomogeneous hP).mpr hPY)))

/-- The ideal of the cone of the zero set. -/
theorem vanishingIdeal_cone_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) :
    vanishingIdeal k (cone ξ (zeroSet ξ p)) = p := by
  refine le_antisymm ?_ fun P hP => ?_
  · intro P hP
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) p]
    intro v hv
    obtain ⟨w, hw, hw0⟩ := hne
    obtain ⟨x₀, hx₀, -⟩ := exists_mem_zeroSet hξ hi hY hh hle hw hw0
    by_cases hv0 : v = 0
    · exact hP v ⟨x₀, hx₀, 0, by rw [hv0, zero_smul]⟩
    · obtain ⟨x, hx, c, -, rfl⟩ := exists_mem_zeroSet hξ hi hY hh hle hv hv0
      exact hP _ ⟨x, hx, c, rfl⟩
  · rintro _ ⟨x, hx, c, rfl⟩
    exact hh.isCone _ ((mem_zeroSet hξ hh x).mp hx) c P hP

/-- The zero set is irreducible. -/
theorem isIrreducible_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom))
    {Y : Set G.sch.left} (hY : IsClosed Y) {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) :
    IsIrreducible (zeroSet ξ p) := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  obtain ⟨w, hw, hw0⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_zeroSet hξ hi hY hh hle hw hw0
  refine ⟨⟨_, hx₀⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr fun C C' hC hC' hsub => ?_⟩
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, hx⟩ := exists_point_of_nonempty (G := G) (Set.not_subset.mp h1)
    ((isClosed_zeroSet p).isLocallyClosed.inter hC.isOpen_compl.isLocallyClosed)
  obtain ⟨x', hx'⟩ := exists_point_of_nonempty (G := G) (Set.not_subset.mp h2)
    ((isClosed_zeroSet p).isLocallyClosed.inter hC'.isOpen_compl.isLocallyClosed)
  obtain ⟨n, P, hP, hPx, hPC⟩ := exists_form_separating hξ hC hx.2
  obtain ⟨n', P', hP', hPx', hPC'⟩ := exists_form_separating hξ hC' hx'.2
  have hPP : P * P' ∈ p := by
    rw [← vanishingIdeal_cone_zeroSet hξ hi hY hh hle ⟨w, hw, hw0⟩,
      mem_vanishingIdeal_cone_of_isHomogeneous (hP.mul hP')]
    intro z hz
    rw [map_mul]
    rcases hsub hz with h | h
    · rw [hPC z h, zero_mul]
    · rw [hPC' z h, mul_zero]
  rcases hp.mem_or_mem hPP with h | h
  · exact hPx ((mem_zeroSet hξ hh x).mp hx.1 P h)
  · exact hPx' ((mem_zeroSet hξ hh x').mp hx'.1 P' h)

/-- **Dimension of the zero set**, lower bound (R. Hartshorne, *Algebraic Geometry*, Exercise
I.2.6 and Proposition I.1.7): the projective variety of a homogeneous prime ideal `p` with a
nonzero zero has dimension `dim k[X] / p - 1 = card σ - height p - 1`. -/
theorem le_topologicalKrullDim_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) {d : ℕ}
    (hd : p.height + d + 1 = Fintype.card σ) :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSet ξ p) := by
  sorry

/-- **Dimension of the zero set.** -/
theorem topologicalKrullDim_zeroSet (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hle : vanishingIdeal k (cone ξ Y) ≤ p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) {d : ℕ}
    (hd : p.height + d + 1 = Fintype.card σ) :
    topologicalKrullDim (zeroSet ξ p) = d := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine le_antisymm ?_ (le_topologicalKrullDim_zeroSet hξ hi hY hh hle hne hd)
  by_contra hlt
  have h1 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (zeroSet ξ p) := by
    have h2 := lt_of_not_ge hlt
    rcases h3 : topologicalKrullDim (zeroSet ξ p) with _ | e
    · rw [h3] at h2; exact absurd h2 (not_lt_bot)
    · rw [h3] at h2
      have h4 : (d : ℕ∞) < e := WithBot.coe_lt_coe.mp h2
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast Order.add_one_le_of_lt h4)
  have h5 := height_cone_add_le hξ (isClosed_zeroSet p) h1
  rw [vanishingIdeal_cone_zeroSet hξ hi hY hh hle hne, ← hd] at h5
  have h6 : p.height ≠ ⊤ := fun h => by simp [h] at hd
  rw [← ENat.natCast_toNat h6] at h5
  norm_cast at h5
  omega

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- **Small points are dense** in the zero set of a homogeneous prime ideal in which they are
dense in homogeneous coordinates. -/
theorem zeroSet_subset_closure (hξ : L.Generates ξ)
    (hi : IsImmersion (prod.lift G.sch.hom hξ.hom)) {Y : Set G.sch.left} (hY : IsClosed Y)
    {p : Ideal (MvPolynomial σ k)} (hh : IsHom p) (hle : vanishingIdeal k (cone ξ Y) ≤ p)
    {T : ℝ} (hs : Small p T) :
    zeroSet ξ p ⊆ closure (image '' {x : G.Point k | image x ∈ zeroSet ξ p ∧
      weilHeight ξ x ≤ T}) := by
  have := Standard.isClosedImmersion_of_isImmersion G.sch.hom hξ.hom
  refine closed_subset_of_points (isClosed_zeroSet p) isClosed_closure fun x hx => ?_
  by_contra hxc
  obtain ⟨n, P, hP, hPx, hPS⟩ := exists_form_separating hξ isClosed_closure hxc
  have hPp : P ∉ p := fun h => hPx ((mem_zeroSet hξ hh x).mp hx P h)
  obtain ⟨v, hv, hv0, hPv, hvT⟩ := hs n P hP hPp
  obtain ⟨x', hx', c, hc, rfl⟩ := exists_mem_zeroSet hξ hi hY hh hle hv hv0
  have hS : image x' ∈ closure (image '' {x : G.Point k | image x ∈ zeroSet ξ p ∧
      weilHeight ξ x ≤ T}) := by
    refine subset_closure ⟨x', ⟨hx', ?_⟩, rfl⟩
    refine le_trans (le_of_eq ?_) hvT
    exact (Arith.projectiveHeight_mul (Set.finite_range _) hc).symm
  refine hPv ?_
  change aeval (c • projCoords ξ x') P = 0
  rw [aeval_smul_of_isHomogeneous hP]
  exact mul_eq_zero_of_right _ (hPS x' hS)

end SectionConjecture.Phase2.MinimalProducts
