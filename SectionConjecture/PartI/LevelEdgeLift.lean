import SectionConjecture.PartI.LevelPoitouTate

/-!
# Lifting the classes at a finite level to compatible systems

Inputs for `exists_pow_smul_mem_levelEdgeSystem` (`LevelOrthogonal.lean`, draft §5,
splitglobal.tex l.127–129 and l.362–369). Write `A_m = H¹(incl(Δ), ℤ/p^m[Γ/H](1))` for the
coefficients of `LevelEdgeH m = H¹(Π ⧸ incl(Δ), A_m)`.

* `LevelEdgeLim.exists_mem_levelEdgeSystem_eq_of_mem_range`: if the groups `LevelEdgeH m` are
  finite, a class that lifts to every higher level is the level-`m` term of a compatible system.
* `LevelEdgeLim.finite_levelEdgeH`: the groups `LevelEdgeH m` are finite for `G = G_{K,S}`, for
  every prime `p` (`finite_levelEdgeH` asks for an odd `p`).
* `exists_pow_smul_mem_range_levelEdgeCast` (`sorry`): a power of `p` that does not depend on
  the levels lifts the classes at level `m` to every level `m' ≥ m`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

namespace LevelEdgeLim

section Levels

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

/-- **A class that lifts to every higher level is part of a compatible system**, when the
groups `H¹(Π ⧸ incl(Δ), A_m)` are finite (draft §5, splitglobal.tex l.127–129: "All the systems
of finite coefficients in the computations have finite cohomology at each level, hence zero
derived inverse-limit term"). The lifts of `x` to the levels `m + j` form an inverse system of
nonempty finite sets, which has a point (`nonempty_sections_of_finite_inverse_system`); its
images at all levels are the compatible system. -/
theorem exists_mem_levelEdgeSystem_eq_of_mem_range
    (hfin : ∀ m, Finite (LevelEdgeH p s χ H hρ hχ hH m)) {m : ℕ}
    (x : LevelEdgeH p s χ H hρ hχ hH m)
    (hx : ∀ ⦃m' : ℕ⦄ (h : m ≤ m'), x ∈ (levelEdgeCast p s χ H hρ hχ hH h).range) :
    ∃ y ∈ levelEdgeSystem p s χ H hρ hχ hH, y m = x := by
  -- the lifts of `x` to the levels `m + j`
  let F : ℕᵒᵖ ⥤ Type :=
    { obj := fun j ↦ {z : LevelEdgeH p s χ H hρ hχ hH (m + j.unop) //
        levelEdgeCast p s χ H hρ hχ hH (Nat.le_add_right m j.unop) z = x}
      map := fun f ↦ TypeCat.ofHom fun z ↦
        ⟨levelEdgeCast p s χ H hρ hχ hH (Nat.add_le_add_left (leOfHom f.unop) m) z.1, by
          rw [levelEdgeCast_comp]
          exact z.2⟩
      map_id := fun j ↦ by
        ext z
        exact levelEdgeCast_refl p s χ H hρ hχ hH _ z.1
      map_comp := fun f g ↦ by
        ext z
        exact (levelEdgeCast_comp p s χ H hρ hχ hH _ _ z.1).symm }
  have : ∀ j, Finite (F.obj j) := fun j ↦ Subtype.finite
  have : ∀ j, Nonempty (F.obj j) := fun j ↦ by
    obtain ⟨z, hz⟩ := hx (Nat.le_add_right m j.unop)
    exact ⟨⟨z, hz⟩⟩
  -- a compatible choice of lifts
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun j ↦ levelEdgeCast p s χ H hρ hχ hH (Nat.le_add_left j m) (u (Opposite.op j)).1,
    fun j j' hjj' ↦ ?_, (u (Opposite.op m)).2⟩
  have h1 : levelEdgeCast p s χ H hρ hχ hH (Nat.add_le_add_left hjj' m) (u (Opposite.op j')).1 =
      (u (Opposite.op j)).1 :=
    congrArg Subtype.val (hu (homOfLE hjj').op)
  change levelEdgeCast p s χ H hρ hχ hH hjj'
      (levelEdgeCast p s χ H hρ hχ hH (Nat.le_add_left j' m) (u (Opposite.op j')).1) =
    levelEdgeCast p s χ H hρ hχ hH (Nat.le_add_left j m) (u (Opposite.op j)).1
  rw [levelEdgeCast_comp, ← h1, levelEdgeCast_comp]

end Levels

end LevelEdgeLim

section Galois

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`H¹(Π ⧸ incl(Δ), A_m)` is finite** for `G = G_{K,S}` and `Δ = GeomProP K F p`, for every
prime `p` and every algebraic closure `Kb` (`finite_levelEdgeH` asks for `Kbar K F` and an odd
`p`). `A_m` is finite, `incl(Δ)` being topologically finitely generated
(`IsTopologicallyFinitelyGenerated.finite_H1`), and `H¹(G_{K,S}, M)` is finite for every finite
discrete `M` (`Standard.finite_continuousCohomology_one_galS`), into which the group embeds along
`Π ⧸ incl(Δ) ≅ G_{K,S}`. -/
theorem LevelEdgeLim.finite_levelEdgeH (hF : IsCurveFunctionField K F) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ))) (m : ℕ) :
    Finite (LevelEdgeH p s χ H hρ hχ hH m) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have : IsClosed (PartI.ramKernel K Kb (S : Set ℕ) : Set Gal(Kb/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : T2Space Gal(Kb/K) := krullTopology_t2
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* PartI.GalS K Kb (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  set V := (levelEdgeCoeffs p s χ H m hρ hχ hH).V
  have : Finite V := by
    have := LevelMod.continuousSMul p s χ H m hρ hχ hH
    have := LevelEdgeLim.finite_levelMod p s χ H m
    have hN : IsTopologicallyFinitelyGenerated (geomKernel ρ) :=
      (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF).of_surjective
        ((OuterPullback.continuous_incl ρ).subtype_mk _)
        (OuterPullback.incl ρ).rangeRestrict_surjective
    exact hN.finite_H1 (M := LevelMod p s χ H m)
  have hfin : Finite (continuousCohomology 1
      (TopRep.res φ.toMonoidHom (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) V))) := by
    refine Standard.finite_continuousCohomology_one_galS K Kb S _
      ⟨this, inferInstanceAs (DiscreteTopology V), ?_⟩
    exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × V ↦
      x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  exact @Finite.of_injective _ _ hfin _ (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ 1)

/-- **A uniform power of `p` lifts the classes at level `m` to every higher level** (draft §5,
splitglobal.tex l.362–369). Let `K` be a number field, `S` a finite set of primes containing
`p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer action on `Δ = GeomProP K F p`. Let
`A_m = H¹(incl(Δ), ℤ/p^m[Γ/H](1))`, for an open subgroup `H ≤ Γ` of finite index. Then there is
`e` such that for all `m ≤ m'`, `p^e` times every class of `H¹(Π ⧸ incl(Δ), A_m)` is the image
of a class of `H¹(Π ⧸ incl(Δ), A_{m'})` under the reduction `levelEdgeCast`. Unlike
`exists_pow_smul_mem_levelEdgeSystem`, the lifts to the various levels `m'` need not be
compatible.

Proof sketch. Put `Q = Π ⧸ incl(Δ) ≅ G_{K,S}` and `A = lim_m A_m`.
* `A` is a finitely generated free `ℤ_p`-module with `A / p^m = A_m`. By Shapiro, `A_m` is the
  sum, over the orbits of `incl(Δ)` on `Γ/H`, of the groups `H¹(Δ', ℤ/p^m) = Hom(Δ'^ab, ℤ/p^m)`
  for the stabilizers `Δ'`, open subgroups of `incl(Δ)`; the twist `(1)` is trivial on `incl(Δ)`.
  Here `incl(Δ) ≅ Δ / Z(Δ)` is `Δ` or trivial, and the abelianizations of the open subgroups of
  the pro-`p` surface group `Δ` are free over `ℤ_p`.
* By the cohomology sequence of `0 → A → A → A_m → 0` (multiplication by `p^m`) for continuous
  cochains, the obstruction `δc` to lifting a class `c` of `H¹(Q, A_m)` to `H¹(Q, A)` lies in
  `H²(Q, A)[p^m]`.
* `H²(Q, A) ≅ H²(G_{K,S}, A)` is a finitely generated `ℤ_p`-module ("finite generation of the
  integral second cohomology over `ℤ_p`", l.366–369): J. Tate, *Relations between K₂ and Galois
  cohomology*, Invent. Math. 36 (1976), 257–274, Proposition 2.2
  (`Standard.PadicCochains.finite_continuousCohomology_of_isPadicTop`), since `H²(G_{K,S}, M)` is
  finite for every finite `M` killed by `p` (J. Neukirch, A. Schmidt and K. Wingberg,
  *Cohomology of Number Fields*, 2nd ed., Theorem 8.3.20 (i); for odd `p` this is
  `Standard.finite_continuousCohomology_galS`).

So a power `p^e` kills the torsion of `H²(Q, A)`, `p^e c` lifts to `H¹(Q, A)`, and the image of
the lift in `H¹(Q, A_{m'})` is the required class. With discrete coefficients only, the
connecting map of `0 → A_{m'-m} → A_{m'} → A_m → 0`
(`TauCeti.ContCohomology.DiscreteShortExact.delta`) is `δ` followed by the reduction
`H²(Q, A) → H²(Q, A_{m'-m})`, so `p^e` kills it. This needs further decomposition. -/
theorem exists_pow_smul_mem_range_levelEdgeCast (hF : IsCurveFunctionField K F) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ))) :
    ∃ e : ℕ, ∀ ⦃m m' : ℕ⦄ (h : m ≤ m') (c : LevelEdgeH p s χ H hρ hχ hH m),
      p ^ e • c ∈ (levelEdgeCast p s χ H hρ hχ hH h).range := by
  sorry

end Galois

end SectionConjecture

end
