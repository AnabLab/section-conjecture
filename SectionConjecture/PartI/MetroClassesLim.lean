import SectionConjecture.PartI.MetroClassesCore
import SectionConjecture.Standard.PoitouTateGlobal

/-!
# Surjectivity of the edge map with `ℤ_p` coefficients

For the systems of classes in `MetroClassesCore.lean`, the global case of draft §5,
splitglobal.tex l.164–168, uses the cohomological dimension of `G_{K,S}`.

* `levelEdge_surjective`: at each finite level the edge map is onto, for `G = G_{K,S}` with `p`
  odd and in `S` (l.164–168). Proved from #760's `edge_surjective` and `cd_p G_{K,S} ≤ 2`
  (`Standard.subsingleton_continuousCohomology_galS`), moved along `Π ⧸ incl(Δ) ≅ G_{K,S}` by
  `injective_map_of_rightInverse`.
* `exists_levelEdgeMod_eq`: the same with `ℤ_p` coefficients. Every compatible system is the
  edge system of a class of geometric degree zero. P3 (#708) uses this. The fibres of the edge
  map are finite (`LevelEdgeLim.finite_fibre`), so a compatible system of classes at the finite
  levels exists; it lifts to `ℤ_p` coefficients by `Standard.exists_map_eq_of_isInverseLimit`,
  and the lift has geometric degree zero by `LevelEdgeLim.map_inclHom_eq_zero`.

The quotient `Π ⧸ incl(Δ)` is `G` by `toQuotientGeomKernel` (`MetroClassesMod.lean`), and the
comparison of `H¹(incl(Δ), ℤ/p^m[T_n](1))` with `J_n[p^m]` is the open part of G2 (#703).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section Surjective

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

/-- **The edge map is onto at each finite level** (draft §5, splitglobal.tex l.164–168: "On
the kernel of geometric degree the edge map is onto the middle term. There is no incoming
differential to bidegree `(1,1)`, and the only possible outgoing target in degree three of
`G_{K,S}` vanishes for odd `p` by cohomological dimension"). Let `K` be a number field, `S` a
finite set of primes containing the odd prime `p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer
action on `Δ = GeomProP K F p`. Then every class of `H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
ℤ/p^m[Γ/H](1)))` is the edge class of a class of `H²(Π, M)₁`, for any open subgroup `H ≤ Γ` of
finite index (`H = gammaLevel ρ q` in l.164–168).

By #760's `edge_surjective`, it suffices that `H³(Π ⧸ incl(Δ), M^{incl(Δ)}) = 0`. The module
`M^{incl(Δ)}` is a subgroup of the finite `p`-group `M`, so its order is an odd power of `p`, and
`p ∈ S`. Moving along `Π ⧸ incl(Δ) ≅ G_{K,S}` (`toQuotientGeomKernel`,
`injective_map_of_rightInverse`), this is `Standard.subsingleton_continuousCohomology_galS`. -/
theorem levelEdge_surjective (_hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
    (m : ℕ) (w : LevelEdgeH p s χ H hρ hχ hH m) :
    ∃ z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ),
      edge (levelEdgeCoeffs p s χ H m hρ hχ hH) z = w := by
  classical
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := compactSpace_geomKernel ρ
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) :=
    (isCompact_iff_compactSpace.mpr ‹CompactSpace (geomKernel ρ)›).isClosed
  refine edge_surjective (levelEdgeCoeffs p s χ H m hρ hχ hH) hN ?_ w
  let M := FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ H m)
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) M
  have : IsClosed ((PartI.ramKernel K Kb (S : Set ℕ) : Subgroup Gal(Kb/K)) : Set Gal(Kb/K)) :=
    Subgroup.isClosed_topologicalClosure _
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* PartI.GalS K Kb (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ M))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX 3
  have hfinM : Finite M := by
    have : Finite (LevelMod p s χ H m) :=
      inferInstanceAs (Finite (Gamma ρ ⧸ H → ZMod (p ^ m)))
    infer_instance
  have hcard : ∃ i, Nat.card M = p ^ i := by
    have hdvd : Nat.card M ∣ p ^ (m * Nat.card (Gamma ρ ⧸ H)) := by
      have h1 := AddSubgroup.card_addSubgroup_dvd_card M
      have h2 : Nat.card (LevelMod p s χ H m) = p ^ (m * Nat.card (Gamma ρ ⧸ H)) := by
        rw [show Nat.card (LevelMod p s χ H m) =
            Nat.card (Gamma ρ ⧸ H → ZMod (p ^ m)) from rfl, Nat.card_fun,
          Nat.card_zmod, pow_mul]
      exact h2 ▸ h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hcard
  have hfin : Standard.IsFiniteDiscreteRep (TopRep.res (φ : PartI.GalS K Kb (S : Set ℕ) →*
      (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := hfinM
      discrete := inferInstanceAs (DiscreteTopology M)
      continuous_action := by
        change Continuous fun x : PartI.GalS K Kb (S : Set ℕ) × M ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have hsub := Standard.subsingleton_continuousCohomology_galS K Kb (S : Set ℕ) _ hfin
    (fun r hr hrd ↦ by
      have : Nat.card M = p ^ i := hi
      change r ∣ Nat.card M at hrd
      rw [this] at hrd
      rw [(Nat.prime_dvd_prime_iff_eq hr (Fact.out : p.Prime)).1 (hr.dvd_of_dvd_pow hrd)]
      exact hpS)
    (by
      change Odd (Nat.card M)
      rw [hi]
      exact hp.pow) (le_refl 3)
  exact hinj.subsingleton

end Surjective

section Surjective

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`Hⁿ(Π ⧸ incl(Δ), M ^ incl(Δ))` is finite** for `M = ℤ/p^m[Γ/H](1)` and `p` odd in `S`: it
embeds into `Hⁿ(G_{K,S}, M ^ incl(Δ))` along `Π ⧸ incl(Δ) ≅ G_{K,S}`, which is finite by
`Standard.finite_continuousCohomology_galS`. -/
theorem LevelEdgeLim.finite_fixedPoints (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ))) (m n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M))) := by
  have : IsClosed (PartI.ramKernel K Kb (S : Set ℕ) : Set Gal(Kb/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : T2Space Gal(Kb/K) := krullTopology_t2
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* PartI.GalS K Kb (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  set A := FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M
  have : Finite (levelEdgeCoeffs p s χ H m hρ hχ hH).M := LevelEdgeLim.finite_levelMod p s χ H m
  have : Finite A := inferInstance
  have hfin : Finite (continuousCohomology n
      (TopRep.res φ.toMonoidHom (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) A))) := by
    have hodd : Odd (Nat.card A) := by
      refine Nat.not_even_iff_odd.1 fun h ↦ ?_
      have h2 := LevelEdgeLim.eq_of_prime_dvd_card p s χ H m A Nat.prime_two
        (even_iff_two_dvd.1 h)
      exact Nat.not_odd_iff_even.2 even_two (h2 ▸ hp)
    refine Standard.finite_continuousCohomology_galS K Kb S _ ⟨this, inferInstanceAs
      (DiscreteTopology A), ?_⟩ (fun q hq hqA ↦ ?_) hodd n
    · exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × A ↦
        x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
    · rw [LevelEdgeLim.eq_of_prime_dvd_card p s χ H m A hq hqA]
      exact hpS
  exact @Finite.of_injective _ _ hfin _ (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ n)

/-- **The edge map is onto with `ℤ_p` coefficients** (draft §5, splitglobal.tex l.124–129 and
l.164–168). In the setting of `levelEdge_surjective`, every compatible system of classes in
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))` is the edge system of a class
`z ∈ H²(Π, ℤ_p[Γ/H](1))` of geometric degree zero. P3 (#708, l.355–357) uses this: "the middle
term over `L_j`, which the global degree-zero kernel surjects onto by the edge calculation".

Proof sketch: the fibres `E_m` of the edge map over `y_m` in `H²(Π, ℤ/p^m[Γ/H](1))₁` are
nonempty (`levelEdge_surjective`). They form an inverse system by `edge_coeffMap`. They are
finite, since `H²(Π, ℤ/p^m[Γ/H](1))` is finite by Hochschild–Serre, with `Δ` finitely
generated and `Standard.finite_continuousCohomology_galS`. So `lim E_m` is nonempty. A point of
it lifts to `H²(Π, ℤ_p[Γ/H](1))`, since the `lim¹` term only obstructs injectivity (continuous
cochains, J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
Proposition 2.2). The lift `z` has geometric degree zero, because its reductions do and
`H¹(Δ, ℤ/p^m[Γ/H](1))` is finite, so `lim¹` vanishes there. -/
theorem exists_levelEdgeMod_eq (hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
    (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) (hy : y ∈ levelEdgeSystem p s χ H hρ hχ hH) :
    ∃ z : continuousCohomology 2 (twistPermRep p s χ H),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 ∧
        ∀ m, levelEdgeMod p s χ H hρ hχ hH m z = y m := by
  have hN := LevelEdgeLim.isClosed_geomKernel ρ
  -- the fibres `E_m` of the edge map over `y_m` are finite and nonempty
  have : ∀ j, Finite ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦
    LevelEdgeLim.finite_fibre p s χ H hρ hχ hH y j.unop
      (LevelEdgeLim.finite_fixedPoints Kb S p s χ H hp hpS hρ hχ hH j.unop 2)
  have : ∀ j, Nonempty ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦ by
    obtain ⟨w, hw, hwy⟩ := levelEdge_surjective Kb S p s χ H hF hp hpS hρ hχ hH j.unop (y j.unop)
    exact ⟨⟨w, hw, hwy⟩⟩
  -- a compatible system of classes `w_m ∈ E_m`
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system
    (LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy)
  let w : ∀ m, continuousCohomology 2 (levelModRep p s χ H m) := fun m ↦ (u (Opposite.op m)).1
  have hw : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (levelModCast p s χ H (Nat.le_succ m)) 2 (w (m + 1)) = w m := fun m ↦
    congrArg Subtype.val (hu (homOfLE (Nat.le_succ m)).op)
  -- its lift to `ℤ_p` coefficients
  obtain ⟨z, hz⟩ := Standard.exists_map_eq_of_isInverseLimit _ _
    (LevelEdgeLim.isFiniteDiscreteRep_levelModRep p s χ H hρ hχ hH) (fun m ↦ levelReduce p s χ H m)
    (fun m ↦ levelModCast p s χ H (Nat.le_succ m))
    (fun m ↦ LevelEdgeLim.levelModCast_surjective p s χ H (Nat.le_succ m))
    (fun m ↦ levelReduce_comp_levelModCast p s χ H (Nat.le_succ m))
    (LevelEdgeLim.isEmbedding_levelReduce p s χ H) (LevelEdgeLim.exists_levelReduce_eq p s χ H) 2
    w hw
  refine ⟨ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2 z, ?_, fun m ↦ ?_⟩
  · refine LevelEdgeLim.map_inclHom_eq_zero p s χ H hρ hχ hH
      (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) z fun m ↦ ?_
    rw [hz m]
    exact (u (Opposite.op m)).2.1
  · rw [levelEdgeMod, reduceH, AddEquiv.symm_apply_apply, hz m]
    exact (u (Opposite.op m)).2.2

end Surjective

end SectionConjecture

end
