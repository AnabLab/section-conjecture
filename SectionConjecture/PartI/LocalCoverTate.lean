import SectionConjecture.PartI.MetroClasses
import SectionConjecture.PartI.LocalTateFixed
import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.HochschildSerreEdgeRational

/-!
# `H¹(Δ_U, ℚ_p(1))` against the Tate module of the Jacobian of a cover

Inputs for `eq_zero_of_forall_conjAction_H1_geomSub` (`LocalPDOpen.lean`, draft §5,
splitglobal.tex l.340–343: "`H⁰(L_{j,w}, V_p J_n) = 0` by finiteness of local torsion").

* `apply_eq_self_of_pairing`: a linear form proportional to `P(·, t)` for an equivariant pairing
  `P` that separates points, and semi-invariant with the same character, has `t` fixed.
* `eq_zero_of_tateModule_fixed_of_isOpen`: let `k` be a finite extension of `ℚ_ℓ` and `J` an
  abelian variety over an intermediate field `L` of `k̄/k`. A vector of `T_p J(k̄)` fixed by an open
  subgroup of `G_k` fixing `L` is zero. This is `local_tate_fixed_zero` with `J` defined over a
  finite extension of the base: the vector descends to a compatible tower of torsion points over a
  finite extension of `k`, which vanishes.
* `exists_tatePairing_H1_geomSub` (`sorry`): for an open subgroup `U` of `Π_v`, with image `G_L`
  in `G_k`, the evaluation pairing `H¹(Δ_U, ℚ_p(1)) × T_p J_C → ℚ_p(1)` for the Jacobian `J_C` of
  the cover of `X_L` that `U` defines is perfect and `U`-equivariant.
-/

namespace SectionConjecture

open CategoryTheory TauCeti Standard PartI

section Fixed

/-- **A form proportional to a pairing has a fixed kernel vector.** Let `Γ` act on `H` by surjective
maps and on `T` by additive maps, and let `P : H × T → R` be additive in `T`, separate the points of
`T`, and satisfy `P (g y, g t) = χ(g) P(y, t)`. If `μ = c P(·, t)` with `c ≠ 0` and
`μ (g y) = χ(g) μ y`, then `t` is fixed by `Γ`. -/
theorem apply_eq_self_of_pairing {R H T Γ : Type*} [Field R] [AddCommGroup T]
    (act : Γ → H → H) (hact : ∀ g, Function.Surjective (act g)) (χ : Γ → R) (s : Γ → T →+ T)
    (P : H → T →+ R) (hP : ∀ g y t', P (act g y) (s g t') = χ g * P y t')
    (hsep : ∀ t', (∀ y, P y t' = 0) → t' = 0) (μ : H → R) (hμ : ∀ g y, μ (act g y) = χ g * μ y)
    (c : R) (hc : c ≠ 0) (t : T) (hct : ∀ y, μ y = c * P y t) (g : Γ) : s g t = t := by
  rw [← sub_eq_zero]
  refine hsep _ fun z ↦ ?_
  obtain ⟨y, rfl⟩ := hact g z
  rw [map_sub, hP]
  have h3 := (hct _).symm.trans ((hμ g y).trans (congrArg _ (hct y)))
  refine (mul_eq_zero.mp ?_).resolve_left hc
  rw [mul_sub, h3]
  ring

/-- **Fixed Tate vectors vanish over an extension** (draft §5, splitglobal.tex l.342–343,
"finiteness of local torsion"). Let `k` be a finite extension of `ℚ_ℓ`, `L` an intermediate field
of `k̄/k`, `J` an abelian variety over `L`, and `H` an open subgroup of `G_k` fixing `L`. A vector
of the `p`-adic Tate module of `J(k̄)` fixed by every element of `H` is zero. The prime `p` may
equal `ℓ`.

The fixed field `M` of an open subgroup of `H` is a finite extension of `k` containing `L`. The
levels of the vector descend to a compatible tower of `p`-power torsion points of `J(M)`
(`SAV.spec_descent_of_fixed`), which is zero since only zero is divisible by every positive
integer in `J(M)` (`eq_zero_of_forall_nsmul_padic`). -/
theorem eq_zero_of_tateModule_fixed_of_isOpen (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k]
    [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] (L : IntermediateField k (AlgebraicClosure k))
    (J : SAV.AbVar L) (H : Subgroup (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    (hH : IsOpen (H : Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)))
    (hHL : H ≤ L.fixingSubgroup) {p : ℕ} [Fact p.Prime]
    (t : TateModule p (J.Point (AlgebraicClosure k)))
    (ht : ∀ g (hg : g ∈ H),
      TateModule.map (J.map (IntermediateField.fixingSubgroupEquiv L ⟨g, hHL hg⟩).toAlgHom) t =
        t) :
    t = 0 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  obtain ⟨M, _, hMH⟩ := (krullTopology_mem_nhds_one_iff k (AlgebraicClosure k)
    (H : Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))).mp (hH.mem_nhds H.one_mem)
  have hmemM (a : AlgebraicClosure k) (ha : ∀ g ∈ M.fixingSubgroup, g a = a) : a ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    exact ha
  have hLM : L ≤ M := fun a ha ↦ hmemM a fun g hg ↦ hHL (hMH hg) ⟨a, ha⟩
  let : Algebra L M := (IntermediateField.inclusion hLM).toRingHom.toAlgebra
  have : FiniteDimensional ℚ_[ℓ] M := Module.Finite.trans k M
  let eM : M →ₐ[L] AlgebraicClosure k := { M.val with commutes' := fun _ ↦ rfl }
  let s (g : M.fixingSubgroup) : AlgebraicClosure k →ₐ[L] AlgebraicClosure k :=
    (IntermediateField.fixingSubgroupEquiv L ⟨g, hHL (hMH g.2)⟩).toAlgHom
  have hdesc (x : J.Point (AlgebraicClosure k)) (hx : ∀ g, J.map (s g) x = x) :
      ∃ y : J.Point M, J.map eM y = x := by
    obtain ⟨y, hy⟩ := SAV.spec_descent_of_fixed (X := J.sch) eM s
      (fun a ha ↦ ⟨⟨a, hmemM a fun g hg ↦ ha ⟨g, hg⟩⟩, rfl⟩) (Additive.toMul x)
      (fun g ↦ congrArg Additive.toMul (hx g))
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  have hfix (n : ℕ) (g : M.fixingSubgroup) :
      J.map (s g) (TateModule.proj n t).val = (TateModule.proj n t).val :=
    congrArg (fun a ↦ (TateModule.proj n a).val) (ht g (hMH g.2))
  choose y hy using fun n : ℕ ↦ hdesc (TateModule.proj n t).val (hfix n)
  have hinj := J.map_injective eM
  have hy0 (n : ℕ) : p ^ n • y n = 0 := hinj (by
    rw [map_nsmul, hy, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n t).property)
  have hys (n : ℕ) : p • y (n + 1) = y n := hinj (by
    rw [map_nsmul, hy, hy]
    exact congrArg Subtype.val (TateModule.proj_succ t n))
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  have hzero : y n = 0 := eq_zero_of_compatible_tower (A := J.Point M)
    (eq_zero_of_forall_nsmul_padic ℓ (J := J) (L := M)) (Fact.out : p.Prime) y hy0 hys n
  rw [map_zero]
  change (TateModule.proj n t).val = 0
  rw [← hy n, hzero, map_zero]

end Fixed

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **`H¹(Δ_U, ℚ_p(1))` is dual to the Tate module of a Jacobian** (draft §5, splitglobal.tex
l.340–342, "The middle piece is `H¹(L_{j,w}, V_p J_n)`"). Let the curve have genus `g ≥ 2`, let
`U` be an open subgroup of the local group `Π_v` (`LocalPDOpen.lean`), with geometric part
`Δ_U = Δ ∩ U` and image `G_L` in `G_k`, and let `j : Δ_U → U` be the inclusion. Then there are an
intermediate field `L` of `k̄/k` fixed by the image of `U`, an abelian variety `J` over `L` (the
Jacobian of the cover `C` of `X_L` that `U` defines), and a pairing `P` between
`H¹(Δ_U, ℚ_p(φ))` and `T_p J(k̄)` such that:
* every linear form on `H¹(Δ_U, ℚ_p(φ))` is a multiple of `P(·, t)` for some `t`;
* `P(·, t) = 0` only for `t = 0`;
* `P(u · y, σ_u t) = φ(u) P(y, t)` for `u ∈ U` with image `σ_u ∈ G_L`.

`Δ_U` acts trivially on `ℚ_p(φ)`, so `H¹(Δ_U, ℚ_p(φ)) = Hom_cont(Δ_U, ℚ_p)`, with `u` acting by
`c ↦ φ(u) c(u⁻¹ · u)`. `Π_v` is the geometrically pro-`p` fundamental group of `X_k`, so `U` is
that of the cover `C`, a curve over its field of constants `L`, and `Δ_U` is the geometric pro-`p`
fundamental group of `C` (over `K̄`: `PartI.exists_curve_geomProP_equiv`). Hence
`Δ_U^{ab} ≅ T_p J_C(k̄)`, with conjugation by `u` acting as `σ_u`, as in
`Standard.exists_geometricAbelianization_tateModule`, and `P(c, t) = c(t)` is the evaluation
pairing. It is perfect after `⊗ ℚ_p` because `T_p J_C` is a free `ℤ_p`-module of finite rank.
J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
Chapter VII, Proposition 9.1; J. S. Milne, *Abelian Varieties* (v2.00, 2008), Theorem 12.1;
SGA 1, Exp. V, Proposition 8.2 and Exp. IX, Théorème 6.1 (the homotopy exact sequence of
`X_k`). This needs further decomposition. -/
theorem exists_tatePairing_H1_geomSub (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (U : Subgroup (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))
    (hU : IsOpen (U : Set (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)))))
    (j : U.comap (OuterPullback.incl (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))) →ₜ* U)
    (hj : ∀ d, ((j d : U) : OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))) =
      OuterPullback.incl _ (d : GeomProP K F p)) :
    ∃ (L : IntermediateField k (AlgebraicClosure k))
      (_ : U.map (OuterPullback.proj _) ≤ L.fixingSubgroup) (J : SAV.AbVar L)
      (P : continuousCohomology 1 (TopRep.res (j : U.comap (OuterPullback.incl _) →* U)
          (twistRep ((φ ^ 1).comp ((OuterPullback.proj _).comp U.subtype))
            (trivialRep ℚ_[p] ℚ_[p] U))) →ₗ[ℚ_[p]]
        (TateModule p (J.Point (AlgebraicClosure k)) →+ ℚ_[p])),
      (∀ μ : Module.Dual ℚ_[p] _,
        ∃ (c : ℚ_[p]) (t : TateModule p (J.Point (AlgebraicClosure k))), ∀ y, μ y = c * P y t) ∧
      (∀ t, (∀ y, P y t = 0) → t = 0) ∧
      ∀ (u : U) (α : U.comap (OuterPullback.incl _) →ₜ* U.comap (OuterPullback.incl _))
        (hα : ∀ d, j (α d) = u⁻¹ * j d * u) (σ : Gal(AlgebraicClosure k/L)),
        (∀ a, σ a = (OuterPullback.proj _ (U.subtype u) :
          AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) a) → ∀ y t,
          P ((conjAction j (twistRep ((φ ^ 1).comp ((OuterPullback.proj _).comp U.subtype))
            (trivialRep ℚ_[p] ℚ_[p] U)) u α hα 1).hom y) (TateModule.map (J.map σ.toAlgHom) t) =
          ((φ (OuterPullback.proj _ (U.subtype u)) : ℚ_[p]ˣ) : ℚ_[p]) * P y t := by
  sorry

end Local

end SectionConjecture
