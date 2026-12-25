import SectionConjecture.PartI.GeometricCohomology
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.OrbitShapiroRestriction
import SectionConjecture.Standard.ShapiroAutomorphism

/-!
# The arithmetic action on `H²` of an open subgroup of `Δ`

Let `V` be an open subgroup of `Δ = GeomProP K F p`, and `β` a continuous automorphism of `Δ` with
`β(V) = V` whose outer class is that of `y ∈ π₁(X)`. Then `β` acts on `H²(V, ℤ_p)` by `χ(y)⁻¹`,
for `χ` the `p`-adic cyclotomic character (`map_restrictSubgroupHom_H2_eq_smul`): on `H²(Δ, ℤ_p)`
this is `exists_H2_equiv`, as inner automorphisms act trivially (`autCohomAction_eq_of_mk_eq`),
and corestriction `H²(V, ℤ_p) → H²(Δ, ℤ_p)` is an isomorphism (`bijective_sum_two`) compatible
with `β` (`Standard.map_restrictSubgroupHom_eq_smul`). Passing to `ℚ_p`-coefficients
(`map_smul_trivialResId_eq_self`) gives the triviality of the action of `G_L` on
`H²(Δ_U, ℚ_p(1))` in `LocalPDOpen.lean` (draft §5, splitglobal.tex l.333–334).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard

section Outer

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [LocallyCompactSpace D]
  (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul R A]

/-- **The action on cohomology with trivial coefficients depends only on the outer class**:
inner automorphisms act trivially (`Standard.map_eq_id_of_inner`). -/
theorem autCohomAction_eq_of_mk_eq (α β : ContinuousAut D)
    (h : ContinuousOut.mk α = ContinuousOut.mk β) (n : ℕ) :
    autCohomAction R A β n = autCohomAction R A α n := by
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp h
  obtain rfl : β = α * ContinuousAut.conj d := by rw [hd, mul_inv_cancel_left]
  have hinn : ContinuousCohomology.map
      (ContinuousMonoidHom.toContinuousMonoidHom (ContinuousAut.conj d)⁻¹)
      (trivialResId R A _) n = 𝟙 _ :=
    map_eq_id_of_inner d _ (fun x ↦ ContinuousAut.conj_inv_apply d x) _ (fun _ ↦ rfl) n
  have hcomp := ContinuousCohomology.map_comp
    (ContinuousMonoidHom.toContinuousMonoidHom (ContinuousAut.conj d)⁻¹)
    (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹) (trivialResId R A _) (trivialResId R A _) n
  rw [hinn, Category.id_comp] at hcomp
  change ContinuousCohomology.map
      (ContinuousMonoidHom.toContinuousMonoidHom (α * ContinuousAut.conj d)⁻¹)
      (trivialResId R A _) n =
    ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹)
      (trivialResId R A _) n
  rw [← hcomp]
  exact TauCeti.ContinuousCohomology.map_congr
    (ContinuousMonoidHom.ext fun _ ↦ by rw [mul_inv_rev]; rfl) (by rw [mul_inv_rev]; rfl) n

end Outer

section Open

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]

/-- **An automorphism of `Δ` with the outer class of `y ∈ π₁(X)` acts on `H²(V, ℤ_p)` by
`χ(y)⁻¹`**, for `V` open in `Δ` and stable under it. -/
theorem map_restrictSubgroupHom_H2_eq_smul (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (V : Subgroup (GeomProP K F p)) (hV : IsOpen (V : Set (GeomProP K F p)))
    (β : ContinuousAut (GeomProP K F p)) (y : Pi1 K F)
    (hβy : ContinuousOut.mk β = outerPi1 K F p y)
    (hβV : ∀ d ∈ V, ContinuousMonoidHom.toContinuousMonoidHom β⁻¹ d ∈ V)
    (x : continuousCohomology 2 (trivialRep ℤ_[p] ℤ_[p] V)) :
    (ContinuousCohomology.map
      (restrictSubgroupHom (ContinuousMonoidHom.toContinuousMonoidHom β⁻¹) V hβV)
      (trivialResId ℤ_[p] ℤ_[p] _) 2).hom x =
      (((cyclotomicCharacter (Kbar K F) p
        ((pi1Res K F y : Kbar K F ≃ₐ[K] Kbar K F) : Kbar K F ≃+* Kbar K F))⁻¹ : ℤ_[p]ˣ) :
          ℤ_[p]) • x := by
  have : Finite (GeomProP K F p ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, he⟩ := exists_H2_equiv (K := K) (F := F) p hF hg
  refine map_restrictSubgroupHom_eq_smul _ (β⁻¹).surjective V hV hβV 2
    (bijective_sum_two p hF hg V hV).1 _ (fun z ↦ ?_) x
  have h1 := autCohomAction_eq_of_mk_eq ℤ_[p] ℤ_[p] (conjAut K F p y) β hβy.symm 2
  apply e.injective
  rw [map_smul, smul_eq_mul, ← he y z, ← h1]
  rfl

end Open


section Rational

open PartI

variable (p : ℕ) [Fact p.Prime]

/-- **A map on `ℚ_p`-cohomology that fixes the specialized integral classes is the identity.** Let
`X ⊆ Y` be a `ℤ_p`-lattice in a continuous `ℚ_p`-representation of a compact group `V`, spanning
`Y` up to powers of `p`, and let `(γ, g)`, `(γ, g')` be compatible pairs on `X` and `Y` that agree
on `X`. If `(γ, g)` acts trivially on `Hⁿ(V, X)`, then `(γ, g')` acts trivially on `Hⁿ(V, Y)`:
every class of `Hⁿ(V, Y)` is, up to a power of `p`, specialized from `Hⁿ(V, X)`
(`Standard.exists_pow_smul_eq_cohomologySpecialization`). -/
theorem map_eq_self_of_map_eq_self_of_lattice {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] {X : TopRep ℤ_[p] V} {Y : TopRep ℚ_[p] V}
    (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (hfe : Topology.IsOpenEmbedding f)
    (hspan : ∀ y : Y, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f)
    (γ : V →ₜ* V) (g : TopRep.res (γ : V →* V) X ⟶ X) (g' : TopRep.res (γ : V →* V) Y ⟶ Y)
    (hc : ∀ x, f (g x) = g' (f x)) (n : ℕ)
    (hg : ∀ a, ContinuousCohomology.map γ g n a = a) (z : continuousCohomology n Y) :
    (ContinuousCohomology.map γ g' n).hom z = z := by
  obtain ⟨m, b, hb⟩ := exists_pow_smul_eq_cohomologySpecialization f hf hfe hspan n z
  have hp0 : ((p : ℚ_[p]) ^ m) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  apply smul_right_injective _ hp0
  change (p : ℚ_[p]) ^ m • (ContinuousCohomology.map γ g' n).hom z = (p : ℚ_[p]) ^ m • z
  rw [← map_smul, hb]
  have h := cohomologySpecialization_map γ f hf g g' f hf hc n b
  refine h.symm.trans ?_
  exact congrArg (cohomologySpecialization f hf n) (hg b)

/-- **A scalar automorphism fixing `Hⁿ(V, ℤ_p)` fixes `Hⁿ(V, ℚ_p)`**, for a compact group `V`
and trivial coefficients: the pair `(γ, c)` acts trivially on `Hⁿ(V, ℤ_p)`, hence on `Hⁿ(V, ℚ_p)`
(`map_eq_self_of_map_eq_self_of_lattice`). -/
theorem map_smul_trivialResId_eq_self {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] (γ : V →ₜ* V) (c : ℤ_[p]) (n : ℕ)
    (hg : ∀ a, ContinuousCohomology.map γ (c • trivialResId ℤ_[p] ℤ_[p] (γ : V →* V)) n a = a)
    (z : continuousCohomology n (trivialRep ℚ_[p] ℚ_[p] V)) :
    (ContinuousCohomology.map γ ((c : ℚ_[p]) • trivialResId ℚ_[p] ℚ_[p] (γ : V →* V)) n).hom z =
      z := by
  let f : trivialRep ℤ_[p] ℤ_[p] V →SL[algebraMap ℤ_[p] ℚ_[p]] trivialRep ℚ_[p] ℚ_[p] V :=
    { toFun := fun x ↦ ((x : ℤ_[p]) : ℚ_[p])
      map_add' := PadicInt.coe_add
      map_smul' := PadicInt.coe_mul
      cont := continuous_subtype_val }
  have hspan (y : trivialRep ℚ_[p] ℚ_[p] V) : ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(y : ℚ_[p])‖ hp
    have hle : ‖(p : ℚ_[p]) ^ m * (y : ℚ_[p])‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
        inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
      exact hm.le
    exact ⟨m, ⟨_, hle⟩, rfl⟩
  exact map_eq_self_of_map_eq_self_of_lattice p f (fun _ _ ↦ rfl) PadicInt.isOpenEmbedding_coe
    hspan γ _ _ (fun x ↦ PadicInt.coe_mul c x) n hg z

end Rational

end SectionConjecture
