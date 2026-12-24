import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.MetroClassesLocal

/-!
# The nonzero regular pairing (P4)

Step P4 of the proof of Theorem 5.1 (#709), draft §5, splitglobal.tex l.378–410: "local
perfection gives a global class `c ∈ 𝒞` and a local class in `H²(Π_v, Λ(1))` with nonzero
specialized pairing at some large `j`. We can require the local class to come from
`H²(Π_v, Λ_v(1))`, allowing a right translation on `c`. […] We have therefore found
`d ∈ H²(Π_v, Λ_v(1))`, `c ∈ H²(Π, Λ(1))` with nonzero regular pairing at the chosen level."

For `ρ_v = ρ ∘ ι` the local group is `Γ_v = Gamma ρ_v`, with `gammaComap ρ ι : Γ_v → Γ`. A
splitting `s_v` of `Π_v` compatible with `s` (`hsv`) gives `Λ_v(1) = lambdaRep p s_v χ_v`; the
splitting obtained from `s` by pullback is one, so it is a parameter here.

* `gammaComap ρ ι : Gamma (ρ.comp ι) →* Gamma ρ`, continuous, and `gammaComapONS` the preimage
  of an open normal subgroup.
* `localDotPairing`: for an open normal `U ≤ Γ` with preimage `U_v ≤ Γ_v`, the pairing
  `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p(2)` over `Π_v`, `(φ, ψ) ↦ Σ_α φ(α) ψ(α)`. It is the
  coefficient at the identity of the rule `(δ_α, δ_β) ↦ δ_{α⁻¹β}` of l.414–418.
* `regPair U d c ∈ H⁴(Π_v, ℤ_p(2))`: the regular pairing at level `U`, the cup product of the
  regular specializations of `d` and of the restriction of `c` to `Π_v`.
* `exists_regPair_ne_zero` (`sorry`): `eq:pair`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti

open scoped Semidirect

section Comap

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] (ρ : G →* ContinuousOut D) {G' : Type} [Group G'] (ι : G' →* G)

theorem tateImage_comp_le : tateImage (ρ.comp ι) ≤ tateImage ρ := by
  rintro _ ⟨g, rfl⟩
  exact ⟨ι g, rfl⟩

/-- **The map `Γ_v → Γ`** for the outer action `ρ ∘ ι`: the identity on `T`, and the inclusion
of the images `im(G' → Aut T) ≤ im(G → Aut T)`. -/
def gammaComap : Gamma (ρ.comp ι) →* Gamma ρ :=
  SemidirectProduct.map (MonoidHom.id _) (Subgroup.inclusion (tateImage_comp_le ρ ι))
    fun _ ↦ rfl

@[simp]
theorem gammaComap_left (γ : Gamma (ρ.comp ι)) : (gammaComap ρ ι γ).left = γ.left :=
  rfl

theorem continuous_gammaComap : Continuous (gammaComap ρ ι) :=
  SemidirectTop.continuous_iff.mpr ⟨SemidirectTop.continuous_left,
    (continuous_subtype_val.comp SemidirectTop.continuous_right).subtype_mk _⟩

/-- The preimage in `Γ_v` of an open normal subgroup of `Γ`. -/
def gammaComapONS (U : OpenNormalSubgroup (Gamma ρ)) : OpenNormalSubgroup (Gamma (ρ.comp ι)) where
  toOpenSubgroup := OpenSubgroup.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι) U.toOpenSubgroup
  isNormal' := U.isNormal'.comap _

theorem gammaComapONS_toSubgroup (U : OpenNormalSubgroup (Gamma ρ)) :
    (gammaComapONS ρ ι U).toSubgroup = U.toSubgroup.comap (gammaComap ρ ι) :=
  rfl

/-- The injection `Γ_v/U_v → Γ/U` induced by `gammaComap`. -/
def gammaComapQuot (U : OpenNormalSubgroup (Gamma ρ)) :
    Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup →* Gamma ρ ⧸ U.toSubgroup :=
  QuotientGroup.map _ _ (gammaComap ρ ι) le_rfl

theorem gammaComapQuot_smul (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma (ρ.comp ι))
    (α : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup) :
    gammaComapQuot ρ ι U (γ • α) = gammaComap ρ ι γ • gammaComapQuot ρ ι U α := by
  induction α using QuotientGroup.induction_on with
  | H α => rfl

/-- The dot product of functions on `Γ_v/U_v` and on `Γ/U`, along an equivariant map
`q : Γ_v/U_v → Γ/U`, is invariant under simultaneous translation. -/
theorem sum_smul_mul_smul {R Γv Γ : Type} [CommRing R] [Group Γv] [Group Γ] {Uv : Subgroup Γv}
    {U : Subgroup Γ} [Fintype (Γv ⧸ Uv)] (q : Γv ⧸ Uv → Γ ⧸ U) (f : Γv →* Γ)
    (hq : ∀ γ α, q (γ • α) = f γ • q α) (γ : Γv) (c : R) (φ : Γv ⧸ Uv → R) (ψ : Γ ⧸ U → R) :
    ∑ α, (c • φ (γ⁻¹ • α)) * (c • ψ ((f γ)⁻¹ • q α)) = (c * c) • ∑ α, φ α * ψ (q α) := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun α ↦ ?_
  rw [MulAction.toPerm_apply, ← map_inv, ← hq]
  simp only [smul_eq_mul]
  ring

end Comap

section Pairing

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The map `G_k → G_{K,S}` along which the local outer action is pulled back. -/
abbrev localGalHom : Field.absoluteGaloisGroup k →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (galSHom S).comp (Standard.decompHom ι).toMonoidHom

variable (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
  (sv : AbelianSplitting (ρ.comp (localGalHom S k ι)))
  (hsv : ∀ x, gammaComap ρ (localGalHom S k ι) (AbelianSplitting.toGammaHom _ sv x) =
    AbelianSplitting.toGammaHom ρ s (localToGlobalHom S p k ι (ρ := ρ) x))
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)]

/-- The twist `ℤ_p(2)` as a representation of `Π_v`, by the square of the local character. -/
abbrev localTwistTwo : TopRep ℤ_[p] (OuterPullback (ρ.comp (localGalHom S k ι))) :=
  twistRep (((χ.comp (localGalHom S k ι)) ^ 2).comp (OuterPullback.proj _))
    (Standard.trivialRep ℤ_[p] ℤ_[p] (OuterPullback (ρ.comp (localGalHom S k ι))))

/-- **The regular dot pairing at level `U`** over `Π_v`:
`ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → ℤ_p(2)`, `(φ, ψ) ↦ Σ_{α ∈ Γ_v/U_v} φ(α) ψ(α)`. This is the
coefficient at the identity of the pairing `(δ_α, δ_β) ↦ δ_{α⁻¹β}` of splitglobal.tex
l.414–418, and the dot product of P2 on the image of `Γ_v/U_v` in `Γ/U`. -/
def localDotPairing (U : OpenNormalSubgroup (Gamma ρ)) :
    TopPairing (twistPermRep p sv (χ.comp (localGalHom S k ι))
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
      (TopRep.res (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom
        (twistPermRep p s χ U.toSubgroup))
      (localTwistTwo S p k ι χ (ρ := ρ)) :=
  letI := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
  { bil := LinearMap.mk₂ ℤ_[p]
      (fun (φ : Gamma (ρ.comp (localGalHom S k ι)) ⧸
          (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup → ℤ_[p])
        (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) ↦
          ∑ α, φ α * ψ (gammaComapQuot ρ (localGalHom S k ι) U α))
      (fun φ φ' ψ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    cont := by
      refine continuous_finsetSum _ fun α _ ↦ ?_
      exact ((continuous_apply α).comp continuous_fst).mul
        ((continuous_apply (gammaComapQuot ρ (localGalHom S k ι) U α)).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      change ∑ α, (((χ (localGalHom S k ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((AbelianSplitting.toGammaHom _ sv g)⁻¹ • α)) *
          (((χ (localGalHom S k ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            ψ ((AbelianSplitting.toGammaHom ρ s (localToGlobalHom S p k ι (ρ := ρ) g))⁻¹ •
              gammaComapQuot ρ (localGalHom S k ι) U α)) =
        ((((χ.comp (localGalHom S k ι)) ^ 2) (OuterPullback.proj _ g) : ℤ_[p]ˣ) : ℤ_[p]) •
          ∑ α, φ α * ψ (gammaComapQuot ρ (localGalHom S k ι) U α)
      rw [← hsv, sum_smul_mul_smul _ _ (gammaComapQuot_smul ρ (localGalHom S k ι) U)]
      congr 1
      simp only [pow_two, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply] }

open scoped Classical in
/-- The basis vector at the origin of `Γ/H`: specialization at it is the regular
specialization `Λ → ℤ_p[Γ/H]`, `δ_γ ↦ δ_{γH}`. -/
def originVec {Γ : Type} [Group Γ] (H : Subgroup Γ) : Γ ⧸ H → ℤ_[p] :=
  fun x ↦ if x = ((1 : Γ) : Γ ⧸ H) then 1 else 0

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- The regular specialization of `d ∈ H²(Π_v, Λ_v(1))` at level `U`, in
`H²(Π_v, ℤ_p[Γ_v/U_v](1))`. -/
def regSpecLocal (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p sv (χ.comp (localGalHom S k ι))) :
    continuousCohomology 2 (twistPermRep p sv (χ.comp (localGalHom S k ι))
      (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (specH p sv (χ.comp (localGalHom S k ι)) (gammaComapONS ρ (localGalHom S k ι) U) le_rfl
      (originVec p _)) 2 d

/-- The restriction to `Π_v` of the regular specialization of `c ∈ H²(Π, Λ(1))` at level `U`,
in `H²(Π_v, ℤ_p[Γ/U](1))`. -/
def regSpecGlobal (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ) :
    continuousCohomology 2 (TopRep.res (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom
      (twistPermRep p s χ U.toSubgroup)) :=
  ContinuousCohomology.map (localToGlobalHom S p k ι (ρ := ρ)) (𝟙 _) 2
    (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (specH p s χ (H := U.toSubgroup) U le_rfl (originVec p U.toSubgroup)) 2 c)

/-- **The regular pairing at level `U`** (draft §5, splitglobal.tex l.380–410): the cup product,
for `localDotPairing`, of the regular specialization of `d ∈ H²(Π_v, Λ_v(1))` to
`ℤ_p[Γ_v/U_v](1)` and the restriction to `Π_v` of the regular specialization of
`c ∈ H²(Π, Λ(1))` to `ℤ_p[Γ/U](1)`, in `H⁴(Π_v, ℤ_p(2))`. -/
def regPair (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p sv (χ.comp (localGalHom S k ι))) (c : metroCohomology p s χ) :
    continuousCohomology (2 + 2) (localTwistTwo S p k ι χ (ρ := ρ)) :=
  (localDotPairing S p k ι s χ sv hsv U).cup 2 2 (regSpecLocal S p k ι χ sv U d)
    (regSpecGlobal S p k ι s χ U c)

/-- **`eq:pair`: a nonzero regular pairing** (draft §5, splitglobal.tex l.378–410). In the
setting of P3 (`globalImage_finrank_ge`), for a curve of genus `g ≥ 2` and a splitting `s_v` of
`Π_v` compatible with `s`, there are an open normal `U ≤ Γ`, `c ∈ 𝒞 = H²(Π, Λ(1))` and
`d ∈ H²(Π_v, Λ_v(1))` whose regular pairing at level `U` is nonzero.

Proof sketch (l.378–406). Take `U = P_j` for a uniform open normal `P = p^u T ⋊ H` (l.297–311).
By P3 the global image in `H²(Π_v, ℚ_p[Γ/P_j](1))` has dimension at least
`(g − 1)[K_v : ℚ_p] d_j` with `d_j = [Γ : P_j]` (`eq:index`), and the pairing there is perfect
(P2). By Lemma `lem:approx` with `V = ℤ_p(1)` (#589), globally and locally, the images of
`H²(Π, Λ(1))` and `H²(Π_v, Λ(1))` have codimension `o(d_j)`, so for `j` large some `c` and some
`d' ∈ H²(Π_v, Λ(1))` pair nontrivially. Writing `Γ` as a union of clopen sets `Γ_v t` with a
continuous section, the specialization of `d'` is a sum of specializations of classes in
`H²(Π_v, Λ_v(1))` followed by right translations (l.386–404); one term pairs nontrivially, and
its right translation moves to `c` by invariance of the dot product. -/
theorem exists_regPair_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤) :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p sv (χ.comp (localGalHom S k ι))),
      regPair S p k ι s χ sv hsv U d c ≠ 0 := by
  sorry

end Pairing

end SectionConjecture

end
