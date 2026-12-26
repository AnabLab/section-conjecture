import SectionConjecture.PartI.MetroClassesCore
import SectionConjecture.PartI.OuterGalS

/-!
# The local edge classes

Draft §5, splitglobal.tex l.174–183, for step G3 (#704): "The same local calculation applies to
`Z_n` of Section 4, with the local permutation module `ℤ_p[T_{b,n}]` for `Π_v`. […] On the two
outside groups the geometric deck action is trivial. As a consequence, a local degree-two class
with coefficients supported in the `E`-summand rationally has geometric degree zero integrally,
since the geometric top group has no torsion. We will take its integral edge class." The local
class is used in the proof of Lemma `lem:splitfactor` (l.524–537): the class `d` of `eq:pair` is
specialized at an integral vector `y ∈ ℤ_p[T_{b,n}]` with `Ey = y` rationally.

Everything is stated for an outer action `ρ : G → Out(Δ)` of any group. For the local classes,
`G = G_k` with `k = K_v`, acting through the decomposition map (`localOuter` in
`LocalPairing.lean`), and `Γ_v = Gamma ρ`.

* `gammaSubgroup ρ M hM = M ⋊ G ≤ Γ`, for a subgroup `M ≤ T` stable under the image
  `G = im(G → Aut T)` (`IsImageStable`). Then `Γ/(M ⋊ G) = T/M` with the affine action, and
  `gammaLevel ρ q` is the case `M = T^q`.
* `bnSubgroup p L b n = p^b L + p^n T` and `bnwSubgroup p L W b n = p^{b-1} W + p^b L + p^n T`,
  written multiplicatively (splitlocal.tex l.51–56 and eq:smallE). For `L` stable under the image,
  `localLevel` is `gammaSubgroup` of the first: `Γ/localLevel = T_{b,n}`, and `ℤ_p[T_{b,n}](1)` is
  `twistPermRep p s χ (localLevel …)`.
* `gammaPull`, `twistPermPull`: the pullback `ℤ_p[Γ/H'] → ℤ_p[Γ/H]` for `H ≤ H'`. For
  `H = M ⋊ G ≤ H' = A ⋊ G`, the composite `twistPermPush ≫ twistPermPull` is the sum of the
  translations by `A/M`. For `M = p^b L + p^n T` and `A = p^{b-1} W + M` it is
  `Σ_{w ∈ W} [p^{b-1} w] = p^f (1 − E)` of eq:smallE, so the `E`-part rationally is the part
  killed rationally by `twistPermPush ≫ twistPermPull`.
* `specH`: specialization `Λ(1) → ℤ_p[Γ/H](1)` at `y`, `δ_α ↦ α y`, for any `H`; `spec` of
  `MetroClasses.lean` is the case `H = gammaLevel ρ q`.
* `twistPermResIso`, `twistPermTrace`: for `H ≤ Γ` meeting every coset of `Δ`, `ℤ_p[Γ/H](1)`
  restricted to `Δ` is `ℤ_p[Δ/(H ∩ Δ)]`, with the trace to `ℤ_p`. After
  `twistPermPush ≫ twistPermPull` for `H ≤ H'` the trace is multiplied by `[H' : H]`
  (`twistPermPush_comp_twistPermPull_comp_twistPermTrace`).
* `resGeom_eq_zero_of_pushPull`: for `Δ = GeomProP K F p`, a class
  `z ∈ H²(Π, ℤ_p[Γ/(M ⋊ G)](1))` whose image under `twistPermPush ≫ twistPermPull` is torsion has
  geometric degree zero (l.177–182), by the geometric trace (`bijective_sum_two`) and
  `H²(Δ, ℤ_p) ≅ ℤ_p` (`exists_H2_equiv`).
* `resGeom_specH_eq_zero`: the case of a specialization at `y` with `Ey = y` (l.528–531).
* `localClassSystem`, `localClassSystem_mem`: its integral edge class, a compatible system in
  `levelEdgeSystem` (l.182–183, "take its edge class").

The comparison of the coefficients `H¹(Δ, ℤ/p^m[T_{b,n}](1))` with `J'_n[p^m]` of #800 is not
here.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre Standard

open scoped Semidirect

section GammaSubgroup

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] (ρ : G →* ContinuousOut D)

/-- A subgroup `M ≤ T` is **stable under the image** `G = im(G → Aut T)`. -/
def IsImageStable (M : Subgroup (TopologicalAbelianization D)) : Prop :=
  ∀ (σ : tateImage ρ) (t : TopologicalAbelianization D), t ∈ M → tateImageAction ρ σ t ∈ M

/-- **The subgroup `M ⋊ G` of `Γ = T ⋊ G`** for a subgroup `M ≤ T` stable under the image: the
stabiliser of the origin of `T/M` for the affine action, so that `Γ/(M ⋊ G) = T/M`. -/
def gammaSubgroup (M : Subgroup (TopologicalAbelianization D)) (hM : IsImageStable ρ M) :
    Subgroup (Gamma ρ) where
  carrier := {γ | γ.left ∈ M}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.one_left]
    exact one_mem _
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.mul_left] at hx hy ⊢
    exact mul_mem hx (hM _ _ hy)
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.inv_left] at hx ⊢
    exact hM _ _ (inv_mem hx)

variable {ρ}

theorem mem_gammaSubgroup {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M)
    (γ : Gamma ρ) : γ ∈ gammaSubgroup ρ M hM ↔ γ.left ∈ M :=
  Iff.rfl

theorem gammaSubgroup_mono {M A : Subgroup (TopologicalAbelianization D)}
    (hM : IsImageStable ρ M) (hA : IsImageStable ρ A) (hMA : M ≤ A) :
    gammaSubgroup ρ M hM ≤ gammaSubgroup ρ A hA :=
  fun _ h ↦ hMA h

theorem isImageStable_top : IsImageStable ρ ⊤ :=
  fun _ _ _ ↦ Subgroup.mem_top _

theorem isImageStable_powSubgroup (q : ℕ) :
    IsImageStable ρ (powSubgroup (TopologicalAbelianization D) q) :=
  fun _ _ ht ↦ map_mem_powSubgroup q _ ht

/-- `gammaLevel ρ q` is `T^q ⋊ G`. -/
theorem gammaLevel_eq_gammaSubgroup (q : ℕ) :
    gammaLevel ρ q = gammaSubgroup ρ _ (isImageStable_powSubgroup q) :=
  rfl

/-- The subgroup generated by a set stable under the image is stable. -/
theorem isImageStable_closure {S : Set (TopologicalAbelianization D)}
    (hS : ∀ (σ : tateImage ρ) t, t ∈ S → tateImageAction ρ σ t ∈ S) :
    IsImageStable ρ (Subgroup.closure S) := by
  intro σ t ht
  induction ht using Subgroup.closure_induction with
  | mem t h => exact Subgroup.subset_closure (hS σ t h)
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv]
    exact inv_mem hx

end GammaSubgroup

section Local

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} (p : ℕ)

/-- The set `{t^q | t ∈ M}`. -/
def powSet (M : Subgroup (TopologicalAbelianization D)) (q : ℕ) :
    Set (TopologicalAbelianization D) :=
  {t | ∃ u ∈ M, u ^ q = t}

theorem mapsTo_powSet {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M)
    (q : ℕ) (σ : tateImage ρ) (t : TopologicalAbelianization D) (ht : t ∈ powSet M q) :
    tateImageAction ρ σ t ∈ powSet M q := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact ⟨tateImageAction ρ σ u, hM σ u hu, (map_pow _ u q).symm⟩

/-- **`p^b L + p^n T`** (splitlocal.tex l.51–56), written multiplicatively in `T`: the subgroup
generated by the `p^b`-th powers of elements of `L` and the `p^n`-th powers. -/
def bnSubgroup (L : Subgroup (TopologicalAbelianization D)) (b n : ℕ) :
    Subgroup (TopologicalAbelianization D) :=
  Subgroup.closure (powSet L (p ^ b) ∪ powSet ⊤ (p ^ n))

/-- **`p^{b-1} W + p^b L + p^n T`** (eq:smallE, splitlocal.tex l.63–70): the translations by the
elements `p^{b-1} w` of `T_{b,n}` for `w ∈ W` form `bnwSubgroup / bnSubgroup`. -/
def bnwSubgroup (L W : Subgroup (TopologicalAbelianization D)) (b n : ℕ) :
    Subgroup (TopologicalAbelianization D) :=
  Subgroup.closure (powSet W (p ^ (b - 1)) ∪ (powSet L (p ^ b) ∪ powSet ⊤ (p ^ n)))

variable {p}

theorem isImageStable_bnSubgroup {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable ρ L) (b n : ℕ) : IsImageStable ρ (bnSubgroup p L b n) :=
  isImageStable_closure fun σ t ht ↦ ht.elim (fun h ↦ Or.inl (mapsTo_powSet hL _ σ t h))
    fun h ↦ Or.inr (mapsTo_powSet isImageStable_top _ σ t h)

theorem isImageStable_bnwSubgroup {L W : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable ρ L) (hW : IsImageStable ρ W) (b n : ℕ) :
    IsImageStable ρ (bnwSubgroup p L W b n) :=
  isImageStable_closure fun σ t ht ↦ ht.elim (fun h ↦ Or.inl (mapsTo_powSet hW _ σ t h))
    fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (mapsTo_powSet hL _ σ t h)))
      fun h ↦ Or.inr (Or.inr (mapsTo_powSet isImageStable_top _ σ t h))

theorem bnSubgroup_le_bnwSubgroup (L W : Subgroup (TopologicalAbelianization D)) (b n : ℕ) :
    bnSubgroup p L b n ≤ bnwSubgroup p L W b n :=
  Subgroup.closure_mono Set.subset_union_right

theorem powSubgroup_le_bnSubgroup (L : Subgroup (TopologicalAbelianization D)) (b n : ℕ) :
    powSubgroup (TopologicalAbelianization D) (p ^ n) ≤ bnSubgroup p L b n :=
  Subgroup.closure_mono fun _ ⟨u, hu⟩ ↦ Or.inr ⟨u, trivial, hu⟩

variable (ρ p) in
/-- **The local level** `(p^b L + p^n T) ⋊ G ≤ Γ_v`, for `L ≤ T` stable under the image: the
stabiliser of the origin of `T_{b,n} = T/(p^b L + p^n T)` (splitlocal.tex l.51–56), so that
`twistPermRep p s χ (localLevel …)` is the local permutation module `ℤ_p[T_{b,n}](1)` of
splitglobal.tex l.174–176. -/
abbrev localLevel {L : Subgroup (TopologicalAbelianization D)} (hL : IsImageStable ρ L)
    (b n : ℕ) : Subgroup (Gamma ρ) :=
  gammaSubgroup ρ (bnSubgroup p L b n) (isImageStable_bnSubgroup hL b n)

/-- `T_n → T_{b,n}`: the level `p^n` lies in the local level. The coefficient map `π_{n,*}` of
splitglobal.tex l.176 is `twistPermPush` along this inclusion. -/
theorem gammaLevel_le_localLevel {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable ρ L) (b n : ℕ) : gammaLevel ρ (p ^ n) ≤ localLevel ρ p hL b n :=
  fun _ h ↦ powSubgroup_le_bnSubgroup L b n h

end Local

section Pull

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

/-- **Pullback** `ℤ_p[Γ/H'] → ℤ_p[Γ/H]` for `H ≤ H'`: composition with `Γ/H → Γ/H'`. -/
def gammaPull {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') :
    gammaPermRep ρ p H' ⟶ gammaPermRep ρ p H :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (Subgroup.quotientMapOfLE h x)
      isIntertwining' := fun g ↦ by
        ext φ x
        change φ (g⁻¹ • Subgroup.quotientMapOfLE h x) =
          φ (Subgroup.quotientMapOfLE h (g⁻¹ • x))
        rw [quotientMapOfLE_smul] }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem gammaPull_apply {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') (φ : Gamma ρ ⧸ H' → ℤ_[p])
    (x : Gamma ρ ⧸ H) :
    (gammaPull p h).hom.toContinuousLinearMap φ x = φ (Subgroup.quotientMapOfLE h x) :=
  rfl

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Pullback** `ℤ_p[Γ/H'](1) → ℤ_p[Γ/H](1)` for `H ≤ H'`, as a map of representations of `Π`.
-/
def twistPermPull {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') :
    twistPermRep p s χ H' ⟶ twistPermRep p s χ H :=
  twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaPull p h))

end Pull

section SpecH

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Specialization** `Λ(1) → ℤ_p[Γ/H](1)` at `y ∈ ℤ_p[Γ/H]`: `λ ↦ λ • y`, so `δ_α ↦ α y`
(splitglobal.tex l.529–530, "`δ_α ↦ ρ_{b,n}(α) y`, where `ρ_{b,n}` is the affine action of `Γ_v`
on the quotient"). `spec p s χ q` is the case `H = gammaLevel ρ q` (`spec_eq_specH`). -/
def specH {H : Subgroup (Gamma ρ)} (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ H)
    (y : Gamma ρ ⧸ H → ℤ_[p]) : lambdaRep p s χ ⟶ twistPermRep p s χ H :=
  TopRep.ofHom
    { toContinuousLinearMap := specCLM p U hU y
      isIntertwining' := fun g ↦ by
        refine ContinuousLinearMap.ext fun l ↦ ?_
        change lamAct p U hU (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s g) * l)) y =
          ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
            gammaPermAction p _ (AbelianSplitting.toGammaHom ρ s g) (lamAct p U hU l y)
        rw [map_smul, LinearMap.smul_apply, map_mul, lamAct,
          PartI.IntegralMeasure.specializeQuotient_of]
        rfl }

omit [IsTopologicalGroup G] in
theorem spec_eq_specH (q : ℕ) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ q) (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) :
    spec p s χ q U hU x = specH p s χ U hU x :=
  rfl

omit [IsTopologicalGroup G] in
/-- Specialization commutes with maps of permutation modules: following `specH` at `y` by `f` is
`specH` at `f y`. -/
theorem specH_comp {H H' : Subgroup (Gamma ρ)} (f : gammaPermRep ρ p H ⟶ gammaPermRep ρ p H')
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ H) (hU' : U.toSubgroup ≤ H')
    (y : Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU y ≫ twistMap _ ((TopRep.resFunctor s.toGammaHom).map f) =
      specH p s χ U hU' (f.hom.toContinuousLinearMap y) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change f.hom.toContinuousLinearMap (lamAct p U hU l y) =
    lamAct p U hU' l (f.hom.toContinuousLinearMap y)
  rw [lamAct_apply_apply, lamAct_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul]
  congr 1
  induction g using QuotientGroup.induction_on with
  | H g => exact congrArg (fun φ ↦ φ y) (f.hom.isIntertwining' g)

end SpecH

section PullPush

open scoped Classical in
/-- The fibres of `Γ/H → Γ/H'` all have the size of the fibre over the origin. -/
theorem card_filter_quotientMapOfLE {Γ : Type*} [Group Γ] {H H' : Subgroup Γ} (h : H ≤ H')
    [Fintype (Γ ⧸ H)] (y : Γ ⧸ H') :
    (Finset.univ.filter fun x ↦ Subgroup.quotientMapOfLE h x = y).card =
      (Finset.univ.filter fun x ↦ Subgroup.quotientMapOfLE h x = ((1 : Γ) : Γ ⧸ H')).card := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    refine Finset.card_bij' (fun x _ ↦ g⁻¹ • x) (fun x _ ↦ g • x) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) (fun x _ ↦ by simp) (fun x _ ↦ by simp)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [quotientMapOfLE_smul, hx, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [quotientMapOfLE_smul, hx, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

end PullPush

section GeomSub

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (s : AbelianSplitting ρ)

omit [IsTopologicalGroup G] in
/-- `Δ` meets every coset of `M ⋊ G`. -/
theorem exists_geomToGamma_inv_mul_mem_gammaSubgroup
    {M : Subgroup (TopologicalAbelianization D)} (hM : IsImageStable ρ M) (γ : Gamma ρ) :
    ∃ d, (geomToGamma s d)⁻¹ * γ ∈ gammaSubgroup ρ M hM := by
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective _ γ.left
  refine ⟨d, ?_⟩
  change ((geomToGamma s d)⁻¹ * γ).left ∈ M
  rw [geomToGamma_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply,
    SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply]
  change (QuotientGroup.mk' _ d)⁻¹ * γ.left ∈ _
  rw [hd, inv_mul_cancel]
  exact one_mem _

variable (ρ) in
/-- The bijection `Δ / (H ∩ Δ) ≃ Γ / H`, `d ↦ d̄`, for `H ≤ Γ` meeting every coset of `Δ`; for
`H = gammaLevel ρ q` it is `geomLevelEquiv`. -/
def geomSubEquiv (H : Subgroup (Gamma ρ)) (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H) :
    D ⧸ H.comap (geomToGamma s) ≃ Gamma ρ ⧸ H :=
  Equiv.ofBijective
    (Quotient.map' (geomToGamma s) fun d d' h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa using h)
    ⟨by
      rintro ⟨d⟩ ⟨d'⟩ h
      change ((geomToGamma s d : Gamma ρ) : Gamma ρ ⧸ H) = geomToGamma s d' at h
      refine QuotientGroup.eq.mpr ?_
      rw [QuotientGroup.eq] at h
      simpa using h,
    by
      rintro ⟨γ⟩
      obtain ⟨d, hd⟩ := hH γ
      exact ⟨(d : D ⧸ H.comap (geomToGamma s)), QuotientGroup.eq.mpr hd⟩⟩

omit [IsTopologicalGroup G] in
theorem geomSubEquiv_mk (H : Subgroup (Gamma ρ)) (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H)
    (d : D) : geomSubEquiv ρ s H hH d = (geomToGamma s d : Gamma ρ ⧸ H) :=
  rfl

omit [IsTopologicalGroup G] in
theorem geomSubEquiv_smul (H : Subgroup (Gamma ρ)) (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H)
    (d : D) (y : D ⧸ H.comap (geomToGamma s)) :
    geomSubEquiv ρ s H hH (d • y) = geomToGamma s d • geomSubEquiv ρ s H hH y := by
  induction y using QuotientGroup.induction_on with
  | H y => simp [geomSubEquiv_mk]

variable (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ)

/-- **`ℤ_p[Γ/H](1)` restricted to `Δ` is a permutation module of `Δ`**, for `H ≤ Γ` meeting every
coset of `Δ`: it is `ℤ_p[Δ/(H ∩ Δ)]`, and the twist is trivial on `Δ`. For `H = gammaLevel ρ q`
it is `levelRepResIso`. -/
def twistPermResIso (H : Subgroup (Gamma ρ)) (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H) :
    TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H) ≅
      permRep ℤ_[p] ℤ_[p] (H.comap (geomToGamma s)) where
  hom := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun y ↦ ContinuousLinearMap.proj (geomSubEquiv ρ s H hH y)
      isIntertwining' := fun d ↦ by
        ext φ y
        change (((χ (OuterPullback.proj ρ (OuterPullback.incl ρ d)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((geomToGamma s d)⁻¹ • geomSubEquiv ρ s H hH y)) =
          φ (geomSubEquiv ρ s H hH (d⁻¹ • y))
        rw [OuterPullback.proj_incl, map_one, Units.val_one, one_smul, geomSubEquiv_smul,
          map_inv] }
  inv := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ((geomSubEquiv ρ s H hH).symm x)
      isIntertwining' := fun d ↦ by
        ext φ x
        change φ (d⁻¹ • (geomSubEquiv ρ s H hH).symm x) =
          ((χ (OuterPullback.proj ρ (OuterPullback.incl ρ d)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((geomSubEquiv ρ s H hH).symm ((geomToGamma s d)⁻¹ • x))
        rw [OuterPullback.proj_incl, map_one, Units.val_one, one_smul]
        congr 1
        rw [eq_comm, Equiv.symm_apply_eq, geomSubEquiv_smul, Equiv.apply_symm_apply,
          map_inv] }
  hom_inv_id := by
    ext φ x
    change φ (geomSubEquiv ρ s H hH ((geomSubEquiv ρ s H hH).symm x)) = φ x
    rw [Equiv.apply_symm_apply]
  inv_hom_id := by
    ext φ y
    change φ ((geomSubEquiv ρ s H hH).symm (geomSubEquiv ρ s H hH y)) = φ y
    rw [Equiv.symm_apply_apply]

/-- **The trace** `ℤ_p[Γ/H](1) → ℤ_p` of `Δ`: `twistPermResIso` followed by the sum over
`Δ/(H ∩ Δ)`. For `H = gammaLevel ρ q` it is the pushforward to level one
(`levelPush_comp_levelEvalOne`). -/
def twistPermTrace (H : Subgroup (Gamma ρ)) (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H)
    [(H.comap (geomToGamma s)).FiniteIndex] :
    TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H) ⟶
      trivialRep ℤ_[p] ℤ_[p] D :=
  (twistPermResIso s p χ H hH).hom ≫ permRep.sum _

omit [IsTopologicalGroup G] in
/-- **The trace after the sum over the translations**: for `H ≤ H'`, the trace of
`twistPermPush ≫ twistPermPull` is `[H' : H]` times the trace, the fibres of `Γ/H → Γ/H'` all
having `[H' : H]` points. -/
theorem twistPermPush_comp_twistPermPull_comp_twistPermTrace {H H' : Subgroup (Gamma ρ)}
    (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H)
    [(H.comap (geomToGamma s)).FiniteIndex] (k : ℕ)
    (hk : Nat.card {x : Gamma ρ ⧸ H //
      Subgroup.quotientMapOfLE h x = ((1 : Gamma ρ) : Gamma ρ ⧸ H')} = k) :
    (TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
        (twistPermPush p s χ h ≫ twistPermPull p s χ h) ≫ twistPermTrace s p χ H hH =
      (k : ℤ_[p]) • twistPermTrace s p χ H hH := by
  classical
  let _ := Fintype.ofFinite (Gamma ρ ⧸ H)
  let _ := Fintype.ofFinite (D ⧸ H.comap (geomToGamma s))
  rw [← hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  change (∑ y : D ⧸ H.comap (geomToGamma s), ContinuousLinearMap.proj (R := ℤ_[p])
      (φ := fun _ : D ⧸ H.comap (geomToGamma s) ↦ ℤ_[p]) y)
        (fun y ↦ (gammaPush p h).hom.toContinuousLinearMap φ
          (Subgroup.quotientMapOfLE h (geomSubEquiv ρ s H hH y))) =
    ((Finset.univ.filter fun x ↦ Subgroup.quotientMapOfLE h x =
      ((1 : Gamma ρ) : Gamma ρ ⧸ H')).card : ℤ_[p]) •
      (∑ y : D ⧸ H.comap (geomToGamma s), ContinuousLinearMap.proj (R := ℤ_[p])
      (φ := fun _ : D ⧸ H.comap (geomToGamma s) ↦ ℤ_[p]) y) (fun y ↦ φ (geomSubEquiv ρ s H hH y))
  simp only [sum_apply, ContinuousLinearMap.proj_apply]
  rw [Fintype.sum_equiv (geomSubEquiv ρ s H hH) _
      (fun x ↦ (gammaPush p h).hom.toContinuousLinearMap φ (Subgroup.quotientMapOfLE h x))
      (fun _ ↦ rfl),
    Fintype.sum_equiv (geomSubEquiv ρ s H hH) _ (fun x ↦ φ x) (fun _ ↦ rfl)]
  simp only [gammaPush, TopRep.hom_ofHom, ContinuousLinearMap.pi_apply, sum_apply]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, ← card_filter_quotientMapOfLE h (Subgroup.quotientMapOfLE h i),
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h1 h2 h2 <;>
    first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

omit [IsTopologicalGroup G] in
/-- The trace is injective on `Hⁿ(Δ, ·)` as soon as the sum `ℤ_p[Δ/(H ∩ Δ)] → ℤ_p` is. -/
theorem injective_map_twistPermTrace (H : Subgroup (Gamma ρ))
    (hH : ∀ γ, ∃ d, (geomToGamma s d)⁻¹ * γ ∈ H) [(H.comap (geomToGamma s)).FiniteIndex]
    (n : ℕ)
    (hsum : Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := permRep ℤ_[p] ℤ_[p] (H.comap (geomToGamma s))) (permRep.sum _) n)) :
    Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))
      (twistPermTrace s p χ H hH) n) := by
  have hid : ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))
      (twistPermResIso s p χ H hH).hom n ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id D)
          (X := permRep ℤ_[p] ℤ_[p] (H.comap (geomToGamma s))) (twistPermResIso s p χ H hH).inv n =
        𝟙 _ := by
    rw [← ContinuousCohomology.map_id_comp]
    erw [Iso.hom_inv_id]
    exact ContinuousCohomology.map_id _ n
  have hiso : Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))
      (twistPermResIso s p χ H hH).hom n) := by
    intro u v huv
    have h := congrArg (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := permRep ℤ_[p] ℤ_[p] (H.comap (geomToGamma s))) (twistPermResIso s p χ H hH).inv n) huv
    rwa [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hid,
      CategoryTheory.id_apply, CategoryTheory.id_apply] at h
  have hc := ContinuousCohomology.map_id_comp
    (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))
    (twistPermResIso s p χ H hH).hom (permRep.sum (H.comap (geomToGamma s))) n
  intro u v huv
  have h1 := congrArg (fun f ↦ f u) hc
  have h2 := congrArg (fun f ↦ f v) hc
  simp only [CategoryTheory.comp_apply] at h1 h2
  exact hiso (hsum (h1.symm.trans (huv.trans h2)))

end GeomSub

section GeomDegree

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Classes in the `E`-part rationally have geometric degree zero** (draft §5, splitglobal.tex
l.177–182: "On the two outside groups the geometric deck action is trivial. As a consequence, a
local degree-two class with coefficients supported in the `E`-summand rationally has geometric
degree zero integrally, since the geometric top group has no torsion"). Let `F/K` be a curve
function field of genus `≥ 1` in characteristic zero, `Δ = GeomProP K F p`, and
`ρ : G → Out(Δ)` continuous. Let `M ≤ A ≤ T` be subgroups stable under the image, with `M` open.
If `z ∈ H²(Π, ℤ_p[T/M](1))` and the sum over the translations by `A/M`,
`twistPermPush ≫ twistPermPull`, maps `z` to a torsion class, then `z` restricts to zero on `Δ`.
For `M = p^b L + p^n T` and `A = p^{b-1} W + M` that sum is `p^f (1 − E)`.

Proof sketch. `Δ` acts transitively on `T/M`, through `Δ → T`, so the restriction of
`ℤ_p[T/M](1)` to `Δ` is `ℤ_p[Δ/Δ_M]` with `Δ_M` the open preimage of `M`, as in
`levelRepResIso`, and likewise for `A`. Let `Σ_M : H²(Δ, ℤ_p[Δ/Δ_M]) → H²(Δ, ℤ_p)` be the trace.
It is bijective (`bijective_sum_two`), and `H²(Δ, ℤ_p) ≅ ℤ_p` has no torsion
(`exists_H2_equiv`). Now `Σ_M = Σ_A ∘ push` and `push ∘ pull = [A : M]` on `ℤ_p[Δ/Δ_A]`, so
`Σ_M ∘ pull ∘ push = [A : M] Σ_M`. Hence `[A : M] Σ_M (res z)` is torsion, so `Σ_M (res z) = 0`
and `res z = 0`. -/
theorem resGeom_eq_zero_of_pushPull (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (hρ : Continuous ρ) {M A : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hM : IsImageStable ρ M) (hA : IsImageStable ρ A) (hMA : M ≤ A)
    (hMo : IsOpen (M : Set (TopologicalAbelianization (GeomProP K F p))))
    [Finite (Gamma ρ ⧸ gammaSubgroup ρ M hM)]
    (z : continuousCohomology 2 (twistPermRep p s χ (gammaSubgroup ρ M hM)))
    (hz : IsOfFinAddOrder (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (twistPermPush p s χ (gammaSubgroup_mono hM hA hMA) ≫
        twistPermPull p s χ (gammaSubgroup_mono hM hA hMA)) 2 z)) :
    ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 := by
  classical
  have hH := exists_geomToGamma_inv_mul_mem_gammaSubgroup s hM
  have hHA := gammaSubgroup_mono hM hA hMA
  let U := (gammaSubgroup ρ M hM).comap (geomToGamma s)
  have : Finite (GeomProP K F p ⧸ U) :=
    Finite.of_equiv _ (geomSubEquiv ρ s (gammaSubgroup ρ M hM) hH).symm
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hUo : IsOpen (U : Set (GeomProP K F p)) := by
    have hU : (U : Set (GeomProP K F p)) =
        (QuotientGroup.mk : GeomProP K F p → TopologicalAbelianization _) ⁻¹' M := by
      ext d
      change (geomToGamma s d).left ∈ M ↔ _
      rw [geomToGamma_apply]
      rfl
    rw [hU]
    exact hMo.preimage continuous_quot_mk
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.card {x : Gamma ρ ⧸ gammaSubgroup ρ M hM //
      Subgroup.quotientMapOfLE hHA x = ((1 : Gamma ρ) : Gamma ρ ⧸ gammaSubgroup ρ A hA)} :=
    ⟨_, rfl⟩
  have hk : k ≠ 0 := hkdef ▸ Nat.card_ne_zero.mpr
    ⟨⟨⟨((1 : Gamma ρ) : Gamma ρ ⧸ gammaSubgroup ρ M hM), rfl⟩⟩, inferInstance⟩
  have hinj := injective_map_twistPermTrace s p χ (gammaSubgroup ρ M hM) hH 2
    (bijective_sum_two p hF hg U hUo).1
  have e1 := congrArg (fun f ↦ f z) (ContinuousCohomology.map_comp_res (OuterPullback.inclHom ρ)
    (twistPermPush p s χ (gammaSubgroup_mono hM hA hMA) ≫
      twistPermPull p s χ (gammaSubgroup_mono hM hA hMA)) 2)
  have e2 := congrArg (fun f ↦ f (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z))
    (ContinuousCohomology.map_id_comp
      ((TopRep.resFunctor (OuterPullback.inclHom ρ : GeomProP K F p →* OuterPullback ρ)).map
        (twistPermPush p s χ hHA ≫ twistPermPull p s χ hHA))
      (twistPermTrace s p χ (gammaSubgroup ρ M hM) hH) 2)
  have e3 := congrArg (fun g ↦ ContinuousCohomology.map (ContinuousMonoidHom.id _) g 2
      (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z))
    (twistPermPush_comp_twistPermPull_comp_twistPermTrace s p χ hHA hH k hkdef.symm)
  have e4 := congrArg (fun f ↦ f (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z))
    (TauCeti.ContinuousCohomology.map_smul (ContinuousMonoidHom.id _) (k : ℤ_[p])
      (twistPermTrace s p χ (gammaSubgroup ρ M hM) hH) 2)
  simp only [CategoryTheory.comp_apply, TopModuleCat.hom_smul, smul_apply] at e1 e2 e4
  have key := (congrArg (ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (X := TopRep.res (OuterPullback.inclHom ρ : GeomProP K F p →* OuterPullback ρ)
      (twistPermRep p s χ (gammaSubgroup ρ M hM)))
    (twistPermTrace s p χ (gammaSubgroup ρ M hM) hH) 2) e1).trans (e2.symm.trans (e3.trans e4))
  obtain ⟨n, hn, hnz⟩ := hz.exists_nsmul_eq_zero
  have ht : n • ((k : ℤ_[p]) • ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (twistPermTrace s p χ (gammaSubgroup ρ M hM) hH) 2
        (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z)) = 0 := by
    rw [← key, ← map_nsmul, ← map_nsmul]
    have h0 := congrArg (fun v ↦ ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (twistPermTrace s p χ (gammaSubgroup ρ M hM) hH) 2
        (ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 v)) hnz
    simp only [map_zero] at h0
    exact h0
  obtain ⟨E, -⟩ := exists_H2_equiv p hF hg
  have h := congrArg E ht
  rw [map_nsmul, map_smul, map_zero] at h
  apply hinj
  rw [map_zero]
  apply E.injective
  rw [map_zero]
  rcases smul_eq_zero.mp h with h | h
  · exact absurd h hn.ne'
  rcases smul_eq_zero.mp h with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) hk
  · exact h

/-- **The specialized local class has geometric degree zero** (draft §5, splitglobal.tex
l.528–533): for an integral vector `y ∈ ℤ_p[T/M]` with `Ey = y`, the specialization of any
`d ∈ H²(Π, Λ(1))` at `y` restricts to zero on `Δ`. Here `Ey = y` rationally means that
`twistPermPush ≫ twistPermPull` kills `y` (`ℤ_p[T/M]` has no torsion). "The specialization remains
in the `E`-part rationally. As noted above its geometric degree is zero integrally." -/
theorem resGeom_specH_eq_zero [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) (hρ : Continuous ρ)
    {M A : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hM : IsImageStable ρ M) (hA : IsImageStable ρ A) (hMA : M ≤ A)
    (hMo : IsOpen (M : Set (TopologicalAbelianization (GeomProP K F p))))
    [Finite (Gamma ρ ⧸ gammaSubgroup ρ M hM)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaSubgroup ρ M hM)
    (y : Gamma ρ ⧸ gammaSubgroup ρ M hM → ℤ_[p])
    (hy : (gammaPull p (gammaSubgroup_mono hM hA hMA)).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono hM hA hMA)).hom.toContinuousLinearMap y) = 0)
    (d : metroCohomology p s χ) :
    ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y) 2 d) = 0 := by
  refine resGeom_eq_zero_of_pushPull p s χ hF hg hρ hM hA hMA hMo _ ?_
  have hzero : specH p s χ U hU y ≫ twistPermPush p s χ (gammaSubgroup_mono hM hA hMA) ≫
      twistPermPull p s χ (gammaSubgroup_mono hM hA hMA) = 0 := by
    rw [← Category.assoc, twistPermPush, specH_comp p s χ _ U hU (hU.trans
      (gammaSubgroup_mono hM hA hMA)), twistPermPull, specH_comp p s χ _ U _ hU, hy]
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun l ↦ ?_
    exact map_zero (lamAct p U hU l)
  have h2 : ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := lambdaRep p s χ)
      (specH p s χ U hU y) 2 ≫ ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (twistPermPush p s χ (gammaSubgroup_mono hM hA hMA) ≫
          twistPermPull p s χ (gammaSubgroup_mono hM hA hMA)) 2 = 0 := by
    erw [← ContinuousCohomology.map_id_comp, hzero, ContinuousCohomology.map_zero_coeff]
  have h3 : ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (twistPermPush p s χ (gammaSubgroup_mono hM hA hMA) ≫
        twistPermPull p s χ (gammaSubgroup_mono hM hA hMA)) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y) 2 d) = 0 := by
    simpa using congrArg (fun f ↦ f.hom d) h2
  rw [h3]
  exact IsOfFinAddOrder.zero

end GeomDegree

section LocalClass

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  {M : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hM : IsImageStable ρ M)
  [Finite (Gamma ρ ⧸ gammaSubgroup ρ M hM)]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (gammaSubgroup ρ M hM : Set (Gamma ρ)))
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaSubgroup ρ M hM)
  (y : Gamma ρ ⧸ gammaSubgroup ρ M hM → ℤ_[p])

/-- **The local integral edge class** (draft §5, splitglobal.tex l.182–183 and l.528–534): the
system over `m` of the edge classes of the reductions mod `p^m` of the specialization of
`d ∈ H²(Π, Λ(1))` at `y ∈ ℤ_p[T/M]`. With `ρ` the local outer action, `M = p^b L + p^n T` and
`Ey = y` it is the edge class of l.532, in `lim_m H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
ℤ/p^m[T_{b,n}](1)))` (`localClassSystem_mem`). -/
def localClassSystem (d : metroCohomology p s χ) :
    ∀ m, LevelEdgeH p s χ (gammaSubgroup ρ M hM) hρ hχ hH m :=
  fun m ↦ levelEdgeMod p s χ _ hρ hχ hH m
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y) 2 d)

/-- **The local edge classes form a compatible system** for `y` with `Ey = y` (draft §5,
splitglobal.tex l.177–183), for a curve of genus `≥ 2`: the specialization has geometric degree
zero (`resGeom_specH_eq_zero`) and `Δ` has trivial centre (`center_geomProP_eq_bot`). -/
theorem localClassSystem_mem [T2Space (OuterPullback ρ)] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {A : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hA : IsImageStable ρ A) (hMA : M ≤ A)
    (hMo : IsOpen (M : Set (TopologicalAbelianization (GeomProP K F p))))
    (hy : (gammaPull p (gammaSubgroup_mono hM hA hMA)).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono hM hA hMA)).hom.toContinuousLinearMap y) = 0)
    (d : metroCohomology p s χ) :
    localClassSystem p s χ hM hρ hχ hH U hU y d ∈
      levelEdgeSystem p s χ (gammaSubgroup ρ M hM) hρ hχ hH :=
  levelEdgeMod_mem_levelEdgeSystem p s χ _ hρ hχ hH (center_geomProP_eq_bot hF hg p) _
    (resGeom_specH_eq_zero p s χ hF (le_trans (by norm_num) hg) hρ hM hA hMA hMo U hU y hy d)

end LocalClass

end SectionConjecture

end
