import SectionConjecture.PartI.SectionDescent

/-!
# The class of the section under the descent data

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.144–156): "Over a number field two such sections
conjugate at every permitted place are globally conjugate … The class of `s` over `L` is
therefore invariant under the descent data."

The setting is that of `PartI.CurveDescent`: `e : Ω_{FE} ≃ Ω_F` identifies algebraic closures, is
the inclusion `E ⊆ K` on constants and carries `FE` into `F`, with `F = K · e(FE)`. Fix
`τ ∈ Gal(Ω_{FE}/FE)` and put `ρ = e τ e⁻¹`. Conjugation by `ρ` carries the section `f` over `K` to a
section over the open subgroup `G_L` of `G_K`, where `L = K · ρ(K)`.

`exists_conj_of_local_conj` shows that this conjugate is geometrically conjugate to `f` modulo
`Δ'`, given two inputs: local conjugacy at the places over odd primes (from the marks), and the
local-global principle for geometrically abelian sections over an open subgroup of `G_K`.

The proof works inside `π₁` over `E`, through the comparison `ι : π₁(K) ↪ π₁(E)`
(`exists_pi1_descent`). There, conjugation by `ρ` becomes conjugation by the class `y` of `τ`. So
the conjugate section is `g' ↦ ι⁻¹(y · ι(f(g)) · y⁻¹)`, where `γ(g') = ȳ γ(g) ȳ⁻¹`. This is an
honest continuous section over `G_L`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IntermediateField

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K} {FE : Type} [Field FE] [Algebra E FE]
  {e : Ω FE ≃+* Ω F}
  (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
  (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a)
  (hF : IsCurveFunctionField K F)
  (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

include he in
/-- Write `ρ = e τ e⁻¹`. If `σ' ρ = ρ σ`, then `e⁻¹ σ' e = τ (e⁻¹ σ e) τ⁻¹`. -/
theorem conjGal_eq_of_rel (τ : Gal(Ω FE / FE)) {σ σ' : Gal(Ω F / F)}
    (hrel : ∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) :
    conjGal e he σ' = τ * conjGal e he σ * τ⁻¹ := by
  refine AlgEquiv.ext fun w ↦ ?_
  have h1 := hrel (e (τ⁻¹ w))
  rw [e.symm_apply_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h1
  rw [conjGal_apply, h1, e.symm_apply_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    conjGal_apply, AlgEquiv.aut_inv]

include he hc hF hgen in
/-- **Conjugation by the descent data preserves `Δ'`.** Write `ρ = e τ e⁻¹` and `Δ'` for the
closure of the commutator subgroup of the geometric fundamental group. If `κ' ρ = ρ κ` and the
class of `κ` lies in `Δ'`, so does the class of `κ'`. Through `ι : π₁(K) ↪ π₁(E)`
(`exists_pi1_descent`), the class of `κ'` is the conjugate of the class of `κ` by the class of `τ`,
and `Δ'` over `K` is the preimage of `Δ'` over `E` (`mem_closure_commutator_iff_of_pi1_descent`),
which is normal. -/
theorem mem_closure_commutator_of_descent_rel [NumberField K] (hFE : IsCurveFunctionField E FE)
    (τ : Gal(Ω FE / FE)) {κ κ' : Gal(Ω F / F)}
    (hrel : ∀ x, κ' (e (τ (e.symm x))) = e (τ (e.symm (κ x))))
    (hκ : (κ : Pi1 K F) ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    (κ' : Pi1 K F) ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  obtain ⟨ι, hιi, hιker, -, hιj⟩ := exists_pi1_descent he hc hF hgen hFE
  have hιD := mem_closure_commutator_iff_of_pi1_descent ι hιi hιker
  rw [← hιD, ← hιj, conjGal_eq_of_rel he τ hrel, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, hιj]
  exact (Subgroup.is_normal_topologicalClosure _).conj_mem _ ((hιD _).mpr hκ) _

include he hc hF hgen in
/-- **The class of the section is invariant under the descent data, from local conjugacy**
(draft Lemma 8.2, `lem:graph`, cutjoint.tex l.144–156). Write `Δ'` for the closure of the
commutator subgroup of the geometric fundamental group. Fix `τ ∈ Gal(Ω_{FE}/FE)`, and consider
the pairs `σ, σ' ∈ Gal(Ω_F/F)` with `σ' ρ = ρ σ` for `ρ = e τ e⁻¹`. Suppose:
* (`hloc`) at each place `V` of `K̄` over an odd prime, some geometric `a` conjugates `f` to its
  transport by `ρ` on the decomposition group of `V`, modulo `Δ'`;
* (`hlg`) two geometrically abelian sections over an open subgroup of `G_K` that are conjugate
  modulo `Δ'` on the decomposition groups at the odd places are conjugate modulo `Δ'`.

Then a single geometric `δ` conjugates `f` to its transport by `ρ`, modulo `Δ'`.

The proof. Through `ι : π₁(K) ↪ π₁(E)` (`exists_pi1_descent`), the transport of `f` by `ρ` is the
continuous section `v(g') = ι⁻¹(y · ι(f(g)) · y⁻¹)` over the open subgroup `G_L` of those `g'`
with `ȳ⁻¹ γ(g') ȳ = γ(g)` in `γ(G_K)`. Here `y` is the class of `τ`. Apply `hlg` to `f` and `v`
over `G_L`, with the local conjugacy from `hloc`. -/
theorem exists_conj_of_local_conj [NumberField K] (hFE : IsCurveFunctionField E FE)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (τ : Gal(Ω FE / FE))
    (hloc : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
        (∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) →
        res K F σ' ∈ ValuationSubring.decompositionSubgroup K V →
        (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
        (σ' : Pi1 K F) * (a * f (res K F σ') * a⁻¹)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hlg : ∀ (G' : OpenSubgroup (GK K F)) (u v : G' → Pi1 K F), Continuous u → Continuous v →
      (∀ g, pi1Res K F (u g) = g) → (∀ g, pi1Res K F (v g) = g) →
      (∀ g h, u (g * h) * (u g * u h)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) →
      (∀ g h, v (g * h) * (v g * v h)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) →
      (∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g : G',
          (g : GK K F) ∈ ValuationSubring.decompositionSubgroup K V →
          u g * (a * v g * a⁻¹)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) →
      ∃ a ∈ (pi1Res K F).ker, ∀ g : G', u g * (a * v g * a⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ δ ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (δ * f (res K F σ') * δ⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  have := compactSpace_pi1 K F
  have := t2Space_pi1 E FE
  have : T2Space (GK E FE) := krullTopology_t2
  obtain ⟨ι, hιi, hιker, hιcomm, hιj⟩ := exists_pi1_descent he hc hF hgen hFE
  have hιD := mem_closure_commutator_iff_of_pi1_descent ι hιi hιker
  have hγi := constRes_injective he hc hF
  have hγc := continuous_constRes he hc hF
  have hγres := constRes_res he hc hF
  obtain ⟨H₀, hH₀o, hH₀le⟩ := exists_isOpen_le_range he hc hF hgen hFE
  have hγrange (σE : Gal(Ω FE / FE)) (h : res E FE σE ∈ (constRes he hc hF).range) :
      ∃ σ, conjGal e he σ = σE :=
    exists_conjGal_eq_of_mem_range he hc hF hgen σE h
  set γ := constRes he hc hF with hγ
  set DK := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
    with hDK
  set DE := (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
    with hDE
  have hDKn : DK.Normal := Subgroup.is_normal_topologicalClosure _
  have hDEn : DE.Normal := Subgroup.is_normal_topologicalClosure _
  -- The class `y` of `τ`, and its image `ȳ` in `G_E`.
  set y : Pi1 E FE := (τ : Pi1 E FE) with hy
  set yb : GK E FE := res E FE τ with hyb
  have hpy : pi1Res E FE y = yb := rfl
  -- Elements of `π₁(E)` over `γ(G_K)` come from `π₁(K)`.
  have hιrange (x : Pi1 E FE) (hx : pi1Res E FE x ∈ γ.range) : ∃ x', ι x' = x := by
    obtain ⟨σE, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨σ, rfl⟩ := hγrange σE hx
    exact ⟨σ, (hιj σ).symm⟩
  -- The open subgroup `G_L` of those `g'` with `ȳ⁻¹ γ(g') ȳ ∈ γ(G_K)`.
  have hRo : IsOpen (γ.range : Set (GK E FE)) := Subgroup.isOpen_mono hH₀le hH₀o
  let c : GK K F →* GK E FE := (MulAut.conj yb⁻¹).toMonoidHom.comp γ
  have hc_apply (g : GK K F) : c g = yb⁻¹ * γ g * yb := by
    show MulAut.conj yb⁻¹ (γ g) = _
    rw [MulAut.conj_apply, inv_inv]
  have hcc : Continuous c := by
    have : (c : GK K F → GK E FE) = fun g ↦ yb⁻¹ * γ g * yb := funext hc_apply
    rw [this]
    exact (continuous_const.mul hγc).mul continuous_const
  let G' : OpenSubgroup (GK K F) :=
    { toSubgroup := γ.range.comap c
      isOpen' := hRo.preimage hcc }
  have hG' (g : GK K F) : g ∈ G' ↔ yb⁻¹ * γ g * yb ∈ γ.range := by
    change c g ∈ γ.range ↔ _
    rw [hc_apply]
  -- The preimage `g` of `ȳ⁻¹ γ(g') ȳ`.
  let pre (g' : G') : GK K F := (MonoidHom.ofInjective hγi).symm ⟨c g', g'.2⟩
  have hpre (g' : G') : γ (pre g') = yb⁻¹ * γ g' * yb := by
    rw [← hc_apply]
    exact congrArg Subtype.val ((MonoidHom.ofInjective hγi).apply_symm_apply ⟨c g', g'.2⟩)
  have hγemb := (hγc.isClosedEmbedding hγi).isEmbedding
  have hprec : Continuous pre := by
    refine hγemb.continuous_iff.mpr ?_
    have : (γ ∘ pre) = fun g' : G' ↦ yb⁻¹ * γ g' * yb := funext hpre
    rw [this]
    exact (continuous_const.mul (hγc.comp continuous_subtype_val)).mul continuous_const
  have hpre_mul (g h : G') : pre (g * h) = pre g * pre h := by
    apply hγi
    rw [map_mul, hpre, hpre, hpre]
    change yb⁻¹ * γ ((g : GK K F) * h) * yb = _
    rw [map_mul]
    group
  -- The transported section `v`.
  have hvmem (g' : G') : pi1Res E FE (y * ι (f (pre g')) * y⁻¹) ∈ γ.range := by
    rw [map_mul, map_mul, map_inv, hιcomm, hres, hpre, hpy,
      show yb * (yb⁻¹ * γ g' * yb) * yb⁻¹ = γ g' by group]
    exact ⟨_, rfl⟩
  have hvex (g' : G') := hιrange _ (hvmem g')
  let v (g' : G') : Pi1 K F := (hvex g').choose
  have hv (g' : G') : ι (v g') = y * ι (f (pre g')) * y⁻¹ := (hvex g').choose_spec
  have hιemb := (ι.continuous.isClosedEmbedding hιi).isEmbedding
  have hvc : Continuous v := by
    refine hιemb.continuous_iff.mpr ?_
    have : (⇑ι.toContinuousMap ∘ v) = fun g' : G' ↦ y * ι (f (pre g')) * y⁻¹ := funext hv
    rw [this]
    exact (continuous_const.mul (ι.continuous.comp (hcont.comp hprec))).mul continuous_const
  have hvres (g' : G') : pi1Res K F (v g') = g' := by
    apply hγi
    rw [← hιcomm, hv, map_mul, map_mul, map_inv, hιcomm, hres, hpre, hpy]
    group
  have hvab (g h : G') : v (g * h) * (v g * v h)⁻¹ ∈ DK := by
    rw [← hιD, map_mul, map_inv, map_mul, hv, hv, hv, hpre_mul]
    have h1 := (hιD _).mpr (hab (pre g) (pre h))
    rw [map_mul, map_inv, map_mul] at h1
    convert hDEn.conj_mem _ h1 y using 1
    group
  -- The transport by `ρ = e τ e⁻¹` of a value of `f` is a value of `v`.
  have hrel_conj (σ σ' : Gal(Ω F / F))
      (hrel : ∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) :
      conjGal e he σ' = τ * conjGal e he σ * τ⁻¹ :=
    conjGal_eq_of_rel he τ hrel
  have hισ' (σ σ' : Gal(Ω F / F)) (hrel : ∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) :
      ι (σ' : Pi1 K F) = y * ι (σ : Pi1 K F) * y⁻¹ := by
    rw [← hιj, ← hιj, hrel_conj σ σ' hrel, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
  have hγσ' (σ σ' : Gal(Ω F / F)) (hrel : ∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) :
      γ (res K F σ') = yb * γ (res K F σ) * yb⁻¹ := by
    rw [hγres, hγres, hrel_conj σ σ' hrel, map_mul, map_mul, map_inv]
  -- Local conjugacy of `f` and `v` at the odd places.
  have hloc' : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∀ g : G',
        (g : GK K F) ∈ ValuationSubring.decompositionSubgroup K V →
        f g * (a * v g * a⁻¹)⁻¹ ∈ DK := by
    intro V hV
    obtain ⟨a, ha, hav⟩ := hloc V hV
    refine ⟨a⁻¹, inv_mem ha, fun g' hg' ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (f (pre g'))
    have hσres : res K F σ = pre g' := by
      have h1 := congrArg (pi1Res K F) hσ
      rwa [hres] at h1
    have hrange : res E FE (τ * conjGal e he σ * τ⁻¹) ∈ γ.range := by
      rw [map_mul, map_mul, map_inv, ← hγres, hσres, hpre]
      refine ⟨(g' : GK K F), ?_⟩
      rw [← hyb]
      group
    obtain ⟨σ', hσ'⟩ := hγrange _ hrange
    have hrel (x : Ω F) : σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x))) := by
      have h1 := congrArg (fun φ : Gal(Ω FE / FE) ↦ φ (τ (e.symm x))) hσ'
      simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply,
        conjGal_apply, e.apply_symm_apply] at h1
      rw [← h1, e.apply_symm_apply]
    have hσ'res : res K F σ' = g' := by
      apply hγi
      rw [hγσ' σ σ' hrel, hσres, hpre]
      group
    have hσ'v : (σ' : Pi1 K F) = v g' := by
      apply hιi
      rw [hv, hισ' σ σ' hrel, hσ]
    have h1 := hav σ σ' hrel (by rw [hσ'res]; exact hg') (by
      rw [hσres, hσ, mul_inv_cancel]
      exact Subgroup.one_mem _)
    rw [hσ'v, hσ'res] at h1
    convert hDKn.conj_mem _ (DK.inv_mem h1) a⁻¹ using 1
    group
  obtain ⟨a, ha, hav⟩ := hlg G' (fun g ↦ f g) v (hcont.comp continuous_subtype_val) hvc
    (fun g ↦ hres g) hvres (fun g h ↦ hab g h) hvab hloc'
  refine ⟨a⁻¹, inv_mem ha, fun σ σ' hrel hσ ↦ ?_⟩
  have hg' : res K F σ' ∈ G' := by
    rw [hG', hγσ' σ σ' hrel]
    exact ⟨res K F σ, by group⟩
  let g' : G' := ⟨res K F σ', hg'⟩
  have hpre' : pre g' = res K F σ := by
    apply hγi
    rw [hpre]
    change yb⁻¹ * γ (res K F σ') * yb = _
    rw [hγσ' σ σ' hrel]
    group
  have hP : (σ' : Pi1 K F) * (v g')⁻¹ ∈ DK := by
    rw [← hιD, map_mul, map_inv, hv, hισ' σ σ' hrel, hpre']
    have h1 := (hιD _).mpr hσ
    rw [map_mul, map_inv] at h1
    convert hDEn.conj_mem _ h1 y using 1
    group
  have hQ : f (res K F σ') * (a * v g' * a⁻¹)⁻¹ ∈ DK := hav g'
  convert DK.mul_mem hP (hDKn.conj_mem _ (DK.inv_mem hQ) a⁻¹) using 1
  group

end SectionConjecture.PartI
