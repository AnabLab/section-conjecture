import SectionConjecture.PartI.LocalCentralizer
import SectionConjecture.PartI.LocalPointSection
import SectionConjecture.PartI.MarkRigidity
import SectionConjecture.PartI.MarkedSection
import SectionConjecture.Standard.ValuationConjugate

/-!
# Marks of sections that agree modulo `closure ⁅Δ, Δ⁆` differ by an element of it

For draft Theorem 7.5 (layerfinite.tex l.243–245) at the lifted marks of cutjoint.tex l.170–173
("The `p`-tower over `F` pulls back to the one over `K`. The lifted marks agree by uniqueness of
compatible systems"). Let `Z` and `Z'` be marks with maximal domain at a finite place `w` of `K`,
of sections `f` and `f'` that agree modulo the closed commutator subgroup `closure ⁅Δ, Δ⁆` of the
geometric fundamental group `Δ`.

* `MarkedPlace.exists_geometric_conj`: two marks with maximal domain that agree on `F` differ by
  an element `δ ∈ Gal(Ω/F)` fixing `K̄`: `δ Z'.W = Z.W` and `Z'.r = Z.r ∘ δ`.
* `MarkedPlace.exists_geometric_conj_of_mod_commutator`: `Z` and `Z'` agree on `F`
  (`PartI.eq_of_mod_commutator_of_openSubgroup`), so they differ by such a `δ`.
* `MarkedPlace.mem_closure_commutator_of_conj`: such a `δ` lies in `closure ⁅Δ, Δ⁆`, since the
  geometric centralizer of an abelian section over `K_w` is trivial (cutjoint.tex l.141–144).
* `PointKummer.reduce_eq_reduce_map`: the reduction at `Z'` is the reduction at `Z` after `δ`.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain _root_.ValuationSubring
open scoped _root_.NumberField Pointwise

namespace PointKummer

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Reduction after a Galois element.** Let `δ ∈ Gal(Ω/F)` map a valuation subring `W'` of `Ω`
into `W`, and let `r' = r ∘ δ` on `W'`. Then the reduction at `r'` of a point `x` over `Ω` is the
reduction at `r` of `δ x`. Used for draft Theorem 7.5 (layerfinite.tex l.243–245), where the
lifted mark of cutjoint.tex l.173 is a mark of the original section after such a `δ`. -/
theorem reduce_eq_reduce_map (J : SAV.AbVar K) {W W' : ValuationSubring (Ω F)} [Algebra K W]
    [IsScalarTower K W (Ω F)] [Algebra K W'] [IsScalarTower K W' (Ω F)] {L : Type} [Field L]
    [Algebra K L] (r : W →ₐ[K] L) (r' : W' →ₐ[K] L) (δ : Gal(Ω F / F))
    (hδ : ∀ z ∈ W', δ z ∈ W) (hr : ∀ (z : Ω F) (hz : z ∈ W'), r' ⟨z, hz⟩ = r ⟨δ z, hδ z hz⟩)
    (x : J.Point (Ω F)) :
    reduce J r' x = reduce J r (J.map (δ.toAlgHom.restrictScalars K) x) := by
  let incl : W →ₐ[K] Ω F := IsScalarTower.toAlgHom K W (Ω F)
  let incl' : W' →ₐ[K] Ω F := IsScalarTower.toAlgHom K W' (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, reduce J r x = J.map r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨e', he', hred'⟩ : ∃ e : J.Point W' ≃+ J.Point (Ω F), (∀ z, e z = J.map incl' z) ∧
      ∀ x, reduce J r' x = J.map r' (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let d : W' →ₐ[K] W :=
    { toFun := fun z ↦ ⟨δ z, hδ z z.2⟩
      map_one' := Subtype.ext (map_one δ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul δ (x : Ω F) y)
      map_zero' := Subtype.ext (map_zero δ)
      map_add' := fun x y ↦ Subtype.ext (map_add δ (x : Ω F) y)
      commutes' := fun k ↦ Subtype.ext <| by
        change δ (incl' (algebraMap K W' k)) = incl (algebraMap K W k)
        rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply K F (Ω F),
          AlgEquiv.commutes] }
  have hd : (δ.toAlgHom.restrictScalars K).comp incl' = incl.comp d := AlgHom.ext fun _ ↦ rfl
  have hrd : r' = r.comp d := AlgHom.ext fun z ↦ hr z z.2
  obtain ⟨z, rfl⟩ := e'.surjective x
  rw [hred', e'.symm_apply_apply, he', ← J.map_comp, hd, J.map_comp, ← he, hred,
    e.symm_apply_apply, ← J.map_comp, ← hrd]

end PointKummer

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}

namespace MarkedPlace

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **Two marks over one point of the curve differ by a geometric element** (N. Bourbaki,
*Commutative Algebra*, Ch. V, §2, no. 2, Thm. 2 and no. 3, Prop. 6; for draft Theorem 7.5,
layerfinite.tex l.243–245, at the lifted marks of cutjoint.tex l.170–173). Let `Z` and `Z'` be
marks with maximal domain at a place `v` of `K`, of any maps `f` and `f'`, that agree on `F`: an
element of `F` lies in `Z.W` exactly when it lies in `Z'.W`, and then `Z.r` and `Z'.r` agree on
it. Then some `δ ∈ Gal(Ω/F)` fixing the constants `K̄` carries `Z'.W` to `Z.W`, with
`Z'.r = Z.r ∘ δ`.

`Gal(Ω/F)` acts transitively on the valuation subrings of `Ω` over `Z.W ∩ F`
(`Standard.exists_smul_eq_of_comap_eq`), and the decomposition group of `Z'.W` on its residue maps
that agree on `F` (`PartI.exists_galois_apply_eq_of_agree`). Both marks are the chosen
embedding on the constants, so `δ` fixes them. -/
theorem exists_geometric_conj {v : SAV.Place K} {f f' : GK K F → Pi1 K F}
    (Z : MarkedPlace φ f v) (Z' : MarkedPlace φ f' v) (hZ : Z.HasMaximalDomain)
    (hZ' : Z'.HasMaximalDomain)
    (hW : ∀ y : F, algebraMap F (Ω F) y ∈ Z.W → algebraMap F (Ω F) y ∈ Z'.W)
    (hW' : ∀ (y : F) (hy : algebraMap F (Ω F) y ∈ Z'.W),
      ∃ hy' : algebraMap F (Ω F) y ∈ Z.W, Z'.r ⟨_, hy⟩ = Z.r ⟨_, hy'⟩) :
    ∃ δ : Gal(Ω F / F), res K F δ = 1 ∧ δ • Z'.W = Z.W ∧
      ∀ (z : Ω F) (hz : z ∈ Z'.W) (hδz : δ z ∈ Z.W), Z'.r ⟨z, hz⟩ = Z.r ⟨δ z, hδz⟩ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- a Galois element `σ` carrying `Z'.W` to `Z.W`
  have hcomap : Z'.W.comap (algebraMap F (Ω F)) = Z.W.comap (algebraMap F (Ω F)) := by
    ext y
    exact ⟨fun hy ↦ (hW' y hy).1, hW y⟩
  obtain ⟨σ, hσ⟩ := Standard.exists_smul_eq_of_comap_eq hcomap
  have hσW (z : Ω F) : σ z ∈ Z.W ↔ z ∈ Z'.W := by
    rw [← hσ, ← AlgEquiv.smul_def]
    exact smul_mem_pointwise_smul_iff
  let s : Z'.W →+* Z.W :=
    { toFun := fun z ↦ ⟨σ z, (hσW z).mpr z.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ (x : Ω F) y)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y ↦ Subtype.ext (map_add σ (x : Ω F) y) }
  let r₁ : Z'.W →+* AlgebraicClosure v.Completion := Z.r.toRingHom.comp s
  have hr₁ (z : Z'.W) (hz : r₁ z ≠ 0) : (z : Ω F)⁻¹ ∈ Z'.W := by
    rw [← hσW, map_inv₀]
    exact hZ (s z) hz
  -- an element `ρ` of the decomposition group of `Z'.W` with `Z'.r = Z.r ∘ σ ∘ ρ`
  obtain ⟨κ, -, hκW, hκr⟩ := PartI.exists_galois_apply_eq_of_agree
    (algebraMap F (Ω F)).fieldRange le_rfl Z'.W r₁ Z'.r.toRingHom hr₁ hZ' (by
      rintro _ ⟨a, rfl⟩ ha
      obtain ⟨ha', he⟩ := hW' a ha
      change Z.r (s ⟨_, ha⟩) = Z'.r ⟨_, ha⟩
      rw [he]
      exact congrArg Z.r (Subtype.ext (σ.commutes a)))
  have hκ : κ ∈ decompositionSubgroup F Z'.W := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← hκW, AlgEquiv.smul_def, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]
  let ρ : decompositionSubgroup F Z'.W := ⟨κ, hκ⟩
  have hδW : (σ * ρ.val) • Z'.W = Z.W := by
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp ρ.2, hσ]
  have hδr (z : Ω F) (hz : z ∈ Z'.W) (hδz : (σ * ρ.val) z ∈ Z.W) :
      Z'.r ⟨z, hz⟩ = Z.r ⟨(σ * ρ.val) z, hδz⟩ :=
    (hκr z hz ((hκW z).mpr hz)).symm
  refine ⟨σ * ρ.val, AlgEquiv.ext fun c ↦ ?_, hδW, hδr⟩
  -- `δ = σ ρ` fixes the constants, on which both marks are the chosen embedding
  obtain ⟨y, rfl⟩ := φ.surjective c
  have hc' : ((φ y : Kbar K F) : Ω F) ∈ Z'.W := by
    rw [← Z'.coe_c]
    exact (Z'.c (φ y)).2
  have hδc : (σ * ρ.val) (φ y : Ω F) ∈ Z.W := by
    rw [← res_apply_coe, ← Z.coe_c]
    exact (Z.c _).2
  have h1 : Z.c (res K F (σ * ρ.val) (φ y)) = ⟨_, hδc⟩ :=
    Subtype.ext (by rw [Z.coe_c, res_apply_coe])
  have h2 : Z'.c (φ y) = ⟨_, hc'⟩ := Subtype.ext (Z'.coe_c _)
  have key : Z.r (Z.c (res K F (σ * ρ.val) (φ y))) = Z.r (Z.c (φ y)) := by
    rw [h1, ← hδr _ hc' hδc, ← h2, Z'.on_constants, Z.on_constants]
  exact (Z.r.toRingHom.comp Z.c.toRingHom).injective key

/-- **Marks of sections that agree modulo `closure ⁅Δ, Δ⁆` differ by a geometric element** (draft
Theorem 7.5, layerfinite.tex l.243–245, at the lifted marks of cutjoint.tex l.170–173). Let `Z` and
`Z'` be marks with maximal domain at a finite place `w` of `K`, of maps `f` and `f'` that agree
modulo `closure ⁅Δ, Δ⁆`. Then some `δ ∈ Gal(Ω/F)` fixing the constants `K̄` carries `Z'.W` to
`Z.W`, with `Z'.r = Z.r ∘ δ`.

The decomposition elements that the marks give at `g ∈ G_{K_w}` represent `f` and `f'` there, so
they agree modulo `closure ⁅Δ, Δ⁆`. Hence the two marks lie over the same point of the curve
(`PartI.eq_of_mod_commutator_of_openSubgroup`, by local Kummer injectivity), and they differ by a
geometric element (`MarkedPlace.exists_geometric_conj`). -/
theorem exists_geometric_conj_of_mod_commutator (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) {f f' : GK K F → Pi1 K F}
    (hf' : ∀ g, f' g * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (Z' : MarkedPlace φ f' (SAV.Place.finite w))
    (hZ : Z.HasMaximalDomain) (hZ' : Z'.HasMaximalDomain) :
    ∃ δ : Gal(Ω F / F), res K F δ = 1 ∧ δ • Z'.W = Z.W ∧
      ∀ (z : Ω F) (hz : z ∈ Z'.W) (hδz : δ z ∈ Z.W), Z'.r ⟨z, hz⟩ = Z.r ⟨δ z, hδz⟩ := by
  have hconst (x : Kbar K F) : Z.r (Z.c x) = Z'.r (Z'.c x) := by
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [Z.on_constants, Z'.on_constants]
  have hV : ∀ g ∈ (⊤ : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion)),
      ∃ (σ : decompositionSubgroup F Z.W) (τ : decompositionSubgroup F Z'.W),
        ((σ.val * τ.val⁻¹ : Gal(Ω F / F)) : Pi1 K F) ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
        (∀ z : Z.W, Z.r (σ • z) = g (Z.r z)) ∧ ∀ z : Z'.W, Z'.r (τ • z) = g (Z'.r z) := by
    intro g _
    obtain ⟨σ, hσ, hσr⟩ := Z.equivariant g
    obtain ⟨τ, hτ, hτr⟩ := Z'.equivariant g
    refine ⟨σ, τ, ?_, hσr, hτr⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ, hτ]
    have h := inv_mem (hf' (φ.autCongr (((SAV.Place.finite w).lift K).res g)))
    rwa [mul_inv_rev, inv_inv] at h
  have hV' : ∀ g ∈ (⊤ : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion)),
      ∃ (σ : decompositionSubgroup F Z'.W) (τ : decompositionSubgroup F Z.W),
        ((σ.val * τ.val⁻¹ : Gal(Ω F / F)) : Pi1 K F) ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
        (∀ z : Z'.W, Z'.r (σ • z) = g (Z'.r z)) ∧ ∀ z : Z.W, Z.r (τ • z) = g (Z.r z) := by
    intro g _
    obtain ⟨σ, hσ, hσr⟩ := Z'.equivariant g
    obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
    refine ⟨σ, τ, ?_, hσr, hτr⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ, hτ]
    exact hf' _
  refine Z.exists_geometric_conj Z' hZ hZ' (fun y hy ↦ ?_) fun y hy ↦ ?_
  · exact (PartI.eq_of_mod_commutator_of_openSubgroup ci hF hg w Z.r Z'.r Z.c Z'.c Z.coe_c
      Z'.coe_c hconst hZ hZ' ⊤ hV y hy).1
  · exact PartI.eq_of_mod_commutator_of_openSubgroup ci hF hg w Z'.r Z.r Z'.c Z.c Z'.coe_c
      Z.coe_c (fun x ↦ (hconst x).symm) hZ' hZ ⊤ hV' y hy

/-- **A geometric element between marks of sections that agree modulo `closure ⁅Δ, Δ⁆` lies in
`closure ⁅Δ, Δ⁆`** (draft Theorem 7.5, layerfinite.tex l.243–245; cutjoint.tex l.141–144: the
geometric centralizer of an abelian section "is zero over … a finite extension of a local field,
by finiteness of rational torsion"). Let `Z` and `Z'` be marks at a finite place `w` of `K`, of a
section `f` and of a map `f'` that agrees with `f` modulo `closure ⁅Δ, Δ⁆`. Let `δ ∈ Gal(Ω/F)`
fix the constants `K̄` and carry `Z'.W` to `Z.W`, with `Z'.r = Z.r ∘ δ`. Then the image of `δ` in
`π₁` lies in `closure ⁅Δ, Δ⁆`.

For `g ∈ G_{K_w}` let `τ` and `τ'` be the decomposition elements of `Z` and `Z'` at `g`. Then
`δ⁻¹ τ δ` and `τ'` lie in the decomposition group of `Z'.W` and act alike through `Z'.r`, so they
differ by an element of the inertia kernel (`MarkedPlace.mem_inertiaKernel_of_residue_smul`). So
`δ⁻¹ f(g) δ = f'(g)`, and `δ` commutes with `f(g)` modulo `closure ⁅Δ, Δ⁆` for every
`g ∈ G_{K_w}`. Hence `δ ∈ closure ⁅Δ, Δ⁆` (`PartI.local_mem_closure_commutator`). -/
theorem mem_closure_commutator_of_conj (hF : IsCurveFunctionField K F)
    {f f' : GK K F → Pi1 K F} (hres : ∀ g, pi1Res K F (f g) = g)
    (hf' : ∀ g, f' g * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (Z' : MarkedPlace φ f' (SAV.Place.finite w))
    {δ : Gal(Ω F / F)} (hδ : res K F δ = 1) (hδW : δ • Z'.W = Z.W)
    (hδr : ∀ (z : Ω F) (hz : z ∈ Z'.W) (hδz : δ z ∈ Z.W), Z'.r ⟨z, hz⟩ = Z.r ⟨δ z, hδz⟩) :
    (δ : Pi1 K F) ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  let N := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have hN : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hδmem (z : Ω F) : δ z ∈ Z.W ↔ z ∈ Z'.W := by
    rw [← hδW, ← AlgEquiv.smul_def]
    exact smul_mem_pointwise_smul_iff
  refine PartI.local_mem_closure_commutator hF f hres φ w ⊤ (MonoidHom.mem_ker.mpr hδ)
    fun g _ ↦ ?_
  obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
  obtain ⟨τ', hτ', hτr'⟩ := Z'.equivariant g
  -- `δ⁻¹ τ δ` lies in the decomposition group of `Z'.W` and acts through `Z'.r` as `g` does
  have hμ : δ⁻¹ * τ.val * δ ∈ decompositionSubgroup F Z'.W := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hδW,
      MulAction.mem_stabilizer_iff.mp τ.2, ← hδW, inv_smul_smul]
  let μ : decompositionSubgroup F Z'.W := ⟨_, hμ⟩
  have hμr (z : Z'.W) : Z'.r (μ • z) = g (Z'.r z) := by
    have h1 : δ ((μ • z : Z'.W) : Ω F) = τ.val (δ z) := by
      change δ ((δ⁻¹ * τ.val * δ) z) = _
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    calc Z'.r (μ • z) = Z.r ⟨δ (μ • z : Z'.W), (hδmem _).mpr (μ • z).2⟩ :=
          hδr _ (μ • z).2 _
      _ = Z.r (τ • ⟨δ z, (hδmem _).mpr z.2⟩) := congrArg Z.r (Subtype.ext h1)
      _ = g (Z.r ⟨δ z, (hδmem _).mpr z.2⟩) := hτr _
      _ = g (Z'.r z) := by rw [hδr z z.2]
  -- so `τ'` and `δ⁻¹ τ δ` agree in `π₁`
  have hν (z : Z'.W) : Z'.r ((τ'⁻¹ * μ) • z) = Z'.r z := by
    apply g.injective
    rw [mul_smul, ← hτr' (τ'⁻¹ • μ • z), smul_inv_smul, hμr]
  have hI := Z'.mem_inertiaKernel_of_residue_smul hF (τ'⁻¹ * μ) hν
  have h1 : (τ'.val : Pi1 K F) = ((δ⁻¹ * τ.val * δ : Gal(Ω F / F)) : Pi1 K F) :=
    QuotientGroup.eq.mpr hI
  rw [hτ', QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hτ] at h1
  have h2 := inv_mem (hN.conj_mem _ (hf' (φ.autCongr (((SAV.Place.finite w).lift K).res g)))
    (δ : Pi1 K F))
  rw [h1] at h2
  convert h2 using 1
  group

end MarkedPlace

end SectionConjecture
