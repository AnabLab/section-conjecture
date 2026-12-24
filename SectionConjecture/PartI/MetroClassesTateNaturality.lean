import SectionConjecture.PartI.MetroClassesTate
import SectionConjecture.Standard.CocycleRepresentatives

/-!
# Naturality of the Tate classes in §5

The comparison between a Tate class and the family of its reductions respects addition
and change of group and coefficients. This gives the two operations in the passage from
global to local classes and then to the norm in `splitglobal.tex` l.166–183.

Locally, the map to the arithmetic quotient is an isomorphism. For any Tate class, take a
cocycle representative and reduce it at each level. The reductions give a unique compatible
system, since changing representatives adds coboundaries. Together with uniqueness in the
other direction (`LocalLevelComparison.existsUnique_isTateClass`, taken as an input), this
gives the additive equivalence `exists_addEquiv_levelEdgeSystem` for Lemma 5.4.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard Foundations.HochschildSerre
open scoped Semidirect

section System

variable {Γ Q : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {R : Type} [CommRing R] [TopologicalSpace R] {g : Γ →ₜ* Q}
  {V : ℕ → Type} [∀ m, AddCommGroup (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, DiscreteTopology (V m)] [∀ m, DistribMulAction Q (V m)] [∀ m, ContinuousSMul Q (V m)]
  {T : TopRep.{0} R Γ} {hT : Continuous fun q : Γ × T ↦ T.ρ q.1 q.2} {M : ℕ → Type}
  [∀ m, AddCommGroup (M m)] {e : ∀ m, V m ≃+ M m} {red : ∀ m, T →+ M m}
  {c : continuousCohomology 1 T} {y : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))}

/-- Adding the representatives adds both the Tate classes and their systems of reductions. -/
theorem IsTateSystemClass.add {d : continuousCohomology 1 T}
    {y' : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))}
    (hc : IsTateSystemClass g hT e red c y) (hd : IsTateSystemClass g hT e red d y') :
    IsTateSystemClass g hT e red (c + d) (y + y') := by
  obtain ⟨z, rfl, hz⟩ := hc
  obtain ⟨z', rfl, hz'⟩ := hd
  refine ⟨z + z', map_add _ _ _, fun m ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hz m
  obtain ⟨w', hw', hwz'⟩ := hz' m
  refine ⟨w + w', ?_, fun σ ↦ ?_⟩
  · rw [Pi.add_apply, map_add, hw, hw', map_add]
  · change e m (w.val σ + w'.val σ) = red m (z.val σ + z'.val σ)
    exact (map_add (e m) _ _).trans ((congrArg₂ (· + ·) (hwz σ) (hwz' σ)).trans
      (map_add (red m) _ _).symm)

/-- If every system comes from a unique class and conversely, the correspondence is
additive. The forward map transports the functional of Lemma 5.4 to local cohomology. -/
theorem IsTateSystemClass.exists_addEquiv
    (S : AddSubgroup (∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))))
    (hc : ∀ c, ∃! y : S, IsTateSystemClass g hT e red c y)
    (hy : ∀ y : S, ∃! c, IsTateSystemClass g hT e red c y) :
    ∃ E : continuousCohomology 1 T ≃+ S,
      ∀ c (y : S), E c = y ↔ IsTateSystemClass g hT e red c y := by
  let E : continuousCohomology 1 T ≃+ S :=
    { toFun := fun c ↦ (hc c).choose
      invFun := fun y ↦ (hy y).choose
      left_inv := fun c ↦ (hy _).choose_eq_iff.mpr (hc c).choose_spec.1
      right_inv := fun y ↦ (hc _).choose_eq_iff.mpr (hy y).choose_spec.1
      map_add' := fun c d ↦ (hc _).choose_eq_iff.mpr
        (IsTateSystemClass.add (hc c).choose_spec.1 (hc d).choose_spec.1) }
  exact ⟨E, fun c _ ↦ (hc c).choose_eq_iff⟩

variable {Γ' Q' : Type} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] {g' : Γ' →ₜ* Q'}
  (a : Γ' →ₜ* Γ) (b : Q' →ₜ* Q) (h : ∀ σ, g (a σ) = b (g' σ))

/-- The coefficient map on the restricted modules for a commuting square of groups. -/
private def resSquare {X : TopRep.{0} R Q} {Y : TopRep.{0} R Q'}
    (h : ∀ σ, g (a σ) = b (g' σ)) (v : TopRep.res (b : Q' →* Q) X ⟶ Y) :
    TopRep.res (a : Γ' →* Γ) (TopRep.res (g : Γ →* Q) X) ⟶ TopRep.res (g' : Γ' →* Q') Y :=
  TopRep.ofHom
    { toContinuousLinearMap := v.hom.toContinuousLinearMap
      isIntertwining' := fun σ ↦ by
        apply ContinuousLinearMap.ext
        intro x
        change v.hom (X.ρ (g (a σ)) x) = Y.ρ (g' σ) (v.hom x)
        rw [h]
        exact congr($(v.hom.isIntertwining' (g' σ)) x) }

private theorem map_resSquare {X : TopRep.{0} R Q} {Y : TopRep.{0} R Q'}
    (v : TopRep.res (b : Q' →* Q) X ⟶ Y) (n : ℕ) (u : continuousCohomology n X) :
    ContinuousCohomology.map a (resSquare a b h v) n
        (ContinuousCohomology.map g (𝟙 _) n u) =
      ContinuousCohomology.map g' (𝟙 _) n (ContinuousCohomology.map b v n u) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    ← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
  have same {φ ψ : Γ' →ₜ* Q} {Z : TopRep.{0} R Γ'}
      {f : TopRep.res (φ : Γ' →* Q) X ⟶ Z} {f' : TopRep.res (ψ : Γ' →* Q) X ⟶ Z}
      (he : φ = ψ) (hf : ∀ x : X, f.hom x = f'.hom x) :
      ContinuousCohomology.map φ f n = ContinuousCohomology.map ψ f' n := by
    subst ψ
    have hff : f = f' := TopRep.hom_ext (DFunLike.ext _ _ hf)
    rw [hff]
  have he : g.comp a = b.comp g' := ContinuousMonoidHom.ext h
  apply ConcreteCategory.congr_hom
  exact same he (fun _ ↦ rfl)

variable {V' : ℕ → Type} [∀ m, AddCommGroup (V' m)] [∀ m, TopologicalSpace (V' m)]
  [∀ m, DiscreteTopology (V' m)] [∀ m, DistribMulAction Q' (V' m)] [∀ m, ContinuousSMul Q' (V' m)]
  {T' : TopRep.{0} R Γ'} {M' : ℕ → Type} [∀ m, AddCommGroup (M' m)]

/-- Restricting the groups along a commuting square and mapping the coefficients
compatibly with reduction preserves the Tate class of a system (draft §5, l.166–183). -/
theorem IsTateSystemClass.map (hy : IsTateSystemClass g hT e red c y)
    (h : ∀ σ, g (a σ) = b (g' σ))
    (hT' : Continuous fun q : Γ' × T' ↦ T'.ρ q.1 q.2)
    (e' : ∀ m, V' m ≃+ M' m) (red' : ∀ m, T' →+ M' m)
    (f : TopRep.res (a : Γ' →* Γ) T ⟶ T')
    (v : ∀ m, TopRep.res (b : Q' →* Q) (ofDiscreteModule ℤ Q (V m)) ⟶
      ofDiscreteModule ℤ Q' (V' m))
    (hv : ∀ m (t : T) (x : V m), e m x = red m t → e' m ((v m).hom x) = red' m (f.hom t)) :
    IsTateSystemClass g' hT' e' red' (ContinuousCohomology.map a f 1 c)
      (fun m ↦ ContinuousCohomology.map b (v m) 1 (y m)) := by
  obtain ⟨z, rfl, hz⟩ := hy
  refine ⟨⟨_, comp_mem_contZ1 a f z⟩, (map_cocycleClass a f hT hT' z).symm, fun m ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hz m
  let F := resSquare a b h (v m)
  refine ⟨⟨_, comp_mem_contZ1 a F w⟩, ?_, fun σ ↦ hv m _ _ (hwz (a σ))⟩
  refine (map_cocycleClass a F (continuous_res_ofDiscreteModule g (V m))
    (continuous_res_ofDiscreteModule g' (V' m)) w).symm.trans ?_
  rw [hw]
  exact map_resSquare a b h (v m) 1 (y m)

/-! ### Compatibility of reductions and independence of the representative -/

variable [LocallyCompactSpace Q]

private theorem map_id_cocycleClass {X Y : TopRep.{0} ℤ Γ} (f : X ⟶ Y)
    (hX : Continuous fun q : Γ × X ↦ X.ρ q.1 q.2)
    (hY : Continuous fun q : Γ × Y ↦ Y.ρ q.1 q.2)
    (w : contZ1 X) (v : contZ1 Y) (hf : ∀ σ, f.hom (w.val σ) = v.val σ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id Γ) f 1 (cocycleClass hX w) =
      cocycleClass hY v := by
  refine (map_cocycleClass (ContinuousMonoidHom.id Γ) f hX hY w).trans ?_
  exact congrArg (cocycleClass hY) (Subtype.ext (funext hf))

/-- For a split surjection to the arithmetic quotient, compatibility of reductions on
coefficients implies compatibility of the corresponding level classes (draft §5, l.166). -/
theorem IsTateSystemClass.coeffMap_eq (hy : IsTateSystemClass g hT e red c y)
    (i : Q →ₜ* Γ) (hi : ∀ x, g (i x) = x) {m n : ℕ}
    (f : ofDiscreteModule ℤ Q (V n) ⟶ ofDiscreteModule ℤ Q (V m))
    (hf : ∀ (t : T) (v : V n), e n v = red n t → e m (f.hom v) = red m t) :
    TauCeti.ContinuousCohomology.coeffMap f 1 (y n) = y m := by
  obtain ⟨z, -, h⟩ := hy
  obtain ⟨w, hw, hw'⟩ := h n
  obtain ⟨v, hv, hv'⟩ := h m
  apply injective_map_of_rightInverse g i hi _ (ofDiscreteModule_isSmoothDiscrete ℤ Q (V m)) 1
  change ContinuousCohomology.map g (𝟙 _) 1
      (ContinuousCohomology.map (ContinuousMonoidHom.id Q) f 1 (y n)) = _
  rw [← CategoryTheory.comp_apply, ContinuousCohomology.map_comp_res,
    CategoryTheory.comp_apply, ← hw, ← hv]
  apply map_id_cocycleClass
  intro σ
  exact (e m).injective ((hf _ _ (hw' σ)).trans (hv' σ).symm)

omit [LocallyCompactSpace Q] in
private theorem exists_system (g : Γ →ₜ* Q) (hT : Continuous fun q : Γ × T ↦ T.ρ q.1 q.2)
    (e : ∀ m, V m ≃+ M m) (red : ∀ m, T →+ M m)
    (i : Q →ₜ* Γ) (hi : ∀ x, g (i x) = x) (hi' : ∀ x, i (g x) = x)
    (hπ : ∀ m, Continuous fun t : T ↦ (e m).symm (red m t))
    (hact : ∀ m (σ : Γ) (t : T), (e m).symm (red m (T.ρ σ t)) = g σ • (e m).symm (red m t))
    (c : continuousCohomology 1 T) : ∃ y, IsTateSystemClass g hT e red c y := by
  obtain ⟨z, rfl⟩ := cocycleClass_surjective hT c
  let w (m : ℕ) : contZ1 (ofDiscreteModule ℤ Q (V m)) :=
    ⟨fun x ↦ (e m).symm (red m (z.val (i x))),
      (hπ m).comp (z.property.1.comp i.continuous), fun x x' ↦ by
        change (e m).symm (red m (z.val (i (x * x')))) =
          (e m).symm (red m (z.val (i x))) + x • (e m).symm (red m (z.val (i x')))
        rw [map_mul, z.property.2, map_add, map_add, hact, hi]⟩
  have ha (m : ℕ) : Continuous fun x : Q × ofDiscreteModule ℤ Q (V m) ↦
      (ofDiscreteModule ℤ Q (V m)).ρ x.1 x.2 := continuous_smul (M := Q) (X := V m)
  refine ⟨fun m ↦ cocycleClass (ha m) (w m), z, rfl, fun m ↦ ?_⟩
  refine ⟨⟨_, comp_mem_contZ1 g (𝟙 _) (w m)⟩,
    (map_cocycleClass g (𝟙 _) (ha m) (continuous_res_ofDiscreteModule g (V m)) (w m)).symm,
    fun σ ↦ ?_⟩
  change e m ((e m).symm (red m (z.val (i (g σ))))) = red m (z.val σ)
  rw [hi', AddEquiv.apply_symm_apply]

private theorem cocycleClass_eq_of_sub {X : TopRep.{0} ℤ Γ}
    (hX : Continuous fun q : Γ × X ↦ X.ρ q.1 q.2)
    (w v : contZ1 X) (t : X) (h : ∀ σ, w.val σ - v.val σ = X.ρ σ t - t) :
    cocycleClass hX w = cocycleClass hX v := by
  have he : w - v = ⟨_, coboundary_mem_contZ1 hX t⟩ := Subtype.ext (funext h)
  rw [← sub_eq_zero, ← map_sub, he]
  exact cocycleClass_coboundary hX t

private theorem system_unique (i : Q →ₜ* Γ) (hi : ∀ x, g (i x) = x)
    (hact : ∀ m (σ : Γ) (t : T), (e m).symm (red m (T.ρ σ t)) = g σ • (e m).symm (red m t))
    {y' : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))}
    (hy : IsTateSystemClass g hT e red c y) (hy' : IsTateSystemClass g hT e red c y') :
    y = y' := by
  obtain ⟨z, rfl, hz⟩ := hy
  obtain ⟨z', hz', hw'⟩ := hy'
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hT (z - z') (by rw [map_sub, hz', sub_self])
  funext m
  obtain ⟨w, hw, hwz⟩ := hz m
  obtain ⟨v, hv, hvz⟩ := hw' m
  apply injective_map_of_rightInverse g i hi _ (ofDiscreteModule_isSmoothDiscrete ℤ Q (V m)) 1
  rw [← hw, ← hv]
  refine cocycleClass_eq_of_sub (continuous_res_ofDiscreteModule g (V m))
    w v ((e m).symm (red m t)) (fun σ ↦ ?_)
  have hx : z.val σ - z'.val σ = T.ρ σ t - t := ht σ
  have he := congrArg (fun x ↦ (e m).symm (red m x)) hx
  simp only [map_sub, hact] at he
  exact (congrArg₂ (· - ·) ((e m).eq_symm_apply.mpr (hwz σ))
    ((e m).eq_symm_apply.mpr (hvz σ))).trans he

end System

/-! ### The local additive equivalence -/

section LocalSystem

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [T2Space (Field.absoluteGaloisGroup k)]
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ}
  {H : Subgroup (Gamma ρ)} [Finite (Gamma ρ ⧸ H)]
  {hρ : Continuous ρ} {hχ : Continuous χ} {hH : IsOpen (H : Set (Gamma ρ))}
  {A : SAV.AbVar k}
  {e : ∀ m, (levelEdgeCoeffs p s χ H m hρ hχ hH).V ≃+
    TateModuleLevel p (A.Point (AlgebraicClosure k)) m}

/-- A local Tate class determines a compatible system if the geometric comparison
intertwines the transition maps, as in `LocalLevelComparison.castC` and `castZ`. -/
theorem IsTateSystemClass.mem_levelEdgeSystem
    {c : continuousCohomology 1 (tateRep A k p)}
    {y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m}
    (hy : IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
      (fun m ↦ TateModule.proj m) c y)
    (hcast : ∀ {m n : ℕ} (h : m ≤ n) (v : (levelEdgeCoeffs p s χ H n hρ hχ hH).V),
      (e m ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u v) : A.Point (AlgebraicClosure k)) =
        p ^ (n - m) • (e n v : A.Point (AlgebraicClosure k))) :
    y ∈ levelEdgeSystem p s χ H hρ hχ hH := by
  intro m n h
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  refine hy.coeffMap_eq ψ (fun x ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply x)
    (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ H hρ hχ hH h).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsCast p s χ H hρ hχ hH h).u_smul g v) ?_
  intro t v hv
  apply Subtype.ext
  refine (hcast h v).trans ?_
  rw [hv]
  exact (TateModule.coe_proj_eq_pow_sub_nsmul t h).symm

private theorem localProj_smul
    (hg : ∀ (m : ℕ) (x : OuterPullback ρ) (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V),
      e m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
        TateModule.levelMap (A.map (OuterPullback.proj ρ x).toAlgHom) m (e m v))
    (m : ℕ) (σ : Field.absoluteGaloisGroup k) (t : tateRep A k p) :
    (e m).symm (TateModule.proj m ((tateRep A k p).ρ σ t)) =
      toQuotientGeomKernel ρ σ • (e m).symm (TateModule.proj m t) := by
  obtain ⟨x, rfl⟩ := OuterPullback.proj_surjective ρ σ
  have hx : toQuotientGeomKernel ρ (OuterPullback.proj ρ x) = QuotientGroup.mk x :=
    (quotientGeomKernelEquiv ρ).symm_apply_apply (QuotientGroup.mk x)
  apply (e m).injective
  rw [hx, hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

/-- For either of the local comparisons in §5 the correspondence is an additive
equivalence as soon as every system comes from a unique class. -/
theorem exists_addEquiv_levelEdgeSystem
    (hg : ∀ (m : ℕ) (x : OuterPullback ρ) (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V),
      e m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
        TateModule.levelMap (A.map (OuterPullback.proj ρ x).toAlgHom) m (e m v))
    (hcast : ∀ {m n : ℕ} (h : m ≤ n) (v : (levelEdgeCoeffs p s χ H n hρ hχ hH).V),
      (e m ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u v) : A.Point (AlgebraicClosure k)) =
        p ^ (n - m) • (e n v : A.Point (AlgebraicClosure k)))
    (hy : ∀ y : levelEdgeSystem p s χ H hρ hχ hH, ∃! c,
      IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
        (fun m ↦ TateModule.proj m) c y) :
    ∃ E : continuousCohomology 1 (tateRep A k p) ≃+ levelEdgeSystem p s χ H hρ hχ hH,
      ∀ c (y : levelEdgeSystem p s χ H hρ hχ hH), E c = y ↔
        IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
          (fun m ↦ TateModule.proj m) c y := by
  refine IsTateSystemClass.exists_addEquiv _ (fun c ↦ ?_) hy
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hc (m : ℕ) : Continuous fun t : tateRep A k p ↦ (e m).symm (TateModule.proj m t) :=
    ((TateModule.isLocallyConstant_proj m).comp (e m).symm).continuous
  have hψ (x) : toQuotientGeomKernel ρ (ψ x) = x :=
    (quotientGeomKernelEquiv ρ).symm_apply_apply x
  have hφ (x) : ψ (toQuotientGeomKernel ρ x) = x :=
    (quotientGeomKernelEquiv ρ).apply_symm_apply x
  obtain ⟨y, hyc⟩ := exists_system (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
    (fun m ↦ TateModule.proj m) ψ hψ hφ hc (localProj_smul hg) c
  exact ⟨⟨y, hyc.mem_levelEdgeSystem hcast⟩, hyc, fun _ hy' ↦
    Subtype.ext (system_unique ψ hψ (localProj_smul hg) hy' hyc)⟩

end LocalSystem

end SectionConjecture
