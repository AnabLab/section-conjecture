import SectionConjecture.PartI.Separation
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Standard.GeometricCommutant
import SectionConjecture.Standard.TateLogarithms
import SectionConjecture.PartI.SplitTate
import SectionConjecture.AbelianVarieties.Subvariety.Relative

/-!
# Galois conjugates of transported Tate modules

Let `C` be an abelian subvariety of positive dimension of a conjugate `J^σ` of an abelian variety
`J` over a field `E` of characteristic zero, and move `p^c T_p C` to the Tate module of `J` over
`Ē` through an isomorphism `Ē ≅ Ω`. Its conjugates under `Gal(Ē/E)` are finitely many, nonzero and
closed (`tateSubmodule_transport`, layerfinite.tex l.59–63).

* Finiteness: by Poincaré reducibility the points of `C` are the image of an endomorphism
  (`exists_points_eq_range`), and an endomorphism has finitely many Galois conjugates
  (`Standard.EndomorphismOrbit.finite_orbit`).
* Nonzero: `T_p C` has rank `2 dim C > 0` (`tateSubmodule_ne_bot`), and the Tate module has no
  `p`-power torsion (`eq_zero_of_pow_nsmul_eq_zero`).
* Closed: the Tate module of a subgroup is closed (`isClosed_range_mapLinearMap_subtype`), and the
  Tate module is compact.
-/

open TauCeti

namespace SectionConjecture.PartI.TransportTate

noncomputable section

section Tate

variable {p : ℕ} [Fact p.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- A point of the Tate module lies in the Tate module of a subgroup `S` exactly when each of its
levels lies in `S`. -/
theorem mem_range_mapLinearMap_subtype (S : AddSubgroup M) (t : TateModule p M) :
    t ∈ LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype) ↔
      ∀ n, (TateModule.proj n t : M) ∈ S := by
  constructor
  · rintro ⟨t', rfl⟩ n
    exact (TateModule.proj n t').1.2
  · intro h
    refine ⟨TateModule.mk (fun n ↦ ⟨⟨_, h n⟩, ?_⟩) fun n ↦ ?_, ?_⟩
    · apply AddSubgroup.torsionBy.nsmul_iff.mpr
      exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n t).2)
    · apply Subtype.ext
      apply Subtype.ext
      change p • ((TateModule.proj (n + 1) t : M)) = TateModule.proj n t
      exact congrArg Subtype.val (TateModule.proj_succ t n)
    · ext n
      rfl

/-- The Tate module of a subgroup is closed: it is cut out by conditions on the levels, and the
projections to the levels are locally constant. -/
theorem isClosed_range_mapLinearMap_subtype (S : AddSubgroup M) :
    IsClosed (LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype) :
      Set (TateModule p M)) := by
  have h : (LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype) :
      Set (TateModule p M)) =
      ⋂ n, TateModule.proj n ⁻¹' {x : TateModuleLevel p M n | (x : M) ∈ S} := by
    ext t
    simp only [SetLike.mem_coe, mem_range_mapLinearMap_subtype, Set.mem_iInter,
      Set.mem_preimage, Set.mem_ofPred_eq]
  rw [h]
  refine isClosed_iInter fun n ↦ ?_
  have ho := TateModule.isLocallyConstant_proj (p := p) (A := M) n
    {x : TateModuleLevel p M n | (x : M) ∈ S}ᶜ
  rw [Set.preimage_compl] at ho
  exact isOpen_compl_iff.mp ho

/-- The Tate module of the preimage of a subgroup is the preimage of its Tate module. -/
theorem comap_range_mapLinearMap_subtype (φ : M →+ N) (S : AddSubgroup N) :
    (LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype)).comap
        (TateModule.mapLinearMap φ) =
      LinearMap.range (TateModule.mapLinearMap (p := p) (S.comap φ).subtype) := by
  ext t
  rw [Submodule.mem_comap, mem_range_mapLinearMap_subtype, mem_range_mapLinearMap_subtype]
  rfl

/-- The image of the Tate module of a subgroup under an isomorphism is the Tate module of the
image of the subgroup. -/
theorem map_range_mapLinearMap_subtype (φ : M →+ N) (ψ : N →+ M) (hψφ : ∀ x, ψ (φ x) = x)
    (hφψ : ∀ y, φ (ψ y) = y) (S : AddSubgroup M) :
    (LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype)).map
        (TateModule.mapLinearMap φ) =
      LinearMap.range (TateModule.mapLinearMap (p := p) (S.map φ).subtype) := by
  ext t
  rw [mem_range_mapLinearMap_subtype]
  constructor
  · rintro ⟨u, hu, rfl⟩ n
    rw [SetLike.mem_coe, mem_range_mapLinearMap_subtype] at hu
    exact ⟨_, hu n, rfl⟩
  · intro h
    refine ⟨TateModule.mapLinearMap ψ t, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_range_mapLinearMap_subtype]
      intro n
      obtain ⟨x, hx, he⟩ := h n
      change ψ (TateModule.proj n t : N) ∈ S
      rw [← he, hψφ]
      exact hx
    · ext n
      exact hφψ _

/-- A homomorphism that is injective on points is injective on Tate modules. -/
theorem mapLinearMap_injective {φ : M →+ N} (hφ : Function.Injective φ) :
    Function.Injective (TateModule.mapLinearMap (p := p) φ) := by
  intro t u h
  ext n
  exact hφ (congrArg (fun v ↦ (TateModule.proj n v : N)) h)

omit [Fact p.Prime] in
/-- The image of a closed submodule of a compact module under a continuous linear map to a
Hausdorff module is closed. -/
theorem isClosed_map_of_isClosed {R T T' : Type} [Semiring R] [AddCommMonoid T] [Module R T]
    [AddCommMonoid T'] [Module R T'] [TopologicalSpace T] [CompactSpace T] [TopologicalSpace T']
    [T2Space T'] {W : Submodule R T} (hW : IsClosed (W : Set T)) (f : T →ₗ[R] T')
    (hf : Continuous f) : IsClosed (W.map f : Set T') := by
  rw [Submodule.map_coe]
  exact (hW.isCompact.image hf).isClosed

open SAV AV in
/-- The Tate module of an abelian subvariety of positive dimension is nonzero: it contains the
Tate module of `C.variety`, which has rank `2 dim C > 0` (`SAV.AbVar.finrank_tateModule`). -/
theorem tateSubmodule_ne_bot {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
    (C : Subvariety G) (hC : 0 < C.dim) : C.tateSubmodule p ≠ ⊥ := by
  have hd : 0 < C.variety.dimNat := by
    have h : (C.variety.dimNat : WithBot ℕ∞) = C.dim := by
      rw [Standard.TateRank.dimNat_eq, ← C.variety_dim]
      exact (LogBound.Vertical.model_dimension C.variety).symm
    rw [← h] at hC
    exact_mod_cast hC
  have hr := SAV.AbVar.finrank_tateModule C.variety k p
  have : Nontrivial (TateModule p (C.variety.Point k)) :=
    Module.nontrivial_of_finrank_pos (R := ℤ_[p]) (by omega)
  obtain ⟨t, ht⟩ := exists_ne (0 : TateModule p (C.variety.Point k))
  intro hbot
  apply ht
  apply mapLinearMap_injective (p := p) (C.embed_injective (K := k))
  rw [map_zero]
  have hmem : TateModule.mapLinearMap (p := p) (C.embed (K := k)) t ∈ C.tateSubmodule p := by
    rw [AV.Subvariety.tateSubmodule, mem_range_mapLinearMap_subtype]
    intro n
    exact (C.mem_points _).mpr ((C.range_embed _).mp ⟨_, rfl⟩)
  rw [hbot] at hmem
  exact (Submodule.mem_bot _).mp hmem

omit [Fact p.Prime] in
/-- The Tate module has no `p`-power torsion: a point killed by `p ^ c` has all levels zero, since
each level is `p ^ c` times the next `c`-th one. -/
theorem eq_zero_of_pow_nsmul_eq_zero {t : TateModule p M} {c : ℕ} (h : p ^ c • t = 0) :
    t = 0 := by
  ext n
  have h1 := TateModule.coe_proj_eq_pow_nsmul t n c
  have h2 : TateModule.proj (n + c) (p ^ c • t) = 0 := by rw [h, map_zero]
  rw [map_nsmul] at h2
  have h3 := congrArg Subtype.val h2
  simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] at h3
  rw [h3] at h1
  rw [h1, map_zero]
  rfl

open SAV in
/-- The levels of the Tate module of an abelian variety over an algebraically closed field of
characteristic zero are finite. -/
theorem finite_tateModuleLevel {E : Type} [Field E] [CharZero E] (A : AbVar E) (Ω : Type)
    [Field Ω] [Algebra E Ω] [IsAlgClosed Ω] (n : ℕ) :
    Finite (TateModuleLevel p (A.Point Ω) n) :=
  Nat.finite_of_card_ne_zero (by
    rw [Standard.card_tateModuleLevel_eq A Ω p n]
    exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

end Tate

/-- An algebra map from the algebraic closure of `E` to an algebraic extension of `E` is bijective:
its target is integral over the algebraically closed field `Ē`. -/
theorem bijective_of_isAlgebraic {E L : Type} [Field E] [Field L] [Algebra E L]
    [Algebra.IsAlgebraic E L] (κ : AlgebraicClosure E →ₐ[E] L) : Function.Bijective κ := by
  let _ : Algebra (AlgebraicClosure E) L := κ.toRingHom.toAlgebra
  have : IsScalarTower E (AlgebraicClosure E) L :=
    IsScalarTower.of_algebraMap_eq fun e ↦ (κ.commutes e).symm
  exact IsAlgClosed.ringHom_bijective_of_isIntegral κ.toRingHom fun y ↦
    (Algebra.IsIntegral.isIntegral (R := E) y).tower_top

section Transport

open SAV AV CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open LogBound.Vertical (model model_abVar points base)
open scoped MonObj

variable {k E Ω : Type} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]

/-- The projection `J^σ → J`, as a Cartesian arrow over `Spec σ`. -/
def conjCart (J : AbVar E) (σ : E →ₐ[k] Ω) :
    AGp.Cart (Sp.map σ.toRingHom) (model (J.conj σ)) (model J) where
  alg := ⟨Limits.pullback.fst J.sch.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)),
    IsPullback.of_hasPullback _ _⟩
  additive := by
    intro R _ s t e x y
    subst e
    apply AGp.pt.ext
    apply Scheme.pt.ext
    let u := Spec.map (CommRingCat.ofHom σ.toRingHom)
    -- Elaborated on its own: against the goal, the unification times out.
    have h := congrArg Over.Hom.left (map_mul (TauCeti.GroupScheme.baseChangePointMulEquiv
      u (Grp.mk J.sch) (Over.mk s.hom))
      (Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property))
      (Over.homMk y.val.hom (congrArg Scheme.pt.hom y.property)))
    exact h

/-- The structure map of the Cartesian arrow `conjCart` is the first projection. -/
theorem conjCart_alg_hom (J : AbVar E) (σ : E →ₐ[k] Ω) :
    (conjCart J σ).alg.hom =
      Limits.pullback.fst J.sch.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) := rfl

/-- The identification of the points of a conjugate is composition with the first projection. -/
theorem conjTwistEquiv_left (J : AbVar E) (σ : E →ₐ[k] Ω) (x : (J.conj σ).Point Ω) :
    (Additive.toMul (conjTwistEquiv σ Ω J x)).left = (Additive.toMul x).left ≫
      Limits.pullback.fst J.sch.hom (Spec.map (CommRingCat.ofHom σ.toRingHom)) :=
  letI := conjAlgebra σ
  haveI h1 : IsScalarTower E Ω (Twist σ Ω) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  @baseChangePointEquiv_left Ω _ E _ (conjAlgebra σ) J (Twist σ Ω) _ (twistAlgebra σ Ω) _ h1 x

variable [IsAlgClosed Ω]

/-- An endomorphism of `J^σ(Ω)` given by a morphism of schemes is, transported to `J(Ē)` through
`χ : Ē ≅ Ω`, the action of an endomorphism of the base change of the model of `J` to `Ē`. -/
theorem exists_geometricEnd_conj (J : AbVar E) (σ : E →ₐ[k] Ω)
    (χ : AlgebraicClosure E →ₐ[E] Twist σ Ω) (hχ : Function.Bijective χ)
    {f : (J.conj σ).Point Ω →+ (J.conj σ).Point Ω} (hf : Represented f) :
    ∃ F : ((model J).baseChange (Sp.map (algebraMap E (AlgebraicClosure E)))).End,
      ∀ x, (conjTwistEquiv σ Ω J).symm (J.map χ (Standard.geometricEnd J
          ((model J).cart (Sp.map (algebraMap E (AlgebraicClosure E)))) F x)) =
        f ((conjTwistEquiv σ Ω J).symm (J.map χ x)) := by
  obtain ⟨φ, hφ⟩ := hf
  have : IsMonHom φ := Standard.IsogenyFactor.isMonHom_of_points hφ
  obtain ⟨F₀, hF₀⟩ := Standard.IsogenyFactor.exists_agpHom φ
  have hpt := Standard.IsogenyFactor.pt_points hφ hF₀
  let χr : AlgebraicClosure E →+* Ω := χ.toRingHom
  let χe : AlgebraicClosure E ≃+* Ω := RingEquiv.ofBijective χr hχ
  let χinv : Ω →+* AlgebraicClosure E := χe.symm.toRingHom
  have he : Sp.map χinv ≫ Sp.map σ.toRingHom = Sp.map (algebraMap E (AlgebraicClosure E)) := by
    rw [← Sp.map_comp]
    congr 1
    ext e
    apply χe.injective
    change χe (χe.symm (σ e)) = χ (algebraMap E (AlgebraicClosure E) e)
    rw [RingEquiv.apply_symm_apply, χ.commutes]
    rfl
  let aE := (model J).cart (Sp.map (algebraMap E (AlgebraicClosure E)))
  obtain ⟨c, hc⟩ := aE.exists_factor (conjCart J σ) he
  have hcomp : c.alg.hom ≫ (conjCart J σ).alg.hom = aE.alg.hom := by
    rw [← hc]
    rfl
  have hct : (Sp.map χinv).pt (Sp.pt (RingHom.id (AlgebraicClosure E))) = Sp.pt χinv := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have hs : (Sp.pt χinv).map χr = base Ω Ω := by
    rw [Sp.pt_map]
    congr 1
    ext z
    exact χe.apply_symm_apply z
  have hpts (y : ((model J).baseChange (Sp.map (algebraMap E (AlgebraicClosure E)))).ratPt) :
      points (J.conj σ) Ω ((conjTwistEquiv σ Ω J).symm
          (J.map χ (Standard.geometricPointEquiv J aE y))) =
        (model (J.conj σ)).map χr hs (c.pt hct y) := by
    have h0 : (Sp.map (algebraMap E (AlgebraicClosure E))).pt
        (Sp.pt (RingHom.id (AlgebraicClosure E))) = base E (AlgebraicClosure E) := by
      rw [Sp.map_pt, Sp.toRingHom_pt]
      rfl
    have hw : (Additive.toMul (Standard.geometricPointEquiv J aE y)).left =
        y.val.hom ≫ aE.alg.hom := by
      change (points J _ ((points J _).symm (aE.pt h0 y))).val.hom = _
      rw [AddEquiv.apply_symm_apply]
      rfl
    apply AGp.pt.ext
    apply Scheme.pt.ext
    apply (conjCart J σ).alg.pb.hom_ext
    · have h1 := conjTwistEquiv_left J σ ((conjTwistEquiv σ Ω J).symm
        (J.map χ (Standard.geometricPointEquiv J aE y)))
      rw [AddEquiv.apply_symm_apply] at h1
      refine h1.symm.trans ?_
      change (specMap χ).left ≫ (Additive.toMul (Standard.geometricPointEquiv J aE y)).left =
        (Sp.map χr ≫ y.val.hom ≫ c.alg.hom) ≫ (conjCart J σ).alg.hom
      rw [hw, Category.assoc, Category.assoc, hcomp]
      rfl
    · exact (congrArg Scheme.pt.hom (AGp.pt.property _)).trans
        (congrArg Scheme.pt.hom (AGp.pt.property _)).symm
  refine ⟨c.liftMap c F₀, fun x ↦ ?_⟩
  apply (points (J.conj σ) Ω).injective
  obtain ⟨y, rfl⟩ := (Standard.geometricPointEquiv J aE).surjective x
  rw [← hpt, hpts]
  change points (J.conj σ) Ω ((conjTwistEquiv σ Ω J).symm (J.map χ
    (Standard.geometricPointEquiv J aE ((c.liftMap c F₀).pt _
      ((Standard.geometricPointEquiv J aE).symm (Standard.geometricPointEquiv J aE y)))))) = _
  rw [AddEquiv.symm_apply_apply, hpts, (c.comm_liftMap c F₀).pt, AGp.Hom.naturality]

/-- The points of an abelian subvariety over an algebraically closed field of characteristic zero
are the image of an endomorphism of the ambient abelian variety: by Poincaré reducibility there is
an endomorphism `f` with image in the subvariety which is multiplication by some `N > 0` on it,
and the points of the subvariety are divisible. -/
theorem exists_points_eq_range [CharZero Ω] {G : AbVar Ω} (C : Subvariety G) :
    ∃ f : G.Point Ω →+ G.Point Ω, Represented f ∧ C.points = f.range := by
  obtain ⟨f, N, hf, hN, hfC, hfN⟩ := Phase2.exists_subvariety_idempotent C
  refine ⟨f, hf, le_antisymm (fun y hy ↦ ?_) ?_⟩
  · obtain ⟨z, rfl⟩ := (C.range_embed y).mpr ((C.mem_points y).mp hy)
    obtain ⟨w, hw⟩ := PowAPI.surj C.variety Ω hN z
    refine ⟨C.embed w, ?_⟩
    rw [hfN _ ((C.mem_points _).mpr ((C.range_embed _).mp ⟨w, rfl⟩)), ← map_nsmul]
    exact congrArg C.embed hw
  · rintro _ ⟨y, rfl⟩
    exact hfC y

/-- Transported to the geometric points of `J`, an abelian subvariety of a conjugate `J^σ` has
only finitely many Galois conjugates. -/
theorem finite_range_map_comap_points [CharZero E] [CharZero Ω] (J : AbVar E)
    (σ : E →ₐ[k] Ω) (χ : AlgebraicClosure E →ₐ[E] Twist σ Ω) (hχ : Function.Bijective χ)
    (C : Subvariety (J.conj σ)) :
    (Set.range fun τ : Gal(AlgebraicClosure E / E) ↦
      (C.points.comap ((conjTwistEquiv σ Ω J).symm.toAddMonoidHom.comp (J.map χ))).map
        (J.map τ.toAlgHom)).Finite := by
  obtain ⟨f, hf, hC⟩ := exists_points_eq_range C
  obtain ⟨F, hF⟩ := exists_geometricEnd_conj J σ χ hχ hf
  let aE := (model J).cart (Sp.map (algebraMap E (AlgebraicClosure E)))
  let t := Standard.galoisTwist (A := J) aE
  have ht (τ : Gal(AlgebraicClosure E / E)) : (t τ).alg.hom ≫ aE.alg.hom = aE.alg.hom :=
    aE.twist_alg_hom _ _
  have hfin := Standard.EndomorphismOrbit.finite_orbit aE t ht (model_abVar J) F
  refine (hfin.image fun F' ↦ AddMonoidHom.range (Standard.geometricEnd J aE F')).subset ?_
  rintro _ ⟨τ, rfl⟩
  refine ⟨_, ⟨τ, rfl⟩, ?_⟩
  have hgal := Standard.geometricEnd_galois J aE τ ((t τ).comm_liftMap (t τ) F)
  have hτ (x : J.Point (AlgebraicClosure E)) : J.map τ.toAlgHom (J.map τ⁻¹.toAlgHom x) = x := by
    rw [← J.map_comp]
    convert J.map_id x
    ext y
    exact τ.apply_symm_apply y
  let χe : AlgebraicClosure E ≃ₐ[E] Twist σ Ω := AlgEquiv.ofBijective χ hχ
  have hΨ (y : (J.conj σ).Point Ω) : ∃ x, (conjTwistEquiv σ Ω J).symm (J.map χ x) = y := by
    refine ⟨J.map χe.symm.toAlgHom (conjTwistEquiv σ Ω J y), ?_⟩
    rw [← J.map_comp]
    rw [show χ.comp χe.symm.toAlgHom = AlgHom.id E (Twist σ Ω) from
      AlgHom.ext fun z ↦ χe.apply_symm_apply z, J.map_id, AddEquiv.symm_apply_apply]
  have hΨi : Function.Injective fun x ↦ (conjTwistEquiv σ Ω J).symm (J.map χ x) := by
    intro x y h
    have h' := congrArg (fun z ↦ J.map χe.symm.toAlgHom (conjTwistEquiv σ Ω J z)) h
    simp only [AddEquiv.apply_symm_apply, ← J.map_comp] at h'
    rwa [show χe.symm.toAlgHom.comp χ = AlgHom.id E (AlgebraicClosure E) from
      AlgHom.ext fun z ↦ χe.symm_apply_apply z, J.map_id, J.map_id] at h'
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Standard.geometricEnd J aE F (J.map τ⁻¹.toAlgHom w), ?_, ?_⟩
    · change (conjTwistEquiv σ Ω J).symm (J.map χ _) ∈ C.points
      rw [hF, hC]
      exact ⟨_, rfl⟩
    · rw [← hgal, hτ]
      rfl
  · rintro ⟨u, hu, rfl⟩
    change (conjTwistEquiv σ Ω J).symm (J.map χ u) ∈ C.points at hu
    rw [hC] at hu
    obtain ⟨v, hv⟩ := hu
    obtain ⟨v', rfl⟩ := hΨ v
    rw [← hF] at hv
    refine ⟨J.map τ.toAlgHom v', ?_⟩
    change Standard.geometricEnd J aE _ _ = _
    rw [hgal, hΨi hv]

/-- **The conjugates of a transported Tate module** (layerfinite.tex l.59–63). Let `C` be an
abelian subvariety of positive dimension of the conjugate `J^σ` over `Ω`, and let `W` be the
submodule `p^c T_p C` moved to the Tate module of `J` over `Ē` through `χ : Ē ≅ Ω`. Its conjugates
under `Gal(Ē/E)` are finitely many, and each is nonzero and closed. -/
theorem tateSubmodule_transport [CharZero E] [CharZero Ω] (J : AbVar E)
    (σ : E →ₐ[k] Ω) (χ : AlgebraicClosure E →ₐ[E] Twist σ Ω) (hχ : Function.Bijective χ)
    (C : Subvariety (J.conj σ)) (hC : 0 < C.dim) (p : ℕ) [Fact p.Prime] (c : ℕ)
    (W : Submodule ℤ_[p] (TateModule p (J.Point (AlgebraicClosure E))))
    (hW : W = ((C.tateSubmodule p).comap (TateModule.mapLinearMap
      ((conjTwistEquiv σ Ω J).symm.toAddMonoidHom.comp (J.map χ)))).map
        ((p ^ c) • LinearMap.id)) :
    (Set.range fun τ ↦ W.map (Standard.integralTateRep J p τ)).Finite ∧
      ∀ τ, W.map (Standard.integralTateRep J p τ) ≠ ⊥ ∧
        IsClosed ((W.map (Standard.integralTateRep J p τ) : Submodule ℤ_[p] _) :
          Set (TateModule p (J.Point (AlgebraicClosure E)))) := by
  subst hW
  let Ψ₀ : J.Point (AlgebraicClosure E) →+ (J.conj σ).Point Ω :=
    (conjTwistEquiv σ Ω J).symm.toAddMonoidHom.comp (J.map χ)
  let χe : AlgebraicClosure E ≃ₐ[E] Twist σ Ω := AlgEquiv.ofBijective χ hχ
  let ψ₀ : (J.conj σ).Point Ω →+ J.Point (AlgebraicClosure E) :=
    (J.map χe.symm.toAlgHom).comp (conjTwistEquiv σ Ω J).toAddMonoidHom
  have hψΨ (x : J.Point (AlgebraicClosure E)) : ψ₀ (Ψ₀ x) = x := by
    change J.map χe.symm.toAlgHom (conjTwistEquiv σ Ω J ((conjTwistEquiv σ Ω J).symm
      (J.map χ x))) = x
    rw [AddEquiv.apply_symm_apply, ← J.map_comp]
    convert J.map_id x
    ext y
    exact χe.symm_apply_apply y
  have hΨψ (y : (J.conj σ).Point Ω) : Ψ₀ (ψ₀ y) = y := by
    change (conjTwistEquiv σ Ω J).symm (J.map χ (J.map χe.symm.toAlgHom
      (conjTwistEquiv σ Ω J y))) = y
    rw [← J.map_comp]
    rw [show χ.comp χe.symm.toAlgHom = AlgHom.id E (Twist σ Ω) from
      AlgHom.ext fun z ↦ χe.apply_symm_apply z, J.map_id, AddEquiv.symm_apply_apply]
  have hτ (τ : Gal(AlgebraicClosure E / E)) (x : J.Point (AlgebraicClosure E)) :
      J.map τ⁻¹.toAlgHom (J.map τ.toAlgHom x) = x := by
    rw [← J.map_comp]
    convert J.map_id x
    ext y
    exact τ.symm_apply_apply y
  have hτ' (τ : Gal(AlgebraicClosure E / E)) (x : J.Point (AlgebraicClosure E)) :
      J.map τ.toAlgHom (J.map τ⁻¹.toAlgHom x) = x := by
    rw [← J.map_comp]
    convert J.map_id x
    ext y
    exact τ.apply_symm_apply y
  set S := C.points.comap Ψ₀
  have hW0 : (C.tateSubmodule p).comap (TateModule.mapLinearMap Ψ₀) =
      LinearMap.range (TateModule.mapLinearMap (p := p) S.subtype) :=
    comap_range_mapLinearMap_subtype Ψ₀ C.points
  set D : TateModule p (J.Point (AlgebraicClosure E)) →ₗ[ℤ_[p]]
    TateModule p (J.Point (AlgebraicClosure E)) := (p ^ c) • LinearMap.id with hD
  have hkey (τ : Gal(AlgebraicClosure E / E)) :
      (((C.tateSubmodule p).comap (TateModule.mapLinearMap Ψ₀)).map D).map
          (Standard.integralTateRep J p τ) =
        (LinearMap.range (TateModule.mapLinearMap (p := p)
          (S.map (J.map τ.toAlgHom)).subtype)).map D := by
    have hc : (Standard.integralTateRep J p τ).comp D =
        D.comp (Standard.integralTateRep J p τ) := by
      rw [hD, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [← Submodule.map_comp, hc, Submodule.map_comp, hW0]
    congr 1
    exact map_range_mapLinearMap_subtype _ _ (hτ τ) (hτ' τ) S
  refine ⟨?_, fun τ ↦ ⟨?_, ?_⟩⟩
  · refine ((finite_range_map_comap_points J σ χ hχ C).image fun S' ↦
      (LinearMap.range (TateModule.mapLinearMap (p := p) S'.subtype)).map D).subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨_, ⟨τ, rfl⟩, (hkey τ).symm⟩
  · obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (tateSubmodule_ne_bot (p := p) C hC)
    have hW0ne : (C.tateSubmodule p).comap (TateModule.mapLinearMap Ψ₀) ≠ ⊥ := by
      intro h
      have hs' : TateModule.mapLinearMap (p := p) Ψ₀ (TateModule.mapLinearMap ψ₀ s) = s := by
        ext n
        exact hΨψ _
      have hm : TateModule.mapLinearMap (p := p) ψ₀ s ∈
          (C.tateSubmodule p).comap (TateModule.mapLinearMap Ψ₀) := by
        rw [Submodule.mem_comap, hs']
        exact hs
      rw [h, Submodule.mem_bot] at hm
      apply hs0
      rw [← hs', hm, map_zero]
    have hDinj : Function.Injective D := by
      intro x y hxy
      have hxy' : p ^ c • x = p ^ c • y := hxy
      rw [← sub_eq_zero]
      apply eq_zero_of_pow_nsmul_eq_zero (c := c)
      rw [smul_sub, hxy', sub_self]
    have hρinj : Function.Injective (Standard.integralTateRep J p τ) := by
      show Function.Injective (TateModule.mapLinearMap (p := p) (J.map τ.toAlgHom))
      exact mapLinearMap_injective fun x y h ↦ by rw [← hτ τ x, ← hτ τ y, h]
    intro hbot
    apply hW0ne
    apply Submodule.map_injective_of_injective hDinj
    apply Submodule.map_injective_of_injective hρinj
    rw [hbot, Submodule.map_bot, Submodule.map_bot]
  · have : ∀ n, Finite (TateModuleLevel p (J.Point (AlgebraicClosure E)) n) :=
      fun n ↦ finite_tateModuleLevel J (AlgebraicClosure E) n
    have hcl0 : IsClosed (((C.tateSubmodule p).comap (TateModule.mapLinearMap Ψ₀) :
        Submodule ℤ_[p] _) : Set (TateModule p (J.Point (AlgebraicClosure E)))) := by
      rw [Submodule.comap_coe]
      exact (isClosed_range_mapLinearMap_subtype C.points).preimage
        (TateModule.continuous_map Ψ₀)
    have hDc : Continuous D := by
      show Continuous fun x ↦ p ^ c • x
      exact continuous_nsmul (p ^ c)
    exact isClosed_map_of_isClosed (isClosed_map_of_isClosed hcl0 D hDc) _
      (TateModule.continuous_map (J.map τ.toAlgHom))

end Transport

end

end SectionConjecture.PartI.TransportTate
