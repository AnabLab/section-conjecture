import SectionConjecture.PartI.BoundedFreeModel
import SectionConjecture.PartI.TwistedMeasures
import SectionConjecture.PartI.RegularSpecialization

/-!
# The natural operators against the twisted cohomology

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–251). With coefficients in `ℤ_p[[Γ]]`
the natural operators of `TwistedCochainOperators` are the inhomogeneous differentials of
`twist A (completed p φ)`. With coefficients in `ℚ_p[Γ/N]`, the coefficients of the group ring
identify them with the differentials of `twist A (finiteLevel p φ N)`. Specialization of classes
is postcomposition with the specialization `ℤ_p[[Γ]] → ℚ_p[Γ/N]`.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology Approximation
open TauCeti.completedGroupAlgebra (of proj)

variable {p : ℕ} [Fact p.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {d : ℕ}

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

variable (N : OpenNormalSubgroup Γ)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem spec_smul_of (a : ℤ_[p]) (γ : Γ) :
    uniformRankSpecialization (p := p) N (a • of ℤ_[p] Γ γ) =
      MonoidAlgebra.single (γ : Γ ⧸ N.toSubgroup) (algebraMap ℤ_[p] ℚ_[p] a) := by
  simp only [uniformRankSpecialization, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, completedGroupAlgebra.proj_of,
    MonoidAlgebra.smul_single', mul_one, MonoidAlgebra.mapRingHom_single]

/-- The specialization `ℤ_p[[Γ]] → ℚ_p[Γ/N]`, as a continuous `Λ`-linear map. -/
def specL : Λ →L[Λ] LevQ p N where
  toFun r := uniformRankSpecialization N r
  map_add' := map_add _
  map_smul' r s := by
    rw [smul_eq_mul, map_mul, smul_levQ]
    rfl
  cont := (isInducing_coeffQ N).continuous_iff.mpr
    (continuous_pi fun q ↦ continuous_coeff_uniformRankSpecialization N q)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem specL_apply (r : Λ) : specL N r = uniformRankSpecialization N r := rfl

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem smul_comm_levQ (r : Λ) (t : ℚ_[p]) (μ : LevQ p N) : r • (t • μ) = t • (r • μ) := by
  rw [smul_levQ, smul_levQ]
  exact mul_smul_comm _ _ _

/-- The coefficients of the group ring, on `d` copies. -/
def kap : (Fin d → LevQ p N) →+ (Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) where
  toFun v k := coeffFun (v k)
  map_zero' := rfl
  map_add' v w := by
    funext k t
    simp [coeffFun, MonoidAlgebra.coeff_add]

/-- The inverse of `kap`. -/
def kapInv (x : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) : Fin d → LevQ p N :=
  fun k ↦ (coeffHomeoQ N).symm (x k)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem kap_apply (v : Fin d → LevQ p N) (k : Fin d) (t : Γ ⧸ N.toSubgroup) :
    kap N v k t = (v k).coeff t := rfl

theorem kap_kapInv (x : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) : kap N (kapInv N x) = x :=
  funext fun k ↦ (coeffHomeoQ N).apply_symm_apply (x k)

theorem kapInv_kap (v : Fin d → LevQ p N) : kapInv N (kap N v) = v :=
  funext fun k ↦ (coeffHomeoQ N).symm_apply_apply (v k)

theorem kap_injective : Function.Injective (kap (p := p) (d := d) N) :=
  Function.LeftInverse.injective (kapInv_kap N)

theorem continuous_kap : Continuous (kap (p := p) (d := d) N) :=
  continuous_pi fun k ↦ (coeffHomeoQ N).continuous.comp (continuous_apply k)

theorem continuous_kapInv : Continuous (kapInv (p := p) (d := d) N) :=
  continuous_pi fun k ↦ (coeffHomeoQ N).symm.continuous.comp (continuous_apply k)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem kap_smul (t : ℚ_[p]) (v : Fin d → LevQ p N) : kap N (t • v) = t • kap N v := by
  funext k s
  simp [kap_apply]

variable (φ : G →ₜ* Γ) (A : G →* Matrix (Fin d) (Fin d) ℤ_[p])

/-- The finite level representation `ℚ_p[Γ/N]ᵈ` of the goal. -/
abbrev levRep : TopRep.{0} ℚ_[p] G :=
  twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N)

/-- The completed representation `ℤ_p[[Γ]]ᵈ` of the goal. -/
abbrev compRep : TopRep.{0} ℤ_[p] G := twist A (completed p φ)

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem kap_actFun (g : G) (v : Fin d → LevQ p N) :
    kap N (actFun (coefMat φ A) (LevQ p N) g v) = (levRep N φ A).ρ g (kap N v) := by
  funext k t
  change (∑ j, coefMat φ A g k j • v j : LevQ p N).coeff t =
    (∑ j, algebraMap ℤ_[p] ℚ_[p] (A g k j) • (finiteLevel p φ N).ρ g (kap N v j)) t
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_apply (M := fun _ ↦ ℚ_[p]) t _
    (fun j ↦ (algebraMap ℤ_[p] ℚ_[p] (A g k j) • (finiteLevel p φ N).ρ g (kap N v j) :
      Γ ⧸ N.toSubgroup → ℚ_[p]))).symm
  rw [smul_levQ, coefMat_apply, spec_smul_of, MonoidAlgebra.coeff_single_mul_apply]
  rfl

omit [IsTopologicalGroup G] in
theorem kapInv_levRep (g : G) (x : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) :
    kapInv N ((levRep N φ A).ρ g x) = actFun (coefMat φ A) (LevQ p N) g (kapInv N x) := by
  apply kap_injective N
  rw [kap_actFun, kap_kapInv]
  exact kap_kapInv N _

omit [IsTopologicalGroup G] in
theorem compRep_ρ (g : G) (v : Fin d → Λ) :
    (compRep φ A).ρ g v = actFun (coefMat φ A) Λ g v := by
  funext k
  change ∑ j, A g k j • (of ℤ_[p] Γ (φ g) * v j) = ∑ j, coefMat φ A g k j • v j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coefMat_apply, smul_eq_mul, smul_mul_assoc]

omit [IsTopologicalGroup G] in
theorem continuous_levRep (hA : Continuous A) :
    Continuous fun x : G × levRep N φ A ↦ (levRep N φ A).ρ x.1 x.2 := by
  have h := (continuous_kap (p := p) (d := d) N).comp ((continuous_actFun (coefMat φ A) (LevQ p N)
    (continuous_coefMat φ A hA)).comp (continuous_fst.prodMk ((continuous_kapInv N).comp
      continuous_snd)))
  refine h.congr fun x ↦ ?_
  change kap N (actFun (coefMat φ A) (LevQ p N) x.1 (kapInv N x.2)) = _
  rw [kap_actFun, kap_kapInv]

omit [IsTopologicalGroup G] in
theorem continuous_compRep (hA : Continuous A) :
    Continuous fun x : G × compRep φ A ↦ (compRep φ A).ρ x.1 x.2 :=
  (continuous_actFun (coefMat φ A) Λ (continuous_coefMat φ A hA)).congr fun x ↦
    (compRep_ρ φ A x.1 x.2).symm

/-- The inverse of `kap`, as an additive map. -/
def kapInvHom : (Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) →+ (Fin d → LevQ p N) where
  toFun := kapInv N
  map_zero' := kap_injective N (by rw [kap_kapInv, map_zero])
  map_add' x y := kap_injective N (by rw [map_add, kap_kapInv, kap_kapInv, kap_kapInv])

theorem kapInvHom_apply (x : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) : kapInvHom N x = kapInv N x :=
  rfl

section Cocycles

variable [LocallyCompactSpace G] (hA : Continuous A)

/-- A cocycle of the operators with coefficients in `ℚ_p[Γ/N]`, as a cocycle of `levRep`. -/
def cocycleQ {i : ℕ} (x : C(Xsp G d (i + 2), LevQ p N))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ x = 0) :
    cocyclesF (levRep N φ A) i :=
  ⟨⟨fun s ↦ kap N (curryC x s), (continuous_kap N).comp (continuous_curryC x)⟩, by
    rw [mem_cocyclesF]
    funext s
    refine (diffF_map (kap N) (kap_actFun N φ A) i (curryC x) s).trans ?_
    have : diffF (actFun (coefMat φ A) (LevQ p N)) i (curryC x) s = 0 :=
      funext fun k ↦ DFunLike.congr_fun hx (s, k)
    rw [this, map_zero]
    rfl⟩

omit [LocallyCompactSpace G] in
theorem cocycleQ_apply {i : ℕ} (x : C(Xsp G d (i + 2), LevQ p N))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ x = 0)
    (s : Pw G i) : (cocycleQ N φ A hA x hx).1 s = kap N (curryC x s) := rfl

omit [LocallyCompactSpace G] in
theorem cocycleQ_sub {i : ℕ} (x x' : C(Xsp G d (i + 2), LevQ p N))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ x = 0)
    (hx' : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ x' = 0)
    (hxx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ (x - x') = 0) :
    cocycleQ N φ A hA (x - x') hxx = cocycleQ N φ A hA x hx - cocycleQ N φ A hA x' hx' :=
  Subtype.ext (ContinuousMap.ext fun s ↦ map_sub (kap N) (curryC x s) (curryC x' s))

omit [LocallyCompactSpace G] in
/-- Every cocycle of `levRep` comes from the operators. -/
theorem exists_cocycleQ_eq {i : ℕ} (h : cocyclesF (levRep N φ A) i) :
    ∃ x hx, cocycleQ N φ A hA (i := i) x hx = h := by
  refine ⟨uncurryC (fun s ↦ kapInv N (h.1 s)) ((continuous_kapInv N).comp h.1.continuous),
    ContinuousMap.ext fun x ↦ ?_, Subtype.ext (ContinuousMap.ext fun s ↦ kap_kapInv N _)⟩
  refine (congrFun (diffF_map (kapInvHom N) (kapInv_levRep N φ A) i
    (fun s ↦ h.1 s : Pw G i → Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) x.1) x.2).trans ?_
  have h0 := mem_cocyclesF.mp h.2
  refine (congrArg (fun v : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p] ↦ kapInvHom N v x.2)
    (congrFun h0 x.1)).trans ?_
  change kapInvHom N 0 x.2 = 0
  rw [map_zero]
  rfl

/-- The class of a cocycle vanishes exactly when it is a coboundary of the operators. -/
theorem cocycleClass_cocycleQ_eq_zero_iff {i : ℕ} (x : C(Xsp G d (i + 2), LevQ p N))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _ x = 0) :
    cocycleClass (continuous_levRep N φ A hA) i (cocycleQ N φ A hA x hx) = 0 ↔
      ∃ f, (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 1)).app _ f = x := by
  cases i with
  | zero =>
    rw [cocycleClass_zero_eq_zero_iff]
    constructor
    · intro h
      refine ⟨0, ContinuousMap.ext fun y ↦ ?_⟩
      have h1 := congrArg (fun h : cocyclesF (levRep N φ A) 0 ↦ h.1 y.1) h
      have h2 : curryC x y.1 = 0 := kap_injective N (h1.trans (map_zero (kap N)).symm)
      exact (congrFun h2 y.2).symm
    · rintro ⟨f, rfl⟩
      refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
      exact map_zero (kap N)
  | succ i =>
    rw [cocycleClass_succ_eq_zero_iff]
    constructor
    · rintro ⟨h', hh'⟩
      refine ⟨uncurryC (fun s ↦ kapInv N (h' s)) ((continuous_kapInv N).comp h'.continuous),
        ContinuousMap.ext fun y ↦ ?_⟩
      refine (congrFun (diffF_map (kapInvHom N) (kapInv_levRep N φ A) i
        (fun s ↦ h' s : Pw G i → Fin d → Γ ⧸ N.toSubgroup → ℚ_[p]) y.1) y.2).trans ?_
      refine (congrArg (fun v : Fin d → Γ ⧸ N.toSubgroup → ℚ_[p] ↦ kapInvHom N v y.2)
        (congrFun hh' y.1)).trans ?_
      change kapInvHom N (kap N (curryC x y.1)) y.2 = x y
      rw [kapInvHom_apply, kapInv_kap]
      rfl
    · rintro ⟨f, rfl⟩
      exact ⟨⟨fun s ↦ kap N (curryC f s), (continuous_kap N).comp (continuous_curryC f)⟩,
        funext fun s ↦ diffF_map (kap N) (kap_actFun N φ A) i (curryC f) s⟩

/-- A cocycle of the operators with coefficients in `ℤ_p[[Γ]]`, as a cocycle of `compRep`. -/
def cocycleZ {i : ℕ} (x : C(Xsp G d (i + 2), Λ))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app Λ x = 0) :
    cocyclesF (compRep φ A) i :=
  ⟨⟨curryC x, continuous_curryC x⟩, by
    rw [mem_cocyclesF]
    funext s
    refine (diffF_map (AddMonoidHom.id _) (fun g v ↦ (compRep_ρ φ A g v).symm) i
      (curryC x) s).trans ?_
    exact funext fun k ↦ DFunLike.congr_fun hx (s, k)⟩

/-- **Specialization of classes** is postcomposition with `ℤ_p[[Γ]] → ℚ_p[Γ/N]`. -/
theorem cohomologySpecialization_cocycleZ {i : ℕ} (x : C(Xsp G d (i + 2), Λ))
    (hx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app Λ x = 0)
    (hx' : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _
      (post (specL N) x) = 0) :
    cohomologySpecialization (twistMap A (specialize p φ N))
      (twistMap_equivariant A (specialize p φ N) (specialize_equivariant p φ N)) i
        (cocycleClass (continuous_compRep φ A hA) i (cocycleZ φ A hA x hx)) =
      cocycleClass (continuous_levRep N φ A hA) i (cocycleQ N φ A hA (post (specL N) x) hx') := by
  refine cohomologySpecialization_cocycleClass _ _ _ _ i _ _ fun s ↦ ?_
  change (fun k ↦ coeffFun (uniformRankSpecialization N (x (s, k)))) =
    fun k t ↦ algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] Γ N (x (s, k))).coeff t)
  funext k t
  exact MonoidAlgebra.coeff_mapRingHom _ _ _

end Cocycles

end SectionConjecture.PartI.BoundedModel
