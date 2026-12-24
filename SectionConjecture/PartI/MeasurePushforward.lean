import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Push-forward of measures along continuous maps

For profinite groups `Γ`, `Γ'`, a continuous map `f : Γ → Γ'` (not necessarily a homomorphism)
and a locally constant predicate `P` on `Γ`, a measure `μ ∈ R[[Γ]]` restricted to the clopen set
`{P}` is pushed forward along `f` to a measure `push f P μ ∈ R[[Γ']]`. At a level `V'` of `Γ'`
it is computed at any level `V` of `Γ` on whose cosets `P` and the class of `f` modulo `V'` are
constant (`proj_push`). It is continuous and `R`-linear, and it intertwines left translations
for which `f` is equivariant and `P` invariant (`push_of_mul`).

This is the measure-theoretic input of the orbit decomposition of draft §5,
splitglobal.tex l.386–404.
-/

noncomputable section

namespace SectionConjecture.PartI.MeasurePush

open TauCeti completedGroupAlgebra

section Level

variable {R : Type} [CommRing R] {A B : Type} {M N : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The linear extension `R[A] → M` of a map `A → M`. -/
def levelMap (e : A → M) : MonoidAlgebra R A →ₗ[R] M :=
  Finsupp.linearCombination R e ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [AddCommGroup N] [Module R N] in
/-- `levelMap e` sends `r • [a]` to `r • e a`. -/
@[simp]
theorem levelMap_single (e : A → M) (a : A) (r : R) :
    levelMap e (MonoidAlgebra.single a r) = r • e a := by
  simp [levelMap]

omit [AddCommGroup N] [Module R N] in
/-- The linear extension after a map of the basis. -/
theorem levelMap_mapDomain (e : B → M) (q : A → B) (x : MonoidAlgebra R A) :
    levelMap e (MonoidAlgebra.mapDomain q x) = levelMap (e ∘ q) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

/-- A linear map after a linear extension. -/
theorem map_levelMap (L : M →ₗ[R] N) (e : A → M) (x : MonoidAlgebra R A) :
    L (levelMap e x) = levelMap (L ∘ e) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single a r => simp

omit [AddCommGroup N] [Module R N] in
/-- The coefficients of a linear extension into a group algebra. -/
theorem coeff_levelMap [Fintype A] (e : A → MonoidAlgebra R B) (x : MonoidAlgebra R A) (b : B) :
    (levelMap e x).coeff b = ∑ a, x.coeff a * (e a).coeff b := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_mul,
      Finset.sum_add_distrib]
  | single a r =>
    classical
    rw [levelMap_single, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      Finset.sum_eq_single a]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro a' _ ha'
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ha', zero_mul]
    · simp

end Level

section Push

variable {R : Type} [CommRing R] {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  (f : Γ → Γ') (P : Γ → Prop)

/-- A level `V` of `Γ` is **adapted** to the level `V'` of `Γ'` if `P` and the class of `f`
modulo `V'` are constant on the cosets `gV`. -/
def IsPushLevel (V' : OpenNormalSubgroup Γ') (V : OpenNormalSubgroup Γ) : Prop :=
  ∀ g : Γ, ∀ v ∈ V.toSubgroup, (P (g * v) ↔ P g) ∧
    ((f (g * v) : Γ' ⧸ V'.toSubgroup) = (f g : Γ' ⧸ V'.toSubgroup))

/-- Adapted levels exist for a continuous `f` and a locally constant `P` on a profinite `Γ`. -/
theorem exists_isPushLevel [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (hf : Continuous f)
    (hP : IsLocallyConstant P) (V' : OpenNormalSubgroup Γ') : ∃ V, IsPushLevel f P V' V := by
  let b : Γ → Prop × (Γ' ⧸ V'.toSubgroup) := fun g ↦ (P g, (f g : Γ' ⧸ V'.toSubgroup))
  have hb : IsLocallyConstant b := hP.prodMk
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hf))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_rightTranslationStabilizer hb) (rightTranslationStabilizer b).one_mem
  refine ⟨V, fun g v hv ↦ ?_⟩
  have := (mem_rightTranslationStabilizer.mp (hV hv)) g
  simp only [b, Prod.mk.injEq] at this
  exact ⟨Iff.of_eq this.1, this.2⟩

/-- Levels adapted simultaneously to all fibres of a locally constant map exist. -/
theorem exists_forall_isPushLevel [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {I : Type}
    (κ : Γ → I) (hκ : IsLocallyConstant κ) (hf : Continuous f) (V' : OpenNormalSubgroup Γ') :
    ∃ V, ∀ c, IsPushLevel f (fun g ↦ κ g = c) V' V := by
  let b : Γ → I × (Γ' ⧸ V'.toSubgroup) := fun g ↦ (κ g, (f g : Γ' ⧸ V'.toSubgroup))
  have hb : IsLocallyConstant b := hκ.prodMk
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hf))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_rightTranslationStabilizer hb) (rightTranslationStabilizer b).one_mem
  refine ⟨V, fun c g v hv ↦ ?_⟩
  have := (mem_rightTranslationStabilizer.mp (hV hv)) g
  simp only [b, Prod.mk.injEq] at this
  exact ⟨by simp only [this.1], this.2⟩

variable {f P}

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- A push level stays one for a smaller source subgroup. -/
theorem IsPushLevel.mono {V' : OpenNormalSubgroup Γ'} {V W : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V' V) (hW : W ≤ V) : IsPushLevel f P V' W :=
  fun g v hv ↦ h g v (hW hv)

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- A push level stays one for a larger target subgroup. -/
theorem IsPushLevel.of_le {V'₁ V'₂ : OpenNormalSubgroup Γ'} {V : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V'₂ V) (hV' : V'₂ ≤ V'₁) : IsPushLevel f P V'₁ V := by
  intro g v hv
  refine ⟨(h g v hv).1, ?_⟩
  have := (h g v hv).2
  rw [QuotientGroup.eq] at this ⊢
  exact hV' this

variable (f P)

open scoped Classical in
/-- The image of a coset `a = gV` (restricted to `P`) at the level `V'`: `[f g]` if `P g`. -/
def pushVec (V' : OpenNormalSubgroup Γ') (V : OpenNormalSubgroup Γ) (a : Γ ⧸ V.toSubgroup) :
    MonoidAlgebra R (Γ' ⧸ V'.toSubgroup) :=
  if P a.out then MonoidAlgebra.single (f a.out : Γ' ⧸ V'.toSubgroup) 1 else 0

variable {f P}

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
open scoped Classical in
/-- The vector of `pushVec` at the class of `g`: `[f g]` if `P g` holds, else `0`. -/
theorem pushVec_mk {V' : OpenNormalSubgroup Γ'} {V : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V' V) (g : Γ) :
    pushVec (R := R) f P V' V (g : Γ ⧸ V.toSubgroup) =
      if P g then MonoidAlgebra.single (f g : Γ' ⧸ V'.toSubgroup) 1 else 0 := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
  unfold pushVec
  rw [hv, (h g v v.2).2]
  exact if_congr (h g v v.2).1 rfl rfl

variable (f P)

/-- The push-forward at the level `V'`, computed at the level `V`. -/
def pushLevel (V' : OpenNormalSubgroup Γ') (V : OpenNormalSubgroup Γ)
    (μ : completedGroupAlgebra R Γ) : MonoidAlgebra R (Γ' ⧸ V'.toSubgroup) :=
  levelMap (pushVec f P V' V) (proj R Γ V μ)

variable {f P}

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- `pushLevel` is compatible with refining the source level. -/
theorem pushLevel_of_le {V' : OpenNormalSubgroup Γ'} {V W : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V' V) (hW : W ≤ V) (μ : completedGroupAlgebra R Γ) :
    pushLevel f P V' W μ = pushLevel f P V' V μ := by
  unfold pushLevel
  rw [← mapDomain_mapOfLE_proj hW, levelMap_mapDomain]
  have he : pushVec (R := R) f P V' W = pushVec f P V' V ∘ TauCeti.QuotientGroup.mapOfLE hW :=
    funext fun a ↦ by
      induction a using QuotientGroup.induction_on with
      | H g => exact (pushVec_mk (R := R) (h.mono hW) g).trans (pushVec_mk (R := R) h g).symm
  rw [he]

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- `pushLevel` does not depend on the chosen source level. -/
theorem pushLevel_eq {V' : OpenNormalSubgroup Γ'} {V₁ V₂ : OpenNormalSubgroup Γ}
    (h₁ : IsPushLevel f P V' V₁) (h₂ : IsPushLevel f P V' V₂) (μ : completedGroupAlgebra R Γ) :
    pushLevel f P V' V₁ μ = pushLevel f P V' V₂ μ :=
  (pushLevel_of_le h₁ inf_le_left μ).symm.trans (pushLevel_of_le h₂ inf_le_right μ)

variable [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (hf : Continuous f)
  (hP : IsLocallyConstant P)

variable (f P) in
/-- **The push-forward** `μ ↦ f_*(μ|_P)` of measures, `R[[Γ]] → R[[Γ']]`. -/
def push : completedGroupAlgebra R Γ →ₗ[R] completedGroupAlgebra R Γ' where
  toFun μ := mk R Γ' (fun V' ↦ pushLevel f P V' (exists_isPushLevel f P hf hP V').choose μ)
    fun U V hUV ↦ by
      have hU := (exists_isPushLevel f P hf hP U).choose_spec
      have hV := (exists_isPushLevel f P hf hP V).choose_spec
      rw [pushLevel_eq hV (hU.of_le hUV)]
      unfold pushLevel
      refine (map_levelMap (MonoidAlgebra.mapDomainLinearMap R R
        (TauCeti.QuotientGroup.mapOfLE hUV)) _ _).trans (congrArg₂ _ ?_ rfl)
      refine congrArg _ (funext fun a ↦ ?_)
      induction a using QuotientGroup.induction_on with
      | H g =>
        rw [Function.comp_apply, pushVec_mk hU g, pushVec_mk (hU.of_le hUV) g]
        split_ifs
        · exact MonoidAlgebra.mapDomainLinearMap_single _ _ _
        · exact map_zero _
  map_add' μ ν := by
    ext V'
    simp only [proj_mk, pushLevel, map_add]
  map_smul' r μ := by
    ext V'
    simp only [proj_mk, pushLevel, map_smul, RingHom.id_apply]

/-- The levels of the push-forward, at any adapted level. -/
theorem proj_push {V' : OpenNormalSubgroup Γ'} {V : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V' V) (μ : completedGroupAlgebra R Γ) :
    proj R Γ' V' (push f P hf hP μ) = pushLevel f P V' V μ :=
  (proj_mk _ _ _ _ _).trans
    (pushLevel_eq (exists_isPushLevel f P hf hP V').choose_spec h μ)

/-- The push-forward is continuous. -/
theorem continuous_push [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (push (R := R) f P hf hP) := by
  rw [continuous_iff]
  intro V' b
  have h := (exists_isPushLevel f P hf hP V').choose_spec
  let _ := Fintype.ofFinite (Γ ⧸ (exists_isPushLevel f P hf hP V').choose.toSubgroup)
  simp only [proj_push hf hP h, pushLevel, coeff_levelMap]
  exact continuous_finsetSum _ fun a _ ↦ (continuous_coeff_proj _ _ _ a).mul continuous_const

/-- **Equivariance of the push-forward**: if `f (a g) = b f(g)` and `P (a g) ↔ P g`, then the
push-forward intertwines the left translations by `a` and by `b`. -/
theorem push_of_mul (a : Γ) (b : Γ') (hfa : ∀ g, f (a * g) = b * f g)
    (hPa : ∀ g, P (a * g) ↔ P g) (μ : completedGroupAlgebra R Γ) :
    push f P hf hP (of R Γ a * μ) = of R Γ' b * push f P hf hP μ := by
  classical
  refine completedGroupAlgebra.ext fun V' ↦ ?_
  have h := (exists_isPushLevel f P hf hP V').choose_spec
  rw [proj_push hf hP h, map_mul (proj R Γ' V'), proj_push hf hP h, proj_of]
  unfold pushLevel
  rw [map_mul, proj_of]
  generalize proj R Γ _ μ = x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | single c r =>
    induction c using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidAlgebra.single_mul_single, one_mul, levelMap_single, levelMap_single,
        ← QuotientGroup.mk_mul, pushVec_mk h, pushVec_mk h, hfa, mul_smul_comm]
      by_cases hg : P g
      · rw [ite_eq_left ((hPa g).2 hg), ite_eq_left hg, MonoidAlgebra.single_mul_single, one_mul,
          QuotientGroup.mk_mul]
      · rw [ite_eq_right (fun h' ↦ hg ((hPa g).1 h')), ite_eq_right hg, mul_zero]

end Push

end SectionConjecture.PartI.MeasurePush
