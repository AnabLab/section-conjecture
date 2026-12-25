import SectionConjecture.PartI.CohomologySpecialization
import SectionConjecture.PartI.IntegralMeasure
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import SectionConjecture.PartI.MeasurePushforward
import SectionConjecture.PartI.RegularSpecialization
import SectionConjecture.PartI.TwistedMeasures
import SectionConjecture.Standard.CoinducedShapiro
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The orbit decomposition in Lemma 5.2

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.209–216). Let `φ : G → Γ` be continuous,
`P` an open normal subgroup of `Γ` and `U = φ⁻¹(P)`. Then `G` acts on the finite group `Γ/P`
by left translation, with stabilizer `U` at every point. Choose representatives `c k` of the
orbits and `γ k = (c k).out`. Over the orbit of `c k` the completed group ring `ℤ_p[[Γ]]` is
coinduced from the fibre `ℤ_p[[γ k P]]`. Translating by `γ k⁻¹` identifies the fibre with
`ℤ_p[[P]]`, on which `U` acts through `u ↦ γ k⁻¹ φ(u) γ k`. The same holds for the functions on
`Γ/L` with `L ≤ P`, compatibly with specialization. Shapiro's lemma
(`Standard.bijective_map_pi_of_coinduced`) then splits the cohomology, and the specialized
integral classes split with it.

The fibre map `ℤ_p[[Γ]] → ℤ_p[[P]]` is a push-forward of measures (`MeasurePush`). The
constructions of `MeasurePush` assume `Γ` totally disconnected; here the adapted levels are
normal cores, so only compactness of `Γ` is used.
-/

noncomputable section

namespace SectionConjecture.PartI.Approximation

open CategoryTheory TauCeti
open TauCeti.completedGroupAlgebra (of proj)

section Quotient

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {H : Type*} [AddCommGroup H] [Module S H] {Hk : κ → Type*}
  [∀ k, AddCommGroup (Hk k)] [∀ k, Module S (Hk k)] {I : Type*} [AddCommGroup I] [Module R I]
  {Ik : κ → Type*} [∀ k, AddCommGroup (Ik k)] [∀ k, Module R (Ik k)]

/-- A splitting of the targets that is compatible with semilinear maps and surjective on the
sources splits the quotients by the spans of the images. -/
theorem nonempty_quotient_span_equiv_pi (s : I →ₛₗ[σ] H) (sk : ∀ k, Ik k →ₛₗ[σ] Hk k)
    (α : H ≃ₗ[S] ∀ k, Hk k) (β : I → ∀ k, Ik k) (hβ : Function.Surjective β)
    (hαβ : ∀ x k, α (s x) k = sk k (β x k)) :
    Nonempty ((H ⧸ Submodule.span S (Set.range s)) ≃ₗ[S]
      ∀ k, (Hk k ⧸ Submodule.span S (Set.range (sk k)))) := by
  have hmap : (Submodule.span S (Set.range s)).map α.toLinearMap =
      Submodule.pi Set.univ fun k ↦ Submodule.span S (Set.range (sk k)) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)) ?_
    · rintro _ ⟨x, rfl⟩
      simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_pi,
        Set.mem_univ, forall_const, LinearEquiv.coe_coe]
      intro k
      rw [hαβ]
      exact Submodule.subset_span ⟨_, rfl⟩
    · intro v hv
      rw [Submodule.mem_pi] at hv
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have key : ∀ w ∈ Submodule.span S (Set.range (sk k)),
          (Pi.single k w : ∀ k, Hk k) ∈ (Submodule.span S (Set.range s)).map α.toLinearMap := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨y, rfl⟩ := hw
          obtain ⟨x, hx⟩ := hβ (Pi.single k y)
          refine ⟨s x, Submodule.subset_span ⟨x, rfl⟩, funext fun k' ↦ ?_⟩
          rw [LinearEquiv.coe_coe, hαβ, hx]
          by_cases h : k' = k
          · subst h; simp
          · simp [h]
        | zero => rw [Pi.single_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [Pi.single_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [Pi.single_smul]; exact Submodule.smul_mem _ a hx
      exact key _ (hv k (Set.mem_univ k))
  exact ⟨(Submodule.Quotient.equiv _ _ α hmap).trans (Submodule.quotientPi _)⟩

end Quotient

section Cosets

/-- A subgroup of finite index has a finite system of representatives of its right cosets. -/
theorem exists_rightTransversal_fin {K : Type*} [Group K] (H : Subgroup K) [H.FiniteIndex] :
    ∃ (n : ℕ) (t : Fin n → K), ∀ g : K, ∃! j, g * (t j)⁻¹ ∈ H := by
  let C := Quotient (QuotientGroup.rightRel H)
  have : Finite C :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  let e := Finite.equivFin C
  refine ⟨Nat.card C, fun j ↦ (e.symm j).out, fun g ↦ ⟨e (Quotient.mk _ g), ?_, ?_⟩⟩
  · have h : QuotientGroup.rightRel H (Quotient.mk (QuotientGroup.rightRel H) g).out g :=
      Quotient.mk_out (s := QuotientGroup.rightRel H) g
    rw [QuotientGroup.rightRel_apply] at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro j hj
    apply e.symm.injective
    rw [Equiv.symm_apply_apply, ← Quotient.out_eq (e.symm j)]
    exact Quotient.sound ((QuotientGroup.rightRel_apply).mpr hj)

variable {G Γ : Type*} [Group G] [Group Γ] (φ : G →* Γ) (P : Subgroup Γ) [P.Normal]
  {κ ι : Type*} (c : κ → Γ ⧸ P) (t : ι → G)

/-- The image of `G` in `Γ ⧸ P`; the orbits of `G` on `Γ ⧸ P` are its right cosets. -/
abbrev orbitImage : Subgroup (Γ ⧸ P) := ((QuotientGroup.mk' P).comp φ).range

variable {φ P c t}

/-- If `c` represents the orbits of `G` on `Γ ⧸ P` and `t` the right cosets of `φ⁻¹(P)`,
then `(k, j) ↦ φ(t j)⁻¹ c k` enumerates `Γ ⧸ P`. -/
theorem bijective_orbitIndex (hc : ∀ q, ∃! k, q * (c k)⁻¹ ∈ orbitImage φ P)
    (ht : ∀ g, ∃! j, g * (t j)⁻¹ ∈ P.comap φ) :
    Function.Bijective fun x : κ × ι ↦ ((φ (t x.2) : Γ ⧸ P))⁻¹ * c x.1 := by
  have hφ (g : G) : ((φ g : Γ ⧸ P)) = (QuotientGroup.mk' P).comp φ g := rfl
  constructor
  · rintro ⟨k, j⟩ ⟨k', j'⟩ h
    simp only at h
    have hk : k = k' := by
      refine (hc (c k)).unique (by rw [mul_inv_cancel]; exact Subgroup.one_mem _) ?_
      have h' : c k = (φ (t j) : Γ ⧸ P) * ((φ (t j') : Γ ⧸ P))⁻¹ * c k' := by
        rw [mul_assoc, ← h, mul_inv_cancel_left]
      refine ⟨t j * (t j')⁻¹, ?_⟩
      rw [← hφ, h', map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        mul_inv_cancel_right]
    subst hk
    have hj : ((φ (t j) : Γ ⧸ P)) = φ (t j') := inv_injective (mul_right_cancel h)
    refine Prod.ext rfl ((ht (t j)).unique (by rw [mul_inv_cancel]; exact Subgroup.one_mem _) ?_)
    rw [Subgroup.mem_comap, map_mul, map_inv, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hj, mul_inv_cancel]
  · intro q
    obtain ⟨k, hk, -⟩ := hc q
    obtain ⟨g, hg⟩ := hk
    obtain ⟨j, hj, -⟩ := ht g⁻¹
    refine ⟨(k, j), ?_⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, map_inv, ← QuotientGroup.eq_one_iff,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv] at hj
    have : ((φ (t j) : Γ ⧸ P))⁻¹ = φ g := by
      rw [← mul_eq_one_iff_inv_eq.mp hj, inv_inv]
    change ((φ (t j) : Γ ⧸ P))⁻¹ * c k = q
    rw [this, hφ, hg, inv_mul_cancel_right]

variable (P) in
/-- The inclusion `P ⧸ N' → Γ ⧸ N` of a level `N'` of `P` into the level `N = N'` of `Γ`. -/
abbrev levelEmb {N : Subgroup Γ} [N.Normal] {N' : Subgroup P} [N'.Normal]
    (hN : N = N'.map P.subtype) : P ⧸ N' →* Γ ⧸ N :=
  QuotientGroup.map N' N P.subtype (by rw [hN]; exact Subgroup.le_comap_map _ _)

omit [P.Normal] in
theorem levelEmb_injective {N : Subgroup Γ} [N.Normal] {N' : Subgroup P} [N'.Normal]
    (hN : N = N'.map P.subtype) : Function.Injective (levelEmb P hN) := by
  intro a b h
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction b using QuotientGroup.induction_on with
  | H b =>
  simp only [QuotientGroup.map_mk, QuotientGroup.eq] at h ⊢
  rw [hN] at h
  obtain ⟨z, hz, hzy⟩ := h
  have : z = a⁻¹ * b := Subtype.ext (by simpa using hzy)
  exact this ▸ hz

/-- At a level `N = N'` of `Γ` inside `P`, `(k, j, y) ↦ φ(t j)⁻¹ γ k y` enumerates `Γ ⧸ N`. -/
theorem bijective_levelIndex (hc : ∀ q, ∃! k, q * (c k)⁻¹ ∈ orbitImage φ P)
    (ht : ∀ g, ∃! j, g * (t j)⁻¹ ∈ P.comap φ) {γ : κ → Γ} (hγ : ∀ k, (γ k : Γ ⧸ P) = c k)
    {N : Subgroup Γ} [N.Normal] {N' : Subgroup P} [N'.Normal] (hN : N = N'.map P.subtype) :
    Function.Bijective fun x : κ × ι × (P ⧸ N') ↦
      ((φ (t x.2.1) : Γ ⧸ N))⁻¹ * ((γ x.1 : Γ ⧸ N) * levelEmb P hN x.2.2) := by
  have hNP : N ≤ P := by rw [hN]; exact Subgroup.map_subtype_le _
  have hb := bijective_orbitIndex hc ht
  -- the class in `Γ ⧸ P` of an element of `Γ ⧸ N`
  let r : Γ ⧸ N →* Γ ⧸ P := QuotientGroup.map N P (MonoidHom.id Γ) fun x hx ↦ hNP hx
  have hr (x : κ × ι × (P ⧸ N')) :
      r (((φ (t x.2.1) : Γ ⧸ N))⁻¹ * ((γ x.1 : Γ ⧸ N) * levelEmb P hN x.2.2)) =
        ((φ (t x.2.1) : Γ ⧸ P))⁻¹ * c x.1 := by
    obtain ⟨k, j, y⟩ := x
    induction y using QuotientGroup.induction_on with
    | H y =>
      simp only [map_mul, map_inv, QuotientGroup.map_mk, r]
      change _ * ((γ k : Γ ⧸ P) * ((y : Γ) : Γ ⧸ P)) = _
      rw [hγ, (QuotientGroup.eq_one_iff (y : Γ)).mpr y.2, mul_one]
      rfl
  constructor
  · rintro ⟨k, j, y⟩ ⟨k', j', y'⟩ h
    have hkj := @hb.1 (k, j) (k', j') ((hr _).symm.trans ((congrArg r h).trans (hr _)))
    simp only [Prod.mk.injEq] at hkj
    obtain ⟨rfl, rfl⟩ := hkj
    simp only [mul_right_inj] at h
    simp only [Prod.mk.injEq, true_and]
    induction y using QuotientGroup.induction_on with
    | H y =>
    induction y' using QuotientGroup.induction_on with
    | H y' =>
      simp only [QuotientGroup.map_mk, QuotientGroup.eq] at h ⊢
      rw [hN] at h
      obtain ⟨z, hz, hzy⟩ := h
      have : z = y⁻¹ * y' := Subtype.ext (by simpa using hzy)
      exact this ▸ hz
  · intro z
    induction z using QuotientGroup.induction_on with
    | H x =>
    obtain ⟨⟨k, j⟩, hkj⟩ := hb.2 (x : Γ ⧸ P)
    have hx : ((φ (t j))⁻¹ * γ k)⁻¹ * x ∈ P := by
      rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hγ]
      exact hkj
    refine ⟨(k, j, ((⟨_, hx⟩ : P) : P ⧸ N')), ?_⟩
    simp only [QuotientGroup.map_mk, Subgroup.coe_subtype, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul]
    congr 1
    group

end Cosets

section Push

open MeasurePush

variable {R : Type} [CommRing R] {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  {f : Γ → Γ'} {P : Γ → Prop} (hlev : ∀ V' : OpenNormalSubgroup Γ', ∃ V, IsPushLevel f P V' V)

/-- The push-forward `μ ↦ f_*(μ|_P)` of `MeasurePush.push`, given adapted levels. -/
def pushOf : completedGroupAlgebra R Γ →ₗ[R] completedGroupAlgebra R Γ' where
  toFun μ := completedGroupAlgebra.mk R Γ' (fun V' ↦ pushLevel f P V' (hlev V').choose μ)
    fun U V hUV ↦ by
      have hU := (hlev U).choose_spec
      have hV := (hlev V).choose_spec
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
    simp only [completedGroupAlgebra.proj_mk, pushLevel, map_add]
  map_smul' r μ := by
    ext V'
    simp only [completedGroupAlgebra.proj_mk, pushLevel, map_smul, RingHom.id_apply]

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- The levels of the push-forward, at any adapted level. -/
theorem proj_pushOf {V' : OpenNormalSubgroup Γ'} {V : OpenNormalSubgroup Γ}
    (h : IsPushLevel f P V' V) (μ : completedGroupAlgebra R Γ) :
    proj R Γ' V' (pushOf hlev μ) = pushLevel f P V' V μ :=
  (completedGroupAlgebra.proj_mk _ _ _ _ _).trans (pushLevel_eq (hlev V').choose_spec h μ)

omit [IsTopologicalGroup Γ'] in
/-- The push-forward is continuous. -/
theorem continuous_pushOf [CompactSpace Γ] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (pushOf (R := R) hlev) := by
  rw [completedGroupAlgebra.continuous_iff]
  intro V' b
  have h := (hlev V').choose_spec
  let _ := Fintype.ofFinite (Γ ⧸ (hlev V').choose.toSubgroup)
  simp only [proj_pushOf hlev h, pushLevel, coeff_levelMap]
  exact continuous_finsetSum _ fun a _ ↦
    (completedGroupAlgebra.continuous_coeff_proj _ _ _ a).mul continuous_const

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] in
/-- If `f (a g) = b f(g)` and `P (a g) ↔ P g`, the push-forward intertwines the left
translations by `a` and by `b`. -/
theorem pushOf_of_mul (a : Γ) (b : Γ') (hfa : ∀ g, f (a * g) = b * f g)
    (hPa : ∀ g, P (a * g) ↔ P g) (μ : completedGroupAlgebra R Γ) :
    pushOf hlev (of R Γ a * μ) = of R Γ' b * pushOf hlev μ := by
  classical
  refine completedGroupAlgebra.ext fun V' ↦ ?_
  have h := (hlev V').choose_spec
  rw [proj_pushOf hlev h, map_mul (proj R Γ' V'), proj_pushOf hlev h,
    completedGroupAlgebra.proj_of]
  unfold pushLevel
  rw [map_mul, completedGroupAlgebra.proj_of]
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

section Fibre

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  (P : OpenNormalSubgroup Γ)

/-- The chosen representative of the coset `x P`. -/
def cosetRep (x : Γ) : Γ := (x : Γ ⧸ P.toSubgroup).out

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem cosetRep_eq {x : Γ} {c : Γ ⧸ P.toSubgroup} (hx : (x : Γ ⧸ P.toSubgroup) = c) :
    cosetRep P x = c.out := by
  rw [cosetRep, hx]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem mul_inv_cosetRep_mem (x : Γ) : x * (cosetRep P x)⁻¹ ∈ P.toSubgroup := by
  have h : ((cosetRep P x : Γ) : Γ ⧸ P.toSubgroup) = x := QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at h
  exact (inferInstance : P.toSubgroup.Normal).mem_comm h

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem cosetRep_mul_of_mem (x : Γ) {v : Γ} (hv : v ∈ P.toSubgroup) :
    cosetRep P (x * v) = cosetRep P x := by
  rw [cosetRep, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, mul_one, cosetRep]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem cosetRep_mul_of_mem_left {a : Γ} (ha : a ∈ P.toSubgroup) (x : Γ) :
    cosetRep P (a * x) = cosetRep P x := by
  rw [cosetRep, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha, one_mul, cosetRep]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem conj_out_mem (c : Γ ⧸ P.toSubgroup) {z : Γ} (hz : z ∈ P.toSubgroup) :
    c.out⁻¹ * z * c.out ∈ P.toSubgroup := by
  simpa using (inferInstance : P.toSubgroup.Normal).conj_mem z hz c.out⁻¹

/-- The fibre map `x ↦ γ⁻¹ x ρ(x)⁻¹ γ` to `P`, for `γ = c.out` and `ρ = cosetRep P`. On the
coset `c` it is `x ↦ γ⁻¹ x`. -/
def fibreMap (c : Γ ⧸ P.toSubgroup) (x : Γ) : P.toSubgroup :=
  ⟨c.out⁻¹ * (x * (cosetRep P x)⁻¹) * c.out, conj_out_mem P c (mul_inv_cosetRep_mem P x)⟩

omit [CompactSpace Γ] in
theorem continuous_fibreMap (c : Γ ⧸ P.toSubgroup) : Continuous (fibreMap P c) := by
  have : Continuous (cosetRep P) :=
    (continuous_of_discreteTopology (f := fun q : Γ ⧸ P.toSubgroup ↦ q.out)).comp
      QuotientGroup.continuous_mk
  exact Continuous.subtype_mk (by fun_prop) _

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem fibreMap_mul (c : Γ ⧸ P.toSubgroup) {a : Γ} (ha : a ∈ P.toSubgroup) (x : Γ) :
    fibreMap P c (a * x) = ⟨c.out⁻¹ * a * c.out, conj_out_mem P c ha⟩ * fibreMap P c x := by
  apply Subtype.ext
  simp only [fibreMap, Subgroup.coe_mul, cosetRep_mul_of_mem_left P ha]
  group

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem coe_fibreMap_of_eq {c : Γ ⧸ P.toSubgroup} {x : Γ} (hx : (x : Γ ⧸ P.toSubgroup) = c) :
    (fibreMap P c x : Γ) = c.out⁻¹ * x := by
  simp only [fibreMap, cosetRep_eq P hx]
  group

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A level `N ≤ P` of `Γ` whose trace on `P` lies in `N'` is adapted to the fibre map. -/
theorem isPushLevel_fibreMap (c : Γ ⧸ P.toSubgroup) {N : OpenNormalSubgroup Γ}
    {N' : OpenNormalSubgroup P.toSubgroup} (hNP : N.toSubgroup ≤ P.toSubgroup)
    (hN : ∀ x : P.toSubgroup, (x : Γ) ∈ N.toSubgroup → x ∈ N'.toSubgroup) :
    MeasurePush.IsPushLevel (fibreMap P c) (fun x ↦ (x : Γ ⧸ P.toSubgroup) = c) N' N := by
  intro g v hv
  have hvP := hNP hv
  refine ⟨by
    change ((g * v : Γ) : Γ ⧸ P.toSubgroup) = c ↔ (g : Γ ⧸ P.toSubgroup) = c
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hvP, mul_one], ?_⟩
  rw [QuotientGroup.eq]
  apply hN
  simp only [fibreMap, Subgroup.coe_mul, Subgroup.coe_inv, cosetRep_mul_of_mem P g hvP]
  have : (c.out⁻¹ * (g * v * (cosetRep P g)⁻¹) * c.out)⁻¹ *
      (c.out⁻¹ * (g * (cosetRep P g)⁻¹) * c.out) =
      (c.out⁻¹ * cosetRep P g) * v⁻¹ * (c.out⁻¹ * cosetRep P g)⁻¹ := by group
  rw [this]
  exact (inferInstance : N.toSubgroup.Normal).conj_mem _ (inv_mem hv) _

/-- The normal core in `Γ` of a level of `P`. -/
def coreLevel (V' : OpenNormalSubgroup P.toSubgroup) : OpenNormalSubgroup Γ :=
  have hopen : IsOpen ((V'.toSubgroup.map P.toSubgroup.subtype : Subgroup Γ) : Set Γ) :=
    P.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V'.isOpen
  have : Finite (Γ ⧸ V'.toSubgroup.map P.toSubgroup.subtype) :=
    Subgroup.quotient_finite_of_isOpen _ hopen
  have : (V'.toSubgroup.map P.toSubgroup.subtype).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  { toSubgroup := (V'.toSubgroup.map P.toSubgroup.subtype).normalCore
    isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hopen))
    isNormal' := Subgroup.normalCore_normal _ }

theorem coreLevel_le (V' : OpenNormalSubgroup P.toSubgroup) :
    (coreLevel P V').toSubgroup ≤ P.toSubgroup := fun _ hx ↦
  Subgroup.map_subtype_le _ (Subgroup.normalCore_le _ hx)

theorem mem_of_mem_coreLevel (V' : OpenNormalSubgroup P.toSubgroup) (x : P.toSubgroup)
    (hx : (x : Γ) ∈ (coreLevel P V').toSubgroup) : x ∈ V'.toSubgroup := by
  obtain ⟨y, hy, hyx⟩ := Subgroup.normalCore_le _ hx
  exact (Subtype.ext hyx : y = x) ▸ hy

variable {R : Type} [CommRing R]

/-- The fibre of a measure over the coset `c`, translated into `P`:
`μ ↦ (x ↦ γ⁻¹ x)_* (μ|_{γP})` for `γ = c.out`. -/
def fibrePush (c : Γ ⧸ P.toSubgroup) :
    completedGroupAlgebra R Γ →ₗ[R] completedGroupAlgebra R P.toSubgroup :=
  pushOf (f := fibreMap P c) (P := fun x ↦ (x : Γ ⧸ P.toSubgroup) = c) fun V' ↦
    ⟨coreLevel P V', isPushLevel_fibreMap P c (coreLevel_le P V') (mem_of_mem_coreLevel P V')⟩

/-- The fibre at a level `N = N'` inside `P`: the mass of `y` is the mass of `γ y`. -/
theorem coeff_proj_fibrePush (c : Γ ⧸ P.toSubgroup) {N : OpenNormalSubgroup Γ}
    {N' : OpenNormalSubgroup P.toSubgroup}
    (hN : N.toSubgroup = N'.toSubgroup.map P.toSubgroup.subtype)
    (μ : completedGroupAlgebra R Γ) (y : P.toSubgroup ⧸ N'.toSubgroup) :
    (proj R _ N' (fibrePush P c μ)).coeff y =
      (proj R Γ N μ).coeff ((c.out : Γ ⧸ N.toSubgroup) * levelEmb P.toSubgroup hN y) := by
  classical
  have hNP : N.toSubgroup ≤ P.toSubgroup := by rw [hN]; exact Subgroup.map_subtype_le _
  have hmem (x : P.toSubgroup) (hx : (x : Γ) ∈ N.toSubgroup) : x ∈ N'.toSubgroup := by
    rw [hN] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact (Subtype.ext hzx : z = x) ▸ hz
  have h := isPushLevel_fibreMap P c hNP hmem
  let _ := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
  rw [fibrePush, proj_pushOf _ h, MeasurePush.pushLevel, MeasurePush.coeff_levelMap]
  induction y using QuotientGroup.induction_on with
  | H p =>
  have key (g : Γ) : ((g : Γ ⧸ P.toSubgroup) = c ∧
      ((fibreMap P c g : P.toSubgroup) : P.toSubgroup ⧸ N'.toSubgroup) = p) ↔
      (g : Γ ⧸ N.toSubgroup) = (c.out : Γ ⧸ N.toSubgroup) * levelEmb P.toSubgroup hN p := by
    simp only [QuotientGroup.map_mk, Subgroup.coe_subtype, ← QuotientGroup.mk_mul,
      QuotientGroup.eq]
    constructor
    · rintro ⟨hg, hp⟩
      have h' := Subgroup.mem_map_of_mem P.toSubgroup.subtype hp
      rw [← hN] at h'
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
        coe_fibreMap_of_eq P hg] at h'
      convert h' using 1
      group
    · intro hg
      have hgP : g⁻¹ * c.out ∈ P.toSubgroup := by
        have := P.toSubgroup.mul_mem (hNP hg) (P.toSubgroup.inv_mem p.2)
        simpa [mul_assoc] using this
      have hgc : (g : Γ ⧸ P.toSubgroup) = c := by
        rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]
        exact hgP
      refine ⟨hgc, ?_⟩
      apply hmem
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_fibreMap_of_eq P hgc]
      convert hg using 1
      group
  have hvec (a : Γ ⧸ N.toSubgroup) :
      (MeasurePush.pushVec (R := R) (fibreMap P c) (fun x ↦ (x : Γ ⧸ P.toSubgroup) = c) N' N
        a).coeff (p : P.toSubgroup ⧸ N'.toSubgroup) =
      if a = (c.out : Γ ⧸ N.toSubgroup) * levelEmb P.toSubgroup hN p then 1 else 0 := by
    induction a using QuotientGroup.induction_on with
    | H g =>
    rw [MeasurePush.pushVec_mk h g]
    by_cases hg : (g : Γ ⧸ P.toSubgroup) = c
    · simp only [hg, ↓reduceIte, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr (by simpa [hg] using key g) rfl rfl
    · have hc' : ¬ (g : Γ ⧸ N.toSubgroup) =
          (c.out : Γ ⧸ N.toSubgroup) * levelEmb P.toSubgroup hN p :=
        fun h' ↦ hg ((key g).mpr h').1
      simp only [hg, hc', ↓reduceIte]
      rfl
  simp only [hvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Fibre

section Pieces

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  (φ : G →ₜ* Γ) (P : OpenNormalSubgroup Γ)

/-- The action of `U = φ⁻¹(P)` on the fibre over `c`, moved to `P`: `u ↦ γ⁻¹ φ(u) γ` for
`γ = c.out`. -/
def fibreAction (c : Γ ⧸ P.toSubgroup) : P.toSubgroup.comap φ.toMonoidHom →ₜ* P.toSubgroup where
  toFun u := ⟨c.out⁻¹ * φ u * c.out, conj_out_mem P c u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]; group)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

omit [IsTopologicalGroup G] [CompactSpace Γ] in
theorem coe_fibreAction (c : Γ ⧸ P.toSubgroup) (u : P.toSubgroup.comap φ.toMonoidHom) :
    (fibreAction φ P c u : Γ) = c.out⁻¹ * φ u * c.out := rfl

variable {R : Type} [CommRing R]

omit [IsTopologicalGroup G] in
/-- The fibre over `c` intertwines the action of `u ∈ φ⁻¹(P)` with that of `γ⁻¹ φ(u) γ`. -/
theorem fibrePush_of_mul (c : Γ ⧸ P.toSubgroup) (u : P.toSubgroup.comap φ.toMonoidHom)
    (μ : completedGroupAlgebra R Γ) :
    fibrePush P c (of R Γ (φ u) * μ) =
      of R P.toSubgroup (fibreAction φ P c u) * fibrePush P c μ :=
  pushOf_of_mul _ _ _ (fun g ↦ fibreMap_mul P c u.2 g) (fun g ↦ by
    change ((φ u * g : Γ) : Γ ⧸ P.toSubgroup) = c ↔ (g : Γ ⧸ P.toSubgroup) = c
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (φ u : Γ)).mpr u.2, one_mul]) μ

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (A : G →* Matrix (Fin d) (Fin d) ℤ_[p])
  [CompactSpace P.toSubgroup]

local notation "U" => P.toSubgroup.comap φ.toMonoidHom

/-- The fibre over `c` of the twisted completed group ring, as a map of representations of
`U = φ⁻¹(P)`. -/
def fibreHom (c : Γ ⧸ P.toSubgroup) :
    TopRep.res (Standard.permRep.subtypeHom U : U →* G) (twist A (completed p φ)) ⟶
      twist (A.comp (U).subtype) (completed p (fibreAction φ P c)) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun i ↦
          (⟨fibrePush P c, continuous_pushOf _⟩ :
            completedGroupAlgebra ℤ_[p] Γ →L[ℤ_[p]] completedGroupAlgebra ℤ_[p] P.toSubgroup).comp
            (ContinuousLinearMap.proj i)
      isIntertwining' := fun u ↦ ContinuousLinearMap.ext
        fun (y : Fin d → completedGroupAlgebra ℤ_[p] Γ) ↦ funext fun i ↦ by
        change fibrePush P c (∑ j, A (u : G) i j • (of ℤ_[p] Γ (φ u) * y j)) =
          ∑ j, A (u : G) i j • (of ℤ_[p] P.toSubgroup (fibreAction φ P c u) * fibrePush P c (y j))
        simp only [map_sum, map_smul, fibrePush_of_mul] }

/-- The fibre over `c` at the finite level `L = M`: `μ ↦ (y ↦ μ (γ y))`. -/
def fibreLevel (c : Γ ⧸ P.toSubgroup) {L : OpenNormalSubgroup Γ}
    {M : OpenNormalSubgroup P.toSubgroup}
    (hLM : L.toSubgroup = M.toSubgroup.map P.toSubgroup.subtype) :
    ((Γ ⧸ L.toSubgroup) → ℚ_[p]) →L[ℚ_[p]] ((P.toSubgroup ⧸ M.toSubgroup) → ℚ_[p]) :=
  ContinuousLinearMap.pi fun y ↦
    ContinuousLinearMap.proj ((c.out : Γ ⧸ L.toSubgroup) * levelEmb P.toSubgroup hLM y)

/-- The fibre over `c` of the twisted functions on `Γ ⧸ L`, as a map of representations of
`U = φ⁻¹(P)`. -/
def fibreLevelHom (c : Γ ⧸ P.toSubgroup) {L : OpenNormalSubgroup Γ}
    {M : OpenNormalSubgroup P.toSubgroup}
    (hLM : L.toSubgroup = M.toSubgroup.map P.toSubgroup.subtype) :
    TopRep.res (Standard.permRep.subtypeHom U : U →* G)
        (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ L)) ⟶
      twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp (A.comp (U).subtype))
        (finiteLevel p (fibreAction φ P c) M) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun i ↦ (fibreLevel P (p := p) c hLM).comp
          (ContinuousLinearMap.proj i)
      isIntertwining' := fun u ↦ ContinuousLinearMap.ext
        fun (y : Fin d → (Γ ⧸ L.toSubgroup) → ℚ_[p]) ↦ funext fun i ↦ by
        change fibreLevel P c hLM (∑ j, algebraMap ℤ_[p] ℚ_[p] (A (u : G) i j) •
            fun x ↦ y j (((φ u : Γ) : Γ ⧸ L.toSubgroup)⁻¹ * x)) =
          ∑ j, algebraMap ℤ_[p] ℚ_[p] (A (u : G) i j) •
            fun z ↦ fibreLevel P c hLM (y j)
              (((fibreAction φ P c u : P.toSubgroup) : P.toSubgroup ⧸ M.toSubgroup)⁻¹ * z)
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        refine congrArg _ (funext fun z ↦ ?_)
        change y j (((φ u : Γ) : Γ ⧸ L.toSubgroup)⁻¹ *
              ((c.out : Γ ⧸ L.toSubgroup) * levelEmb P.toSubgroup hLM z)) =
            y j ((c.out : Γ ⧸ L.toSubgroup) * levelEmb P.toSubgroup hLM
              (((fibreAction φ P c u : P.toSubgroup) : P.toSubgroup ⧸ M.toSubgroup)⁻¹ * z))
        congr 1
        rw [map_mul, map_inv, QuotientGroup.map_mk, Subgroup.coe_subtype, coe_fibreAction,
          ← mul_assoc, ← mul_assoc]
        congr 1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_inv_rev, mul_inv_rev,
          QuotientGroup.mk_inv]
        group }

omit [IsTopologicalGroup G] in
/-- The fibres commute with specialization. -/
theorem fibre_specialize (c : Γ ⧸ P.toSubgroup) {L : OpenNormalSubgroup Γ}
    {M : OpenNormalSubgroup P.toSubgroup}
    (hLM : L.toSubgroup = M.toSubgroup.map P.toSubgroup.subtype)
    (y : Fin d → completedGroupAlgebra ℤ_[p] Γ) :
    twistMap (A.comp (U).subtype) (specialize p (fibreAction φ P c) M) ((fibreHom φ P A c).hom y) =
      (fibreLevelHom φ P A c hLM).hom (twistMap A (specialize p φ L) y) := by
  funext i z
  change algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] _ M (fibrePush P c (y i))).coeff z) =
    algebraMap ℤ_[p] ℚ_[p] ((proj ℤ_[p] Γ L (y i)).coeff
      ((c.out : Γ ⧸ L.toSubgroup) * levelEmb P.toSubgroup hLM z))
  rw [coeff_proj_fibrePush P c hLM]

end Pieces

section Coordinates

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  (φ : G →ₜ* Γ) (P : OpenNormalSubgroup Γ)

/-- The trace on `P` of a level of `Γ`. -/
def traceLevel (N : OpenNormalSubgroup Γ) : OpenNormalSubgroup P.toSubgroup where
  toSubgroup := N.toSubgroup.comap P.toSubgroup.subtype
  isOpen' := N.isOpen.preimage continuous_subtype_val
  isNormal' := inferInstanceAs (N.toSubgroup.comap P.toSubgroup.subtype).Normal

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem map_traceLevel {N : OpenNormalSubgroup Γ} (hN : N ≤ P) :
    N.toSubgroup = (traceLevel P N).toSubgroup.map P.toSubgroup.subtype :=
  (Subgroup.map_comap_eq_self (by rw [Subgroup.range_subtype]; exact fun x hx ↦ hN hx)).symm

variable {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] [Fintype ι]
  {c : κ → Γ ⧸ P.toSubgroup} {t : ι → G}

omit [IsTopologicalGroup G] in
/-- **The orbit decomposition of the completed group ring.** If `c` represents the orbits of
`G` on `Γ ⧸ P` and `t` the right cosets of `φ⁻¹(P)`, then `μ ↦ (fibre over c k of φ(t j) μ)`
identifies `R[[Γ]]` with `∏_{k,j} R[[P]]`. -/
theorem bijective_fibrePush
    (hc : ∀ q, ∃! k, q * (c k)⁻¹ ∈ orbitImage φ.toMonoidHom P.toSubgroup)
    (ht : ∀ g, ∃! j, g * (t j)⁻¹ ∈ P.toSubgroup.comap φ.toMonoidHom) :
    Function.Bijective fun (μ : completedGroupAlgebra R Γ) (k : κ) (j : ι) ↦
      fibrePush P (c k) (of R Γ (φ (t j)) * μ) := by
  have hγ (k : κ) : (((c k).out : Γ) : Γ ⧸ P.toSubgroup) = c k := QuotientGroup.out_eq' _
  constructor
  · intro μ μ' h
    have hlev (N : OpenNormalSubgroup Γ) (hN : N ≤ P) : proj R Γ N μ = proj R Γ N μ' := by
      have hb := bijective_levelIndex hc ht hγ (map_traceLevel P hN)
      ext z
      obtain ⟨⟨k, j, y⟩, rfl⟩ := hb.2 z
      have := congrArg (fun ν ↦ (proj R _ (traceLevel P N) ν).coeff y)
        (congrFun (congrFun h k) j)
      simp only [coeff_proj_fibrePush P (c k) (map_traceLevel P hN),
        IntegralMeasure.coeff_leftTranslate] at this
      exact this
    exact IntegralMeasure.ext_of_cofinal (fun N : {N : OpenNormalSubgroup Γ // N ≤ P} ↦ N.1)
      (fun V ↦ ⟨⟨V ⊓ P, inf_le_right⟩, inf_le_left⟩) fun N ↦ hlev N.1 N.2
  · intro ν
    have hsub : Continuous P.toSubgroup.subtype := continuous_subtype_val
    refine ⟨∑ x : κ × ι, of R Γ ((φ (t x.2))⁻¹ * (c x.1).out) *
      completedGroupAlgebra.map R P.toSubgroup.subtype hsub (ν x.1 x.2), ?_⟩
    funext k' j'
    refine IntegralMeasure.ext_of_cofinal
      (fun N : {N : OpenNormalSubgroup Γ // N ≤ P} ↦ traceLevel P N.1)
      (fun V' ↦ ⟨⟨coreLevel P V', fun x hx ↦ coreLevel_le P V' hx⟩,
        fun x hx ↦ mem_of_mem_coreLevel P V' x hx⟩) fun N ↦ ?_
    obtain ⟨N, hN⟩ := N
    have hNN := map_traceLevel P hN
    have hb : Function.Bijective fun x : κ × ι × (P.toSubgroup ⧸ (traceLevel P N).toSubgroup) ↦
        ((φ (t x.2.1) : Γ ⧸ N.toSubgroup))⁻¹ *
          (((c x.1).out : Γ ⧸ N.toSubgroup) * levelEmb P.toSubgroup hNN x.2.2) :=
      bijective_levelIndex hc ht hγ hNN
    ext y
    simp only [coeff_proj_fibrePush P (c k') hNN, IntegralMeasure.coeff_leftTranslate, map_sum,
      MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (k', j')]
    · rw [completedGroupAlgebra.proj_map_of_le R _ hsub (traceLevel P N) N le_rfl]
      change Finsupp.mapDomain (levelEmb P.toSubgroup hNN) _ _ = _
      convert Finsupp.mapDomain_apply_of_injective (levelEmb_injective hNN) _ y using 2
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      group
    · rintro ⟨k, j⟩ _ hkj
      rw [completedGroupAlgebra.proj_map_of_le R _ hsub (traceLevel P N) N le_rfl]
      change Finsupp.mapDomain (levelEmb P.toSubgroup hNN) _ _ = _
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨w, hw⟩
      apply hkj
      have := @hb.1 (k, j, w) (k', j', y) (by
        simp only
        rw [hw, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        group)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.1]
    · simp

end Coordinates

section Mixing

variable {R M N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {d : ℕ}

theorem sum_smul_sum_smul (A B : Matrix (Fin d) (Fin d) R)
    (h : A * B = 1) (v : Fin d → N) (i : Fin d) :
    ∑ l, A i l • ∑ m, B l m • v m = v i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Coordinatewise bijections stay bijective after an invertible matrix acts on each block. -/
theorem bijective_mix {κ ι : Type*} (Φ : M → κ → ι → N) (hΦ : Function.Bijective Φ)
    (A B : ι → Matrix (Fin d) (Fin d) R) (hAB : ∀ j, A j * B j = 1)
    (hBA : ∀ j, B j * A j = 1) :
    Function.Bijective fun (y : Fin d → M) (k : κ) (j : ι) (i : Fin d) ↦
      ∑ l, A j i l • Φ (y l) k j := by
  constructor
  · intro y y' h
    funext l
    apply hΦ.1
    funext k j
    rw [← sum_smul_sum_smul (B j) (A j) (hBA j) (fun m ↦ Φ (y m) k j) l,
      ← sum_smul_sum_smul (B j) (A j) (hBA j) (fun m ↦ Φ (y' m) k j) l]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrFun (congrFun (congrFun h k) j) i)
  · intro w
    refine ⟨fun l ↦ Function.surjInv hΦ.2 fun k j ↦ ∑ i, B j l i • w k j i, ?_⟩
    funext k j i
    simp only [Function.surjInv_eq hΦ.2]
    exact sum_smul_sum_smul (A j) (B j) (hAB j) (w k j) i

omit [AddCommGroup N] in
/-- Precomposition with a bijection `κ × ι × Z → X`, curried, is bijective. -/
theorem bijective_comp_curry {κ ι Z X : Type*} (β : κ × ι × Z → X) (hβ : Function.Bijective β) :
    Function.Bijective fun (μ : X → N) (k : κ) (j : ι) (z : Z) ↦ μ (β (k, j, z)) := by
  let e := Equiv.ofBijective β hβ
  constructor
  · intro μ μ' h
    funext x
    obtain ⟨⟨k, j, z⟩, rfl⟩ := hβ.2 x
    exact congrFun (congrFun (congrFun h k) j) z
  · intro ν
    refine ⟨fun x ↦ ν (e.symm x).1 (e.symm x).2.1 (e.symm x).2.2, ?_⟩
    funext k j z
    have : e.symm (β (k, j, z)) = (k, j, z) := e.symm_apply_apply (k, j, z)
    simp only [this]

end Mixing

section Main

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.209–216): over the orbits of `G` on
`Γ ⧸ P`, the cohomology with coefficients in `ℤ_p[[Γ]] ⊗ V` and in `ℚ_p[Γ/L] ⊗ V` splits by
Shapiro's lemma into the cohomology of `φ⁻¹(P)` with coefficients in `ℤ_p[[P]] ⊗ V` and
`ℚ_p[P/M] ⊗ V`, compatibly with specialization. So do the quotients by the specialized
integral classes. -/
theorem exists_specializationQuotient_equiv_pi [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] (φ : G →ₜ* Γ) (A : G →* Matrix (Fin d) (Fin d) ℤ_[p])
    (P : OpenNormalSubgroup Γ) [CompactSpace P.toSubgroup] :
    ∃ (m : ℕ) (ψ : Fin m → (P.toSubgroup.comap φ.toMonoidHom →ₜ* P.toSubgroup)),
      ∀ (M : OpenNormalSubgroup P.toSubgroup) (L : OpenNormalSubgroup Γ),
        L.toSubgroup = M.toSubgroup.map P.toSubgroup.subtype → ∀ i : ℕ,
        Nonempty (CohomologySpecializationQuotient (twistMap A (specialize p φ L))
            (twistMap_equivariant A (specialize p φ L) (specialize_equivariant p φ L)) i ≃ₗ[ℚ_[p]]
          ∀ k, CohomologySpecializationQuotient
            (twistMap (A.comp (P.toSubgroup.comap φ.toMonoidHom).subtype)
              (specialize p (ψ k) M))
            (twistMap_equivariant _ _ (specialize_equivariant p (ψ k) M)) i) := by
  classical
  have hUo : IsOpen ((P.toSubgroup.comap φ.toMonoidHom : Subgroup G) : Set G) :=
    P.isOpen.preimage φ.continuous
  have : Finite (G ⧸ P.toSubgroup.comap φ.toMonoidHom) := Subgroup.quotient_finite_of_isOpen _ hUo
  have : (P.toSubgroup.comap φ.toMonoidHom).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, c, hc⟩ := exists_rightTransversal_fin (orbitImage φ.toMonoidHom P.toSubgroup)
  obtain ⟨r, t, ht⟩ := exists_rightTransversal_fin (P.toSubgroup.comap φ.toMonoidHom)
  refine ⟨m, fun k ↦ fibreAction φ P (c k), fun M L hLM i ↦ ?_⟩
  have hγ (k : Fin m) : (((c k).out : Γ) : Γ ⧸ P.toSubgroup) = c k := QuotientGroup.out_eq' _
  -- the matrices `A (t j)` are invertible
  have hAinv (j : Fin r) : A (t j) * A (t j)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinvA (j : Fin r) : A (t j)⁻¹ * A (t j) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  -- the integral coordinates
  let Yi := twist A (completed p φ)
  let πi := fun k : Fin m ↦ fibreHom φ P A (c k)
  let Ei : (Fin d → completedGroupAlgebra ℤ_[p] Γ) →L[ℤ_[p]]
      ((k : Fin m) → Fin r → Fin d → completedGroupAlgebra ℤ_[p] P.toSubgroup) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun j ↦
      (πi k).hom.toContinuousLinearMap.comp (Yi.ρ (t j))
  have hEi : ⇑Ei = fun y k j i ↦ ∑ l, A (t j) i l •
      fibrePush P (c k) (of ℤ_[p] Γ (φ (t j)) * y l) := by
    funext y k j i
    change fibrePush P (c k) (∑ l, A (t j) i l • (of ℤ_[p] Γ (φ (t j)) * y l)) = _
    simp only [map_sum, map_smul]
  have hbi : Function.Bijective Ei := by
    rw [hEi]
    exact bijective_mix _ (bijective_fibrePush φ P hc ht) (fun j ↦ A (t j)) (fun j ↦ A (t j)⁻¹)
      hAinv hinvA
  have : CompactSpace (Fin d → completedGroupAlgebra ℤ_[p] Γ) := inferInstance
  let hhi := Ei.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ei hbi)
  let ei : Yi.V ≃L[ℤ_[p]] ((k : Fin m) → Fin r → (twist (A.comp
      (P.toSubgroup.comap φ.toMonoidHom).subtype) (completed p (fibreAction φ P (c k)))).V) :=
    { toFun := Ei
      invFun := hhi.symm
      map_add' := map_add Ei
      map_smul' := map_smul Ei
      left_inv := fun x ↦ hhi.symm_apply_apply x
      right_inv := fun x ↦ hhi.apply_symm_apply x
      continuous_toFun := Ei.continuous
      continuous_invFun := hhi.symm.continuous }
  have hSi := Standard.bijective_map_pi_of_coinduced _ hUo t ht Yi _ πi ei (fun _ _ _ ↦ rfl) i
  -- the finite-level coordinates
  let A' := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A
  let Yf := twist A' (finiteLevel p φ L)
  let πf := fun k : Fin m ↦ fibreLevelHom φ P A (c k) hLM
  let Ef : (Fin d → (Γ ⧸ L.toSubgroup) → ℚ_[p]) →ₗ[ℚ_[p]]
      ((k : Fin m) → Fin r → Fin d → (P.toSubgroup ⧸ M.toSubgroup) → ℚ_[p]) :=
    LinearMap.pi fun k ↦ LinearMap.pi fun j ↦
      ((πf k).hom.toContinuousLinearMap.comp (Yf.ρ (t j))).toLinearMap
  have hEf : ⇑Ef = fun y k j i ↦ ∑ l, A' (t j) i l • fun z : P.toSubgroup ⧸ M.toSubgroup ↦
      y l (((φ (t j) : Γ) : Γ ⧸ L.toSubgroup)⁻¹ *
        (((c k).out : Γ ⧸ L.toSubgroup) * levelEmb P.toSubgroup hLM z)) := by
    funext y k j i z
    change (∑ l, A' (t j) i l • fun x ↦ y l (((φ (t j) : Γ) : Γ ⧸ L.toSubgroup)⁻¹ * x))
      ((c k).out * levelEmb P.toSubgroup hLM z) = _
    simp only [Finset.sum_apply, Pi.smul_apply]
  have hbf : Function.Bijective Ef := by
    rw [hEf]
    refine bijective_mix _ (bijective_comp_curry (N := ℚ_[p]) _
      (bijective_levelIndex hc ht hγ hLM)) (fun j ↦ A' (t j)) (fun j ↦ A' (t j)⁻¹) ?_ ?_
    · intro j; rw [← map_mul, mul_inv_cancel, map_one]
    · intro j; rw [← map_mul, inv_mul_cancel, map_one]
  let ef : Yf.V ≃L[ℚ_[p]] ((k : Fin m) → Fin r →
      (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp
        (A.comp (P.toSubgroup.comap φ.toMonoidHom).subtype))
          (finiteLevel p (fibreAction φ P (c k)) M)).V) :=
    (LinearEquiv.ofBijective Ef hbf).toContinuousLinearEquiv
  have hSf := Standard.bijective_map_pi_of_coinduced _ hUo t ht Yf _ πf ef (fun _ _ _ ↦ rfl) i
  -- compare the quotients
  let α := LinearEquiv.ofBijective (LinearMap.pi fun k ↦ (ContinuousCohomology.map
    (Standard.permRep.subtypeHom (P.toSubgroup.comap φ.toMonoidHom)) (πf k) i).hom.toLinearMap)
    (by exact hSf)
  refine nonempty_quotient_span_equiv_pi _ _ α _ hSi.2 fun x k ↦ ?_
  exact (cohomologySpecialization_map (Standard.permRep.subtypeHom _) _ _ (πi k) (πf k) _ _
    (fibre_specialize φ P A (c k) hLM) i x).symm

end Main

end SectionConjecture.PartI.Approximation
