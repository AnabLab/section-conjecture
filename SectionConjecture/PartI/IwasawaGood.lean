import SectionConjecture.PartI.NatOperator
import SectionConjecture.PartI.PadicIntLevels
import SectionConjecture.Standard.UniformIwasawa
import SectionConjecture.Foundations.UniformGroups
import Mathlib.GroupTheory.PGroup

/-!
# The Iwasawa algebra of a pro-`p` group as coefficient ring

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–231). For a pro-`p` group `Γ` the
completed group algebra `Λ = ℤ_p[[Γ]]` is local with residue field `𝔽_p`: every nonzero finite
discrete `p`-primary `Λ`-module contains `𝔽_p` (`hasSimple_residue`), because a finite `p`-group
acting on a nonzero `𝔽_p`-vector space has a nonzero fixed vector. If `Γ` has a countable basis
of open normal subgroups, `Λ` is a good module over itself (`isGood_self`): the kernels of the
reductions to `(ℤ/p^m)[Γ/U_m]` form a basis of neighbourhoods of zero.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology PadicInt
open TauCeti.completedGroupAlgebra (of proj)

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ]

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

section Residue

variable (p Γ) in
/-- The residue map `Λ → 𝔽_p`: augmentation followed by reduction modulo `p`. -/
def residue : Λ →+* ZMod p :=
  PadicInt.toZMod.comp (Standard.completedAugmentation ℤ_[p] Γ).toRingHom

theorem isLocallyConstant_toZMod : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun x ↦ ?_
  have : PadicInt.toZMod ⁻¹' {PadicInt.toZMod x} =
      (fun y ↦ y - x) ⁻¹' (RingHom.ker (toZModPow (p := p) 1) : Set ℤ_[p]) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZMod, ker_toZModPow, pow_one,
      maximalIdeal_eq_span_p]
  rw [this]
  exact (isOpen_ker_toZModPow 1).preimage (continuous_id.sub continuous_const)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem isLocallyConstant_residue : IsLocallyConstant (residue p Γ) :=
  isLocallyConstant_toZMod.comp_continuous (Standard.continuous_completedAugmentation _ _)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
@[simp] theorem residue_of (γ : Γ) : residue p Γ (of ℤ_[p] Γ γ) = 1 := by
  simp [residue]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
@[simp] theorem residue_algebraMap (c : ℤ_[p]) :
    residue p Γ (algebraMap ℤ_[p] Λ c) = PadicInt.toZMod c := by
  simp [residue]

omit [Fact p.Prime] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- The residue field `𝔽_p` as a discrete `Λ`-module. -/
def Kp (p : ℕ) (_Γ : Type) : Type := ZMod p

instance : AddCommGroup (Kp p Γ) := inferInstanceAs (AddCommGroup (ZMod p))
instance : TopologicalSpace (Kp p Γ) := ⊥
instance : DiscreteTopology (Kp p Γ) := ⟨rfl⟩
instance : Finite (Kp p Γ) := inferInstanceAs (Finite (ZMod p))
instance : Nontrivial (Kp p Γ) := inferInstanceAs (Nontrivial (ZMod p))
instance : Module Λ (Kp p Γ) := Module.compHom (ZMod p) (residue p Γ)
instance : IsTopologicalAddGroup (Kp p Γ) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

omit [Fact p.Prime] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- The residue of an element of `𝔽_p`, as a natural number below `p`. -/
def Kp.val (x : Kp p Γ) : ℕ := ZMod.val (n := p) x

omit [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem Kp.val_add (x y : Kp p Γ) : Kp.val (x + y) = (Kp.val x + Kp.val y) % p :=
  ZMod.val_add (n := p) x y

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem Kp.val_smul (r : Λ) (x : Kp p Γ) :
    Kp.val (r • x) = ((residue p Γ r).val * Kp.val x) % p :=
  ZMod.val_mul (n := p) _ _

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem smul_Kp (r : Λ) (x : Kp p Γ) :
    r • x = ((residue p Γ r * (show ZMod p from x) : ZMod p) : Kp p Γ) := rfl

instance : ContinuousSMul Λ (Kp p Γ) := ⟨by
  have h1 : IsLocallyConstant fun x : Λ × Kp p Γ ↦ residue p Γ x.1 :=
    isLocallyConstant_residue.comp_continuous continuous_fst
  have h2 : IsLocallyConstant fun x : Λ × Kp p Γ ↦ x.2 :=
    (IsLocallyConstant.of_discrete (fun x : Kp p Γ ↦ x)).comp_continuous continuous_snd
  exact ((h1.prodMk h2).comp fun x : ZMod p × Kp p Γ ↦
    ((x.1 * (show ZMod p from x.2) : ZMod p) : Kp p Γ)).continuous⟩

/-- The residue map, as a continuous surjection of `Λ`-modules. -/
def residueL : Λ →L[Λ] Kp p Γ where
  toFun r := (residue p Γ r : ZMod p)
  map_add' r s := map_add (residue p Γ) r s
  map_smul' r s := by
    change residue p Γ (r * s) = residue p Γ r * residue p Γ s
    exact map_mul _ _ _
  cont := isLocallyConstant_residue.continuous

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem residueL_surjective : Function.Surjective (residueL : Λ →L[Λ] Kp p Γ) := fun x ↦
  ⟨algebraMap ℤ_[p] Λ ((show ZMod p from x).val : ℤ_[p]), by
    change residue p Γ _ = (show ZMod p from x)
    rw [residue_algebraMap, map_natCast]
    exact ZMod.natCast_zmod_val _⟩

end Residue

section Simple

variable {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
  [Module (completedGroupAlgebra ℤ_[p] Γ) Q]
  [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) Q]

omit [Fact p.Prime] [TopologicalSpace Q] [DiscreteTopology Q] in
private theorem nsmul_mod {q : Q} (hq : p • q = 0) (n : ℕ) : n • q = (n % p) • q := by
  have h : (p * (n / p)) • q = 0 := by rw [mul_nsmul, hq, nsmul_zero]
  conv_lhs => rw [← Nat.mod_add_div n p, add_nsmul, h, add_zero]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
private theorem algebraMap_smul {q : Q} (hq : p • q = 0) (c : ℤ_[p]) :
    algebraMap ℤ_[p] Λ c • q = (PadicInt.toZMod c).val • q := by
  have hc : IsClosed {c : ℤ_[p] | algebraMap ℤ_[p] Λ c • q = (PadicInt.toZMod c).val • q} := by
    refine isClosed_eq ?_ ?_
    · have : Continuous (algebraMap ℤ_[p] Λ) := by
        rw [show (algebraMap ℤ_[p] Λ : ℤ_[p] → Λ) = fun c ↦ c • (1 : Λ) from
          funext Algebra.algebraMap_eq_smul_one]
        fun_prop
      fun_prop
    · exact (isLocallyConstant_toZMod.comp fun z : ZMod p ↦ z.val • q).continuous
  have hd : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆
      {c : ℤ_[p] | algebraMap ℤ_[p] Λ c • q = (PadicInt.toZMod c).val • q} := by
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, map_natCast, ZMod.val_natCast]
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mod hq n
  have := hc.closure_subset_iff.mpr hd
  rw [PadicInt.denseRange_natCast.closure_range] at this
  exact this (Set.mem_univ c)



omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
private theorem smul_eq_residue {q₀ : Q} (hq : p • q₀ = 0) (hfix : ∀ γ : Γ, of ℤ_[p] Γ γ • q₀ = q₀)
    (r : Λ) : r • q₀ = (residue p Γ r).val • q₀ := by
  set T := {r : Λ | r • q₀ = (residue p Γ r).val • q₀}
  have hc : IsClosed T := isClosed_eq (continuous_id.smul continuous_const)
    (isLocallyConstant_residue.comp fun z : ZMod p ↦ z.val • q₀).continuous
  have hS : (Submodule.span ℤ_[p] (Set.range (of ℤ_[p] Γ)) : Set Λ) ⊆ T := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      simp only [T, Set.mem_ofPred_eq, residue_of, ZMod.val_one, one_nsmul, hfix]
    | zero => simp [T]
    | add x y _ _ hx hy =>
      simp only [T, Set.mem_ofPred_eq] at hx hy ⊢
      rw [add_smul, hx, hy, map_add, ZMod.val_add, ← add_nsmul, nsmul_mod hq (_ + _)]
    | smul c x _ hx =>
      simp only [T, Set.mem_ofPred_eq] at hx ⊢
      have hq' : p • ((residue p Γ x).val • q₀) = 0 := by rw [smul_comm, hq, smul_zero]
      rw [Algebra.smul_def, mul_smul, hx, algebraMap_smul hq', map_mul, residue_algebraMap,
        ZMod.val_mul, ← nsmul_mod hq, mul_nsmul']
  have := hc.closure_subset_iff.mpr hS
  rw [(completedGroupAlgebra.dense_span_range_of ℤ_[p] Γ).closure_eq] at this
  exact this (Set.mem_univ r)

omit [CompactSpace Γ] in
/-- **`Λ` is local with residue field `𝔽_p`** (draft §5, Lemma 5.2, splitglobal.tex l.226–231):
every nonzero finite discrete `p`-primary `Λ`-module contains `𝔽_p`. The action of `Γ` on the
`p`-torsion factors through a finite `p`-group, which fixes a nonzero vector. -/
theorem hasSimple_residue (hΓ : IsProP p Γ) : HasSimple Λ p (Kp p Γ) := by
  intro Q _ _ _ _ _ _ _ hQ
  classical
  obtain ⟨n, hn⟩ := hQ
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  have hex : ∃ m, p ^ m • q = 0 := ⟨n, hn q⟩
  have hm0 : Nat.find hex ≠ 0 := fun h ↦ hq (by simpa [h] using Nat.find_spec hex)
  have hq1 : p ^ (Nat.find hex - 1) • q ≠ 0 :=
    Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos)
  have hpq1 : p • p ^ (Nat.find hex - 1) • q = 0 := by
    rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
    exact Nat.find_spec hex
  let S : AddSubgroup Q :=
    { carrier := {x | p • x = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [nsmul_add, hx, hy, add_zero]
      zero_mem' := by simp
      neg_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [smul_neg, hx, neg_zero] }
  have hS (r : Λ) (x : S) : r • (x : Q) ∈ S := by
    change p • r • (x : Q) = 0
    rw [smul_comm, x.2, smul_zero]
  have hinv (γ : Γ) (x : Q) : of ℤ_[p] Γ γ⁻¹ • of ℤ_[p] Γ γ • x = x := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hinv' (γ : Γ) (x : Q) : of ℤ_[p] Γ γ • of ℤ_[p] Γ γ⁻¹ • x = x := by
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  let ρ : Γ →* Equiv.Perm S :=
    { toFun γ :=
        { toFun x := ⟨of ℤ_[p] Γ γ • (x : Q), hS _ x⟩
          invFun x := ⟨of ℤ_[p] Γ γ⁻¹ • (x : Q), hS _ x⟩
          left_inv x := Subtype.ext (hinv γ x)
          right_inv x := Subtype.ext (hinv' γ x) }
      map_one' := Equiv.ext fun x ↦ Subtype.ext (by simp)
      map_mul' γ δ := Equiv.ext fun x ↦ Subtype.ext (by
        change of ℤ_[p] Γ (γ * δ) • (x : Q) = of ℤ_[p] Γ γ • of ℤ_[p] Γ δ • (x : Q)
        rw [map_mul, mul_smul]) }
  have hρ (γ : Γ) (x : S) : ((ρ γ x : S) : Q) = of ℤ_[p] Γ γ • (x : Q) := rfl
  have : Finite S := inferInstance
  have hker : IsOpen (ρ.ker : Set Γ) := by
    have : (ρ.ker : Set Γ) = ⋂ x : S, (fun γ ↦ of ℤ_[p] Γ γ • (x : Q)) ⁻¹' {(x : Q)} := by
      ext γ
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h x
        rw [← hρ, h]
        rfl
      · intro h
        exact Equiv.ext fun x ↦ Subtype.ext ((hρ γ x).trans (h x))
    rw [this]
    exact isOpen_iInter_of_finite fun x ↦ (isOpen_discrete _).preimage
      ((completedGroupAlgebra.continuous_of ℤ_[p] Γ).smul continuous_const)
  let V : OpenNormalSubgroup Γ := { toSubgroup := ρ.ker, isOpen' := hker }
  have hP : IsPGroup p (Γ ⧸ ρ.ker) := hΓ.2.2.2 V
  let _ : MulAction (Γ ⧸ ρ.ker) S := MulAction.compHom S (QuotientGroup.kerLift ρ)
  have hcard : p ∣ Nat.card S := by
    have h := addOrderOf_dvd_natCard (⟨_, hpq1⟩ : S)
    rwa [addOrderOf_eq_prime (Subtype.ext hpq1) (fun h ↦ hq1 (congrArg Subtype.val h))] at h
  have h0 : (0 : S) ∈ MulAction.fixedPoints (Γ ⧸ ρ.ker) S := by
    intro g
    induction g using QuotientGroup.induction_on with
    | H γ => exact Subtype.ext (smul_zero _)
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hcard h0
  have hfix (γ : Γ) : of ℤ_[p] Γ γ • (b : Q) = b := congrArg Subtype.val (hb (γ : Γ ⧸ ρ.ker))
  have hpb : p • (b : Q) = 0 := b.2
  have hb0' : (b : Q) ≠ 0 := fun h ↦ hb0 (Subtype.ext h.symm)
  let j : Kp p Γ →ₗ[Λ] Q :=
    { toFun x := Kp.val x • (b : Q)
      map_add' x y := by
        rw [Kp.val_add, ← nsmul_mod hpb, add_nsmul]
      map_smul' r x := by
        simp only [RingHom.id_apply]
        rw [Kp.val_smul, ← nsmul_mod hpb, smul_comm r, smul_eq_residue hpb hfix, mul_nsmul',
          smul_comm (Kp.val x)] }
  refine ⟨j, (injective_iff_map_eq_zero j).mpr fun x hx ↦ ?_⟩
  change Kp.val x • (b : Q) = 0 at hx
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero hx
  rw [addOrderOf_eq_prime hpb hb0'] at h1
  have h2 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
  exact (ZMod.val_eq_zero (n := p) x).mp h2

end Simple

section Good

variable (U : ℕ → OpenNormalSubgroup Γ)

/-- The reduction `Λ → (ℤ/p^m)[Γ/U_m]`. -/
def levelRed (m : ℕ) :
    completedGroupAlgebra ℤ_[p] Γ →+* MonoidAlgebra (ZMod (p ^ m)) (Γ ⧸ (U m).toSubgroup) :=
  (MonoidAlgebra.mapRingHom _ (toZModPow m)).comp (proj ℤ_[p] Γ (U m)).toRingHom

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem levelRed_eq_zero_iff (m : ℕ) (r : Λ) :
    levelRed U m r = 0 ↔ ∀ x, toZModPow m ((proj ℤ_[p] Γ (U m) r).coeff x) = 0 := by
  rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
  simp [levelRed, Finsupp.ext_iff, MonoidAlgebra.coeff_mapRingHom]

theorem isOpen_ker_levelRed (m : ℕ) :
    IsOpen (RingHom.ker (levelRed (p := p) U m) : Set (completedGroupAlgebra ℤ_[p] Γ)) := by
  have : Finite (Γ ⧸ (U m).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (U m).isOpen
  have : (RingHom.ker (levelRed (p := p) U m) : Set (completedGroupAlgebra ℤ_[p] Γ)) =
      ⋂ x, (fun r ↦ (proj ℤ_[p] Γ (U m) r).coeff x) ⁻¹'
      (RingHom.ker (toZModPow (p := p) m) : Set ℤ_[p]) := by
    ext r
    simp [levelRed_eq_zero_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun x ↦ (isOpen_ker_toZModPow m).preimage
    (completedGroupAlgebra.continuous_coeff_proj _ _ _ x)

/-- The basis of neighbourhoods of zero: the intersection of the kernels of the first
reductions. -/
def levelFiltration (k : ℕ) : Submodule Λ Λ :=
  ⨅ m : Fin (k + 1), RingHom.ker (levelRed (p := p) U m)

/-- **`Λ` is a good module over itself** (draft §5, Lemma 5.2, splitglobal.tex l.226–231) for a
sequence of open normal subgroups that is eventually inside every open normal subgroup. -/
theorem isGood_self (hU : ∀ V : OpenNormalSubgroup Γ, ∃ j, ∀ j' ≥ j, U j' ≤ V) :
    IsGood Λ p Λ := by
  refine ⟨inferInstance, inferInstance, levelFiltration U, ?_, fun k ↦ ?_, fun k l hkl ↦ ?_,
    ?_, fun k ↦ ⟨k, fun r ↦ ?_⟩⟩
  · refine eq_top_iff.mpr fun r _ ↦ Submodule.mem_iInf _ |>.mpr fun m ↦ ?_
    have hm : (m : ℕ) = 0 := by omega
    refine (levelRed_eq_zero_iff U m r).mpr fun x ↦ ?_
    have : Subsingleton (ZMod (p ^ (m : ℕ))) := by rw [hm, pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · rw [levelFiltration, Submodule.coe_iInf]
    exact isOpen_iInter_of_finite fun m ↦ isOpen_ker_levelRed U m
  · exact le_iInf fun m ↦ iInf_le (fun m : Fin (l + 1) ↦ (RingHom.ker (levelRed (p := p) U m) :
      Submodule Λ Λ)) ⟨m, by omega⟩
  · intro W hW
    let 𝓕 : Filter Λ := ⨅ k, Filter.principal (levelFiltration (p := p) U k : Set Λ)
    have hanti : Antitone (levelFiltration (p := p) U) := fun k l hkl ↦
      le_iInf fun m ↦ iInf_le (fun m : Fin (l + 1) ↦ (RingHom.ker (levelRed (p := p) U m) :
        Submodule Λ Λ)) ⟨m, by omega⟩
    have hdir : Directed (· ≥ ·) fun k ↦ Filter.principal (levelFiltration (p := p) U k : Set Λ) :=
      fun a b ↦ ⟨max a b, Filter.principal_mono.mpr (hanti (le_max_left _ _)),
        Filter.principal_mono.mpr (hanti (le_max_right _ _))⟩
    suffices h : 𝓕 ≤ 𝓝 0 by
      obtain ⟨k, hk⟩ := (Filter.mem_iInf_of_directed hdir _).mp (h hW)
      exact ⟨k, Filter.mem_principal.mp hk⟩
    rw [(completedGroupAlgebra.isInducing_coeffFamily ℤ_[p] Γ).nhds_eq_comap,
      ← Filter.map_le_iff_le_comap]
    refine tendsto_pi_nhds.mpr fun V ↦ tendsto_pi_nhds.mpr fun x ↦ ?_
    simp only [completedGroupAlgebra.coeffFamily_apply, map_zero, MonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply]
    intro W' hW'
    obtain ⟨m, hm⟩ := exists_ker_toZModPow_subset hW'
    obtain ⟨j, hj⟩ := hU V
    have hle : U (max m j) ≤ V := hj _ (le_max_right _ _)
    refine Filter.mem_iInf_of_mem (max m j) (Filter.mem_principal.mpr fun r hr ↦ hm ?_)
    have hr : levelRed U (max m j) r = 0 :=
      (Submodule.mem_iInf _).mp hr ⟨max m j, by omega⟩
    have h1 : proj ℤ_[p] Γ V r = MonoidAlgebra.mapDomainRingHom ℤ_[p]
        (TauCeti.QuotientGroup.mapOfLE hle) (proj ℤ_[p] Γ (U (max m j)) r) :=
      (completedGroupAlgebra.mapDomain_mapOfLE_proj hle r).symm
    have h2 : MonoidAlgebra.mapRingHom _ (toZModPow (p := p) m) (proj ℤ_[p] Γ V r) = 0 := by
      rw [h1, ← RingHom.comp_apply, MonoidAlgebra.mapRingHom_comp_mapDomainRingHom,
        RingHom.comp_apply, ← zmod_cast_comp_toZModPow m (max m j) (le_max_left _ _),
        MonoidAlgebra.mapRingHom_comp, RingHom.comp_apply]
      change MonoidAlgebra.mapDomainRingHom _ _ (MonoidAlgebra.mapRingHom _ _ (levelRed U _ r)) = 0
      rw [hr, map_zero, map_zero]
    have h3 := congrArg (fun y ↦ y.coeff x) h2
    simpa [MonoidAlgebra.coeff_mapRingHom] using h3
  · refine Submodule.mem_iInf _ |>.mpr fun m ↦ RingHom.mem_ker.mpr ?_
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m : ℕ))),
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega)), zero_smul]

end Good

end SectionConjecture.PartI.BoundedModel
