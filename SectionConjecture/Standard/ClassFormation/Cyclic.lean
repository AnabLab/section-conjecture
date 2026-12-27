import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.ShortExact
import SectionConjecture.Standard.ClassFormation.Devissage
import SectionConjecture.Standard.ClassFormation.Primary
import SectionConjecture.Standard.ClassFormation.Shapiro

/-! The trivial cyclic module in the Tate–Nakayama theorem (Milne, ADT I.1.8). -/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian Limits

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def cyclicReduction (n : ℕ) : trivialZ G ⟶ trivialZMod G n := by
  let f : ULift.{u} ℤ →+ ULift.{u} (ZMod n) :=
    { toFun := fun x ↦ ULift.up (x.down : ZMod n)
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp }
  exact ObjectProperty.homMk (Rep.ofHom ⟨f.toIntLinearMap, fun g ↦ by
    ext x
    simp⟩)

omit [IsTopologicalGroup G] in
private lemma cyclicReduction_apply (n : ℕ) (x : ULift.{u} ℤ) :
    (cyclicReduction (G := G) n).hom.hom x = ULift.up (x.down : ZMod n) := rfl

omit [IsTopologicalGroup G] in
private lemma nsmul_id_apply (n : ℕ) (x : ULift.{u} ℤ) :
    ((n • 𝟙 (trivialZ G)).hom.hom x).down = (n : ℤ) * x.down := by
  change n • x.down = (n : ℤ) * x.down
  rfl

private abbrev cyclicSequence (n : ℕ) : ShortComplex (DiscreteMod G) :=
  ShortComplex.mk (n • 𝟙 (trivialZ G)) (cyclicReduction n) (by
    apply ObjectProperty.hom_ext
    ext x
    change ((cyclicReduction (G := G) n).hom.hom
      ((n • 𝟙 (trivialZ G)).hom.hom x)).down = 0
    rw [cyclicReduction_apply, nsmul_id_apply]
    simp)

private lemma cyclicSequence_shortExact (n : ℕ) (hn : 0 < n) :
    (cyclicSequence (G := G) n).ShortExact := by
  let U := (smooth G).ι ⋙ Rep.RepToAction ℤ G ⋙ Action.forget (ModuleCat.{u} ℤ) G
  apply (ShortExact.shortExact_map_iff U).mp
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (cyclicReduction (G := G) n).hom.hom x = 0 ↔
      x ∈ Set.range ((n • 𝟙 (trivialZ G)).hom.hom)
    constructor
    · intro hx
      have hx' : (x.down : ZMod n) = 0 := congrArg ULift.down hx
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.down n).mp hx'
      refine ⟨ULift.up z, ?_⟩
      apply ULift.ext
      rw [nsmul_id_apply]
      exact hz.symm
    · rintro ⟨z, rfl⟩
      rw [cyclicReduction_apply, nsmul_id_apply]
      apply ULift.ext
      simp
  · intro x y hxy
    change (n • 𝟙 (trivialZ G)).hom.hom x = (n • 𝟙 (trivialZ G)).hom.hom y at hxy
    apply ULift.ext
    have hh := congrArg ULift.down hxy
    change (n : ℤ) * x.down = (n : ℤ) * y.down at hh
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne') hh
  · rintro ⟨x⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
    refine ⟨ULift.up a, ?_⟩
    apply ULift.ext
    exact ha

private lemma mk₀_nsmul {X Y : DiscreteMod G} (f : X ⟶ Y) (n : ℕ) :
    Ext.mk₀ (n • f) = n • Ext.mk₀ f :=
  map_nsmul Ext.addEquiv₀.symm n f

private lemma comp_mk₀_mul_id {C : DiscreteMod G} {r : ℕ}
    (n : ℕ) (x : Ext (trivialZ G) C r) :
    (Ext.mk₀ (cyclicSequence (G := G) n).f).comp x (zero_add r) = n • x := by
  change (Ext.mk₀ (n • 𝟙 (trivialZ G))).comp x (zero_add r) = _
  rw [mk₀_nsmul]
  change (x.postcomp (trivialZ G) (zero_add r)) (n • Ext.mk₀ (𝟙 (trivialZ G))) = _
  rw [map_nsmul]
  change n • (Ext.mk₀ (𝟙 (trivialZ G))).comp x (zero_add r) = _
  rw [Ext.mk₀_id_comp]

omit [IsTopologicalGroup G] in
private lemma evalOne_injective_aux {A : DiscreteMod G} :
    Function.Injective (evalOne : (trivialZ G ⟶ A) → A.obj.V) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun x ↦ ?_
  have hx : x.down • (ULift.up 1 : ULift.{u} ℤ) = x := by
    apply ULift.ext
    change x.down * 1 = x.down
    exact mul_one _
  change f.hom.hom x = g.hom.hom x
  conv_lhs => rw [← hx, map_zsmul]
  conv_rhs => rw [← hx, map_zsmul]
  exact congrArg (x.down • ·) h

private lemma ext_zero_eq_zsmul (n : ℕ) (x : Ext (trivialZ G) (trivialZMod G n) 0) :
    ∃ a : ℤ, a • Ext.mk₀ (cyclicReduction n) = x := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (trivialZ G) (trivialZMod G n)).2 x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (evalOne f).down
  refine ⟨a, ?_⟩
  change a • Ext.addEquiv₀.symm (cyclicReduction n) = Ext.addEquiv₀.symm f
  rw [← map_zsmul]
  congr 1
  apply evalOne_injective_aux
  apply ULift.ext
  unfold evalOne
  change (((smooth G).ι.map (a • cyclicReduction n)).hom (ULift.up 1)).down = _
  rw [Functor.map_zsmul, Rep.zsmul_hom]
  change a • ((cyclicReduction (G := G) n).hom.hom (ULift.up 1)).down = _
  rw [cyclicReduction_apply]
  simpa only [evalOne, Int.cast_one, zsmul_one] using ha

private lemma eval_reduction_injective (n : ℕ) :
    Function.Injective (fun f : Ext (trivialZ G) (trivialZMod G n) 0 →+ AddCircle (1 : ℚ) ↦
      f (Ext.mk₀ (cyclicReduction n))) := by
  intro f g h
  ext x
  obtain ⟨a, rfl⟩ := ext_zero_eq_zsmul n x
  exact (map_zsmul f _ _).trans ((congrArg (a • ·) h).trans (map_zsmul g _ _).symm)

private lemma eval_reduction_nsmul (n : ℕ)
    (f : Ext (trivialZ G) (trivialZMod G n) 0 →+ AddCircle (1 : ℚ)) :
    n • f (Ext.mk₀ (cyclicReduction n)) = 0 := by
  have hq : n • cyclicReduction (G := G) n = 0 := by
    have hh := (cyclicSequence (G := G) n).zero
    change (n • 𝟙 (trivialZ G)) ≫ cyclicReduction n = 0 at hh
    rwa [Preadditive.nsmul_comp, Category.id_comp] at hh
  rw [← map_nsmul, ← mk₀_nsmul, hq, Ext.mk₀_zero, map_zero]

set_option maxHeartbeats 400000 in
/-- The degree two pairing for a trivial cyclic module. The sequence
`0 → ℤ → ℤ → ℤ/n → 0` identifies pullback with the `n`-torsion of the invariant group
(Milne, *Arithmetic Duality Theorems*, I.1.8). -/
theorem bijective_alphaMap_two_trivialZMod (C : DiscreteMod G) (n : ℕ) (hn : 0 < n)
    (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ)) (hι : Function.Injective ι)
    (honto : ∀ a : AddCircle (1 : ℚ), n • a = 0 → ∃ x, ι x = a)
    (h₁ : Subsingleton (Ext (trivialZ G) C 1)) :
    Function.Bijective (alphaMap ι (trivialZMod G n) 2 le_rfl) := by
  let S := cyclicSequence (G := G) n
  have hS : S.ShortExact := cyclicSequence_shortExact n hn
  let pull := (Ext.mk₀ S.g).precomp C (zero_add 2)
  have hpull : Function.Injective pull := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS C x hx (n₀ := 1) rfl
    have haz : a = (0 : Ext S.X₁ C 1) := h₁.elim a 0
    rw [haz, Ext.comp_zero] at ha
    exact ha.symm
  constructor
  · intro x y h
    apply hpull
    apply hι
    exact congrArg (fun f : Ext (trivialZ G) (trivialZMod G n) 0 →+ AddCircle (1 : ℚ) ↦
      f (Ext.mk₀ (cyclicReduction n))) h
  · intro f
    obtain ⟨a, ha⟩ := honto _ (eval_reduction_nsmul n f)
    have hna : n • a = 0 := hι (by
      rw [map_nsmul, map_zero, ha]
      exact eval_reduction_nsmul n f)
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ hS C a
      ((comp_mk₀_mul_id n a).trans hna)
    refine ⟨x, eval_reduction_injective n ?_⟩
    change ι ((Ext.mk₀ S.g).comp x (zero_add 2)) = _
    rw [hx, ha]

/-- The two adjacent multiplication-by-`n` maps force vanishing of the Ext group
of a trivial cyclic module (Milne, *Arithmetic Duality Theorems*, I.1.8). -/
theorem subsingleton_ext_trivialZMod_of_nsmul (C : DiscreteMod G) (n : ℕ) (hn : 0 < n) (r : ℕ)
    (hs : Function.Surjective (fun x : Ext (trivialZ G) C r ↦ n • x))
    (ht : ∀ x : Ext (trivialZ G) C (r + 1), n • x = 0 → x = 0) :
    Subsingleton (Ext (trivialZMod G n) C (r + 1)) := by
  let S := cyclicSequence (G := G) n
  have hS : S.ShortExact := cyclicSequence_shortExact n hn
  refine subsingleton_of_forall_eq (0 : Ext (trivialZMod G n) C (r + 1)) fun x ↦ ?_
  have hzero : (Ext.mk₀ S.g).comp x (zero_add (r + 1)) = 0 := ht _
    ((comp_mk₀_mul_id n _).symm.trans (by
      change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp x _) _ = 0
      rw [Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp]))
  have hdeg : 1 + r = r + 1 := Nat.add_comm _ _
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS C x hzero hdeg
  obtain ⟨b, hb⟩ := hs a
  change n • b = a at hb
  have hc := hS.extClass_comp_assoc (h := hdeg) b
  rw [comp_mk₀_mul_id, hb] at hc
  exact ha.symm.trans hc

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

/-- In degrees at least three, the trivial cyclic module case needs divisibility of
the invariant group and unique divisibility in higher degrees (Milne, ADT I.1.9). -/
theorem subsingleton_ext_cyclic_of_high {p : ℕ} (hp : p.Prime)
    (hC : IsPClassFormation p C inv)
    (hh : ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ r : ℕ, 3 ≤ r →
      Function.Bijective (fun x : cohSub U C r ↦ p • x))
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (r : ℕ) (hr : 3 ≤ r) :
    Subsingleton (Ext (trivialZMod U p) ((res (subgroupIncl U)).obj C) r) := by
  obtain _ | r := r
  · omega
  apply subsingleton_ext_trivialZMod_of_nsmul _ _ hp.pos
  · rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr'
    · exact hC.surjective_nsmul hp U hU
    · exact (hh U hU r hr').2
  · intro x hx
    apply (hh U hU (r + 1) hr).1
    exact hx.trans (smul_zero p).symm

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

/-- High vanishing for the finite module follows from unique divisibility for
the trivial lattice over open subgroups. We use primary decomposition, restriction
to a Sylow subgroup of the action and a filtration by trivial cyclic modules. -/
theorem subsingleton_ext_of_high [CompactSpace G] (M : DiscreteMod G) [Finite M.obj.V]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → IsPClassFormation p C inv)
    (hh : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → ∀ U : Subgroup G,
      IsOpen (U : Set G) → ∀ r : ℕ, 3 ≤ r →
        Function.Bijective (fun x : cohSub U C r ↦ p • x))
    (r : ℕ) (hr : 3 ≤ r) : Subsingleton (Ext M C r) := by
  apply subsingleton_ext_of_primary M C r
  rintro p hp hd B hB ⟨k, hk⟩
  obtain ⟨H, hH, hP⟩ := exists_openSubgroup_isPGroup_quotient_ker B hp
  let R := res (subgroupIncl H.toSubgroup)
  have : Finite (R.obj B).obj.V := hB
  have hU := subsingleton_ext_cyclic_of_high hp (hC p hp hd) (hh p hp hd)
    H.toSubgroup H.isOpen r hr
  have hzero := subsingleton_ext_of_pPrimary_pAction (R.obj C) (R.obj B) p r hp ⟨k, hk⟩ hP hU
  refine subsingleton_of_forall_eq (0 : Ext B C r) fun x ↦ ?_
  exact eq_zero_of_restriction_eq_zero_of_primary H hp hH x k
    (nsmul_ext_of_smul_eq_zero B C r (p ^ k) hk x) (hzero.elim _ _)

end SectionConjecture.Standard.DiscreteMod
