import SectionConjecture.Standard.PermutationModule
import Mathlib.Topology.Instances.ZMod
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Reduction between finite levels in draft §5

Use the degree-two cardinalities in `splitglobal.tex`, lines 126–154, to lift classes
in degrees one and two. Shapiro transfers the result to permutation coefficients.
-/

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

noncomputable section

private def zmodReductionCLM (p n : ℕ) : ZMod (p ^ (n + 1)) →L[ℤ] ZMod (p ^ n) :=
  ⟨(ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _).toAddMonoidHom.toIntLinearMap,
    continuous_of_discreteTopology⟩

/-- Reduction from `ℤ/p^(n+1)` to `ℤ/p^n` with trivial group action. -/
def zmodTrivialTransition (G : Type) [Group G] (p n : ℕ) :
    trivialRep ℤ (ZMod (p ^ (n + 1))) G ⟶ trivialRep ℤ (ZMod (p ^ n)) G :=
  TopRep.ofHom
    { toContinuousLinearMap := zmodReductionCLM p n
      isIntertwining' := fun g ↦ by
        ext a
        rfl }

/-- The transition of trivial representations applies the canonical reduction map. -/
@[simp] theorem zmodTrivialTransition_apply (G : Type) [Group G] (p n : ℕ)
    (a : ZMod (p ^ (n + 1))) :
    (zmodTrivialTransition G p n).hom a =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) a := rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pointwise reduction from `ℤ/p^(n+1)` to `ℤ/p^n` in a permutation representation. -/
def zmodPermTransition (U : Subgroup G) (p n : ℕ) :
    permRep ℤ (ZMod (p ^ (n + 1))) U ⟶ permRep ℤ (ZMod (p ^ n)) U :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        (zmodReductionCLM p n).comp (ContinuousLinearMap.proj x)
      isIntertwining' := fun g ↦ by
        ext a x
        rfl }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The transition of permutation representations acts pointwise by canonical reduction. -/
@[simp] theorem zmodPermTransition_apply (U : Subgroup G) (p n : ℕ)
    (a : G ⧸ U → ZMod (p ^ (n + 1))) (x : G ⧸ U) :
    (zmodPermTransition U p n).hom a x =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (a x) := rfl

/-- The action on finite-level permutation coefficients is jointly continuous for
an open subgroup. Each coordinate is evaluation at a continuously varying coset. -/
theorem continuous_zmodPerm_action (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (p n : ℕ) :
    Continuous (fun z : G × (permRep ℤ (ZMod (p ^ n)) U).V ↦
      (permRep ℤ (ZMod (p ^ n)) U).ρ z.1 z.2) := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  change Continuous (fun z : G × (G ⧸ U → ZMod (p ^ n)) ↦ fun x ↦ z.2 (z.1⁻¹ • x))
  have hev : Continuous (fun y : (G ⧸ U) × (G ⧸ U → ZMod (p ^ n)) ↦ y.2 y.1) :=
    continuous_prod_of_discrete_left.mpr continuous_apply
  exact continuous_pi fun x ↦ hev.comp ((continuous_fst.inv.smul continuous_const).prodMk
    continuous_snd)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Each permutation coefficient tuple lifts along reduction by lifting its coordinates. -/
theorem surjective_zmodPermTransition (U : Subgroup G) (p n : ℕ) :
    Function.Surjective (zmodPermTransition U p n).hom := by
  intro a
  change G ⧸ U → ZMod (p ^ n) at a
  choose b hb using fun x ↦ ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n)) (a x)
  exact ⟨b, funext hb⟩

section Exact

variable [CompactSpace G]
  {A B C : Type}
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)

/-- If the orders in degree two multiply along a short exact sequence, the degree-two
coefficient inclusion is injective and the projections in degrees one and two are
surjective. This uses exactness and equality in the two finite order bounds. -/
theorem surjective_cohomology_one_two_of_card_mul (E : DiscreteShortExact G A B C)
    (hA : Finite H[2,A]) (hC : Finite H[2,C])
    (hcard : Nat.card H[2,B] = Nat.card H[2,A] * Nat.card H[2,C]) :
    Function.Surjective (coeffMap (ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant) 1) ∧
      Function.Surjective (coeffMap (ofDiscreteModuleMap E.proj.toIntLinearMap
        E.proj_equivariant) 2) := by
  let i := ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant
  let t := ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant
  let fi := (coeffMap i 2).hom.toLinearMap.toAddMonoidHom
  let fp := (coeffMap t 2).hom.toLinearMap.toAddMonoidHom
  have he : Function.Exact fi fp := E.longExact_exact₂ 2
  have hcard' := fp.ker.card_mul_index
  rw [AddSubgroup.index_ker, he.addMonoidHom_ker_eq, hcard] at hcard'
  have ha := Nat.card_le_card_of_surjective _ (AddMonoidHom.rangeRestrict_surjective fi)
  have hc := Nat.card_le_card_of_injective (fp.range.subtype : fp.range → H[2,C]) Subtype.val_injective
  have hfi : Nat.card fi.range = Nat.card H[2,A] := by
    refine le_antisymm ha (le_of_not_gt fun hlt ↦ ?_)
    apply (Nat.ne_of_lt ?_) hcard'
    exact (Nat.mul_le_mul_left _ hc).trans_lt (Nat.mul_lt_mul_of_pos_right hlt Nat.card_pos)
  rw [hfi] at hcard'
  have hfp : Nat.card fp.range = Nat.card H[2,C] :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos hcard'
  have hfi' : Function.Injective (coeffMap i 2) := by
    have hinj := ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨AddMonoidHom.rangeRestrict_surjective fi, hfi.symm⟩).injective
    intro x y heq
    exact hinj (Subtype.ext heq)
  have hfp' : Function.Surjective (fp.range.subtype : fp.range → H[2,C]) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hfp⟩).surjective
  refine ⟨fun x ↦ (E.longExact_exact₃ 1 x).mp ?_,
    hfp'.comp (AddMonoidHom.rangeRestrict_surjective fp)⟩
  apply hfi'
  rw [_root_.map_zero]
  exact (E.longExact_exact₁ 1).apply_apply_eq_zero x

end Exact

private def zmodKernelIncl (p n : ℕ) : ZMod p →+ ZMod (p ^ (n + 1)) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))).comp
      (Int.castAddHom _), by
    change ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((p : ℤ) : ZMod (p ^ (n + 1))) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self]⟩

private theorem zmodKernelIncl_intCast (p n : ℕ) (a : ℤ) :
    zmodKernelIncl p n (a : ZMod p) = ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (a : ZMod (p ^ (n + 1))) :=
  ZMod.lift_coe _ _ _

private theorem zmodKernelIncl_injective (p n : ℕ) (hp : p ≠ 0) :
    Function.Injective (zmodKernelIncl p n) := by
  apply (ZMod.lift_injective p).mpr
  intro a ha
  change ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (a : ZMod (p ^ (n + 1))) = 0 at ha
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    pow_succ, Nat.cast_mul] at ha
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast pow_ne_zero n hp) ha)

private theorem zmodKernelIncl_exact (p n : ℕ) (x : ZMod (p ^ (n + 1))) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x = 0 ↔
      ∃ a : ZMod p, zmodKernelIncl p n a = x := by
  constructor
  · obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨z, rfl⟩
    exact ⟨z, by rw [zmodKernelIncl_intCast, Int.cast_mul, Int.cast_natCast]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    rw [zmodKernelIncl_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

local instance (H : Type) [Group H] (m : ℕ) : DistribMulAction H (ZMod m) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

local instance (H : Type) [Group H] [TopologicalSpace H] (m : ℕ) :
    ContinuousSMul H (ZMod m) := ⟨continuous_snd⟩

private def zmodTrivialExact (G : Type) [Group G] (p n : ℕ) (hp : p ≠ 0) :
    DiscreteShortExact G (ZMod p) (ZMod (p ^ (n + 1))) (ZMod (p ^ n)) where
  incl := zmodKernelIncl p n
  proj := (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
  incl_equivariant _ _ := rfl
  proj_equivariant _ _ := rfl
  incl_injective := zmodKernelIncl_injective p n hp
  proj_surjective := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n))
  exact := zmodKernelIncl_exact p n

/-- Reduction is onto in degrees one and two for trivial coefficients if all the
degree-two cohomology groups have the stated orders. -/
theorem zmodTrivialTransition_surjective_one_two [CompactSpace G]
    (p : ℕ) (hp : p ≠ 0)
    (hcard : ∀ n : ℕ, Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ n)) G)) =
      p ^ n) (n : ℕ) :
    Function.Surjective (coeffMap (zmodTrivialTransition G p n) 1) ∧
      Function.Surjective (coeffMap (zmodTrivialTransition G p n) 2) := by
  let E := zmodTrivialExact G p n hp
  have ha : Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G (ZMod p))) = p := by
    have he := congrArg (fun m : ℕ ↦
      Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod m) G))) (pow_one p)
    exact he.symm.trans ((hcard 1).trans (pow_one p))
  have hb : Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G (ZMod (p ^ (n + 1))))) =
      p ^ (n + 1) := hcard (n + 1)
  have hc : Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G (ZMod (p ^ n)))) =
      p ^ n := hcard n
  have ht : ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant =
      zmodTrivialTransition G p n := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro a
    rfl
  rw [← ht]
  exact surjective_cohomology_one_two_of_card_mul E
    (Nat.finite_of_card_ne_zero (ha.trans_ne hp))
    (Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hp)))
    (by rw [ha, hb, hc, pow_succ'])

/-- Reduction in the coefficient exponent commutes with the Shapiro map. -/
theorem zmodPermTransition_comp_shapiroMap (U : Subgroup G) (p n k : ℕ) :
    coeffMap (zmodPermTransition U p n) k ≫ shapiroMap ℤ (ZMod (p ^ n)) U k =
      shapiroMap ℤ (ZMod (p ^ (n + 1))) U k ≫ coeffMap (zmodTrivialTransition U p n) k := by
  let φ := permRep.subtypeHom U
  have hc : (TopRep.resFunctor U.subtype).map (zmodPermTransition U p n) ≫
      permRep.evalBase (R := ℤ) (A := ZMod (p ^ n)) U =
      permRep.evalBase (R := ℤ) (A := ZMod (p ^ (n + 1))) U ≫ zmodTrivialTransition U p n := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  calc
    _ = _root_.ContinuousCohomology.map φ
        ((TopRep.resFunctor U.subtype).map (zmodPermTransition U p n) ≫ permRep.evalBase U) k :=
      (_root_.ContinuousCohomology.map_comp (X := permRep ℤ (ZMod (p ^ (n + 1))) U)
        (ContinuousMonoidHom.id G) φ (zmodPermTransition U p n) (permRep.evalBase U) k).symm
    _ = _root_.ContinuousCohomology.map φ (permRep.evalBase U ≫ zmodTrivialTransition U p n) k :=
      congrArg (fun f ↦ _root_.ContinuousCohomology.map φ f k) hc
    _ = _ := _root_.ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id U)
      (permRep.evalBase U) (zmodTrivialTransition U p n) k

/-- Reduction is onto in degrees one and two for permutation coefficients if all the
degree-two cohomology groups have the stated orders. Shapiro identifies the transition
with the reduction map on the trivial cohomology of the open subgroup. -/
theorem zmodPermTransition_surjective_one_two [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (p : ℕ) (hp : p ≠ 0)
    (hcard : ∀ n : ℕ, Nat.card (continuousCohomology 2 (permRep ℤ (ZMod (p ^ n)) U)) =
      p ^ n) (n : ℕ) :
    Function.Surjective (coeffMap (zmodPermTransition U p n) 1) ∧
      Function.Surjective (coeffMap (zmodPermTransition U p n) 2) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hcard' (m : ℕ) :
      Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) U)) = p ^ m :=
    (Nat.card_congr (Equiv.ofBijective _ (bijective_shapiroMap ℤ (ZMod (p ^ m)) U hU 2))).symm.trans
      (hcard m)
  have hlift (k : ℕ) (h : Function.Surjective (coeffMap (zmodTrivialTransition U p n) k)) :
      Function.Surjective (coeffMap (zmodPermTransition U p n) k) := by
    intro a
    obtain ⟨b, hb⟩ := h (shapiroMap ℤ (ZMod (p ^ n)) U k a)
    obtain ⟨x, hx⟩ := (bijective_shapiroMap ℤ (ZMod (p ^ (n + 1))) U hU k).surjective b
    refine ⟨x, (bijective_shapiroMap ℤ (ZMod (p ^ n)) U hU k).injective ?_⟩
    have he := ConcreteCategory.congr_hom (zmodPermTransition_comp_shapiroMap U p n k) x
    change shapiroMap ℤ (ZMod (p ^ n)) U k (coeffMap (zmodPermTransition U p n) k x) =
      coeffMap (zmodTrivialTransition U p n) k (shapiroMap ℤ (ZMod (p ^ (n + 1))) U k x) at he
    exact he.trans (by rw [hx, hb])
  have hs := zmodTrivialTransition_surjective_one_two (G := U) p hp hcard' n
  exact ⟨hlift 1 hs.1, hlift 2 hs.2⟩

end

end SectionConjecture.Standard
