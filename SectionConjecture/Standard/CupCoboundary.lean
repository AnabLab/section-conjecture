import SectionConjecture.Standard.DemushkinRationalDuality
import SectionConjecture.Standard.TateDuality

/-!
# Vanishing cup products of explicit cocycles

* `cup_cocycleClass_eq_zero`: the converse of `exists_continuous_eq_of_cup_cocycleClass_eq_zero`
  (`Standard/DemushkinRationalDuality.lean`): the cup product of the classes of two continuous
  one-cocycles is zero if it is the coboundary of a continuous cochain.
* `cup_cocycleClass_eq_zero_of_levels`: for a pairing `T_pA × T_pA → ℤ_p(1)` over a nonarchimedean
  local field `L` of characteristic zero, it is enough that the cup product becomes the coboundary
  of a continuous cochain `G_L → (Lˢ)ˣ` at every finite level `ℤ_p(1) → μ_{p^n} → (Lˢ)ˣ`. The
  cochains need not be compatible: this uses Hilbert 90
  (`Standard.eq_zero_of_forall_cycloInv_eq_zero`).
-/

open CategoryTheory Limits TauCeti TauCeti.ContCohomology SAV

namespace SectionConjecture.Standard

section Cocycle

variable {R G : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X Y Z : TopRep.{0} R G}

/-- **A continuous `(1, 1)` cup product that is an explicit coboundary has class zero**: if
`a(g) ⌣ g • b(k) = g • c(k) - c(gk) + c(g)` for a continuous `c : G → Z`, then the cup product of
the classes of `a` and `b` vanishes. -/
theorem cup_cocycleClass_eq_zero (P : TopPairing X Y Z)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (hY : Continuous fun p : G × Y ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : G × Z ↦ Z.ρ p.1 p.2) (a : contZ1 X) (b : contZ1 Y) (c : G → Z)
    (hc : Continuous c) (h : ∀ g k,
      P.bil ((a : G → X) g) (Y.ρ g ((b : G → Y) k)) = Z.ρ g (c k) - c (g * k) + c g) :
    P.cup 1 1 (cocycleClass hX a) (cocycleClass hY b) = 0 := by
  rw [cocycleClass_apply, cocycleClass_apply, TopPairing.cup_π]
  let F : Z.ρ.coind₁.coind₁.invariants :=
    ⟨ContinuousMap.curry ⟨fun p : G × G ↦ Z.ρ p.1 (c (p.1⁻¹ * p.2)),
      hZ.comp (continuous_fst.prodMk (hc.comp (continuous_fst.inv.mul continuous_snd)))⟩, by
    intro g
    ext h k
    change Z.ρ g (Z.ρ (g⁻¹ * h) (c ((g⁻¹ * h)⁻¹ * (g⁻¹ * k)))) = Z.ρ h (c (h⁻¹ * k))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]⟩
  refine ((TopRep.homogeneousCochains Z).homologyπ_eq_zero_iff (1 + 1) (m := 1) (by simp)).mpr
    ⟨F, ?_⟩
  apply (TopRep.homogeneousCochains Z).iCycles_injective (1 + 1)
  rw [TopPairing.iCycles_cupCocycles, iCycles_kerIsoCocycles_hom, iCycles_kerIsoCocycles_hom]
  have e2 := ConcreteCategory.congr_hom ((TopRep.homogeneousCochains Z).toCycles_i 1 (1 + 1)) F
  simp only [ConcreteCategory.comp_apply] at e2
  rw [e2]
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  ext x y z
  rw [TopPairing.cupCochain_one_one_apply]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change Z.ρ y (c (y⁻¹ * z)) - (Z.ρ x (c (x⁻¹ * z)) - Z.ρ x (c (x⁻¹ * y))) =
    P.bil (X.ρ x ((a : G → X) (x⁻¹ * y))) (Y.ρ y ((b : G → Y) (y⁻¹ * z)))
  have hy : Y.ρ y ((b : G → Y) (y⁻¹ * z)) =
      Y.ρ x (Y.ρ (x⁻¹ * y) ((b : G → Y) (y⁻¹ * z))) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have hz : Z.ρ y (c (y⁻¹ * z)) = Z.ρ x (Z.ρ (x⁻¹ * y) (c (y⁻¹ * z))) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  rw [hy, P.equivariant, h, map_add, map_sub, ← hz,
    show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by rw [mul_assoc, mul_inv_cancel_left]]
  abel

/-- A continuous cocycle is one for the underlying additive representation. -/
def intCocycle (a : contZ1 X) : contZ1 (TopRep.restrictScalarsInt.obj X) :=
  ⟨(a : G → X), (mem_contZ1_iff.mp a.2).1, (mem_contZ1_iff.mp a.2).2⟩

omit [IsTopologicalGroup G] in
/-- Joint continuity of the action does not see the scalars. -/
theorem continuous_restrictScalarsInt (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    Continuous fun p : G × TopRep.restrictScalarsInt.obj X ↦
      (TopRep.restrictScalarsInt.obj X).ρ p.1 p.2 := hX

/-- Classes of cocycles do not see the scalars. -/
theorem restrictScalarsIntEquiv_cocycleClass (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
    (a : contZ1 X) :
    restrictScalarsIntEquiv X 1
      (cocycleClass (continuous_restrictScalarsInt hX) (intCocycle a)) =
      cocycleClass hX a := by
  rw [cocycleClass_apply, cocycleClass_apply, restrictScalarsIntEquiv_π]
  congr 1
  apply (TopRep.homogeneousCochains X).iCycles_injective 1
  rw [iCycles_kerIsoCocycles_hom]
  refine Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_)
  refine (iCycles_cocyclesRestrictScalarsIntEquiv_one_apply X _ g h).trans ?_
  rw [iCycles_kerIsoCocycles_hom]
  rfl

end Cocycle

section Levels

variable {K : Type} [Field K] {A : AbVar K} {L : Type} [Field L] [Algebra K L]
  {p : ℕ} [Fact p.Prime] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [CharZero L]

/-- **A cup product with values in `H²(G_L, ℤ_p(1))` vanishes if it is a coboundary with values in
`(Lˢ)ˣ` at every finite level.** -/
theorem cup_cocycleClass_eq_zero_of_levels
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (a b : contZ1 (tateRep A L p))
    (h : ∀ n, haveI : NeZero ((p ^ n : ℕ) : L) :=
        ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
      ∃ c : Field.absoluteGaloisGroup L → ClassFieldTheory.unitsRep L, Continuous c ∧ ∀ g k,
        (muToUnits L (p ^ n)).hom ((cycloToMu L p n).hom
          (e.bil ((a : _ → tateRep A L p) g) ((tateRep A L p).ρ g ((b : _ → tateRep A L p) k)))) =
          (ClassFieldTheory.unitsRep L).ρ g (c k) - c (g * k) + c g) :
    e.cup 1 1 (cocycleClass (continuous_tateRep A L p) a)
      (cocycleClass (continuous_tateRep A L p) b) = 0 := by
  refine eq_zero_of_forall_cycloInv_eq_zero _ fun n ↦ ?_
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨c, hc, hcab⟩ := h n
  let q := cycloToMu L p n ≫ muToUnits L (p ^ n)
  let P := e.restrictScalarsInt
  have hT := continuous_restrictScalarsInt (continuous_tateRep A L p)
  let P' : TopPairing (TopRep.restrictScalarsInt.obj (tateRep A L p))
      (TopRep.restrictScalarsInt.obj (tateRep A L p)) (ClassFieldTheory.unitsRep L) :=
    { bil := LinearMap.mk₂ ℤ (fun x y ↦ q.hom (P.bil x y)) (by simp)
        (fun c x y ↦ by
          rw [map_smul, LinearMap.smul_apply]
          exact map_smul q.hom.toLinearMap c _) (by simp)
        (fun c x y ↦ by
          rw [map_smul]
          exact map_smul q.hom.toLinearMap c _)
      cont := q.hom.cont.comp P.cont
      equivariant g x y := by
        change q.hom (P.bil _ _) = _
        rw [P.equivariant]
        exact congr($(q.hom.isIntertwining' g) (P.bil x y)) }
  have h0 : ContinuousCohomology.coeffMap q 2 (P.cup 1 1
      (cocycleClass hT (intCocycle a))
      (cocycleClass hT (intCocycle b))) = 0 := by
    have h2 := P.cup_coeffMap P' (𝟙 _) (𝟙 _) q (fun x y ↦ rfl) 1 1
      (cocycleClass hT (intCocycle a))
      (cocycleClass hT (intCocycle b))
    rw [ContinuousCohomology.coeffMap_id] at h2
    refine h2.trans (cup_cocycleClass_eq_zero P' _ _ ?_ _ _ c hc hcab)
    let := TopRep.distribMulAction (ClassFieldTheory.unitsRep L)
    exact continuous_smul (M := Field.absoluteGaloisGroup L) (X := ClassFieldTheory.unitsRep L)
  have hz : brInv L 0 = 0 := by
    have h := brInv_add L 0 0
    rwa [add_zero, left_eq_add] at h
  change inv L (p ^ n) (ContinuousCohomology.coeffMap (cycloToMu L p n) 2
    ((restrictScalarsIntEquiv (cycloRep L p) 2).symm (e.cup 1 1 _ _))) = 0
  rw [LocalTate.symm_cup_eq, ← restrictScalarsIntEquiv_cocycleClass (X := tateRep A L p) _ a,
    ← restrictScalarsIntEquiv_cocycleClass (X := tateRep A L p) _ b, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]
  refine Eq.trans ?_ ((congrArg (brInv L) h0).trans hz)
  rw [inv, ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply]

end Levels

end SectionConjecture.Standard
