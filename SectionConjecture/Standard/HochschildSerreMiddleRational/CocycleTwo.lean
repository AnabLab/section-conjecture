import SectionConjecture.Standard.ContinuousCohomologyLimit

/-!
# Classes of continuous two-cocycles in continuous cohomology

For a topological representation `X` of a locally compact group `G` whose action `G × X → X` is
jointly continuous, `cocycleClass₂` sends a continuous inhomogeneous two-cocycle `c : G × G → X` to
its class in Mathlib's `continuousCohomology 2 X`, the class of the homogeneous cochain
`(g, h, k) ↦ g • c (g⁻¹ h, h⁻¹ k)`. It is linear, onto (`cocycleClass₂_surjective`), its kernel
consists of the coboundaries of continuous one-cochains (`cocycleClass₂_eq_zero_iff`), and it is
natural in the group and the coefficients (`map_cocycleClass₂`).

The coefficients need not be discrete. In degree one this is `Standard/ContinuousCocycles.lean`;
TauCeti proves it in degree two for discrete coefficients
(`TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology`).
-/

open CategoryTheory

namespace SectionConjecture.Standard

noncomputable section

open CohomologyLimit HomologicalComplex

section Classes

variable {R : Type} [Ring R] [TopologicalSpace R] {K : CochainComplex (TopModuleCat.{0} R) ℕ}
  {n : ℕ}

/-- The class of a cocycle, as a linear map from the kernel of the differential. -/
def clsₗ (K : CochainComplex (TopModuleCat.{0} R) ℕ) (n : ℕ) :
    LinearMap.ker (K.d n (n + 1)).hom.toLinearMap →ₗ[R] K.homology n where
  toFun x := cls K n x.1 x.2
  map_add' x y := by
    unfold cls
    rw [← map_add]
    congr 1
    refine K.iCycles_injective n (Eq.trans ?_ (map_add (K.iCycles n).hom _ _).symm)
    exact (iCycles_cyclesMkOfEq _ _ _ _ _).trans (congrArg₂ (· + ·)
      (iCycles_cyclesMkOfEq _ _ _ _ _).symm (iCycles_cyclesMkOfEq _ _ _ _ _).symm)
  map_smul' r x := by
    unfold cls
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    refine K.iCycles_injective n (Eq.trans ?_ (map_smul (K.iCycles n).hom _ _).symm)
    exact (iCycles_cyclesMkOfEq _ _ _ _ _).trans (congrArg (r • ·)
      (iCycles_cyclesMkOfEq _ _ _ _ _).symm)

end Classes

section Two

variable {R G : Type} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  (X : TopRep.{0} R G)

/-- Continuous inhomogeneous two-cocycles
`g • c (h, k) - c (g h, k) + c (g, h k) - c (g, h) = 0`. -/
def contZ2 : Submodule R (G × G → X) where
  carrier := {c | Continuous c ∧
    ∀ g h k, X.ρ g (c (h, k)) - c (g * h, k) + c (g, h * k) - c (g, h) = 0}
  add_mem' {c d} hc hd := ⟨hc.1.add hd.1, fun g h k ↦ by
    have h1 := hc.2 g h k
    have h2 := hd.2 g h k
    simp only [Pi.add_apply, map_add]
    linear_combination (norm := abel) h1 + h2⟩
  zero_mem' := ⟨continuous_const, fun g h k ↦ by simp⟩
  smul_mem' r c hc := ⟨hc.1.const_smul r, fun g h k ↦ by
    have h1 := congrArg (r • ·) (hc.2 g h k)
    simpa only [Pi.smul_apply, map_smul, smul_add, smul_sub, smul_zero] using h1⟩

variable {X}

/-- Membership in `contZ2`. -/
theorem mem_contZ2_iff {c : G × G → X} : c ∈ contZ2 X ↔ Continuous c ∧
    ∀ g h k, X.ρ g (c (h, k)) - c (g * h, k) + c (g, h * k) - c (g, h) = 0 := Iff.rfl

variable [IsTopologicalGroup G] (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)

/-- The homogeneous form `(g, h) ↦ g • b (g⁻¹ h)` of a continuous one-cochain. -/
def homCochainOne (b : G → X) (hb : Continuous b) : (TopRep.homogeneousCochains X).X 1 :=
  (⟨ContinuousMap.curry ⟨fun p : G × G ↦ X.ρ p.1 (b (p.1⁻¹ * p.2)),
      hX.comp (continuous_fst.prodMk (hb.comp (continuous_fst.inv.mul continuous_snd)))⟩, by
    intro g
    ext h k
    change X.ρ g (X.ρ (g⁻¹ * h) (b ((g⁻¹ * h)⁻¹ * (g⁻¹ * k)))) = X.ρ h (b (h⁻¹ * k))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]⟩ : X.ρ.coind₁.coind₁.invariants)

/-- The homogeneous form `(g, h, k) ↦ g • c (g⁻¹ h, h⁻¹ k)` of a continuous two-cochain. -/
def homCochainTwo (c : G × G → X) (hc : Continuous c) : (TopRep.homogeneousCochains X).X 2 :=
  (⟨⟨fun g ↦ ContinuousMap.curry
      ⟨fun p : G × G ↦ X.ρ g (c (g⁻¹ * p.1, p.1⁻¹ * p.2)), hX.comp (continuous_const.prodMk
        (hc.comp ((continuous_const.mul continuous_fst).prodMk
          (continuous_fst.inv.mul continuous_snd))))⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        ContinuousMap.continuous_of_continuous_uncurry _ <| by
          change Continuous fun p : (G × G) × G ↦
            X.ρ p.1.1 (c (p.1.1⁻¹ * p.1.2, p.1.2⁻¹ * p.2))
          exact hX.comp ((continuous_fst.comp continuous_fst).prodMk
            (hc.comp (by fun_prop)))⟩, by
    intro g
    ext h k l
    change X.ρ g (X.ρ (g⁻¹ * h) (c ((g⁻¹ * h)⁻¹ * (g⁻¹ * k), (g⁻¹ * k)⁻¹ * (g⁻¹ * l)))) =
      X.ρ h (c (h⁻¹ * k, k⁻¹ * l))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]⟩ :
    X.ρ.coind₁.coind₁.coind₁.invariants)

/-- The differential of the homogeneous form of a one-cochain. -/
theorem d_homCochainOne (b : G → X) (hb : Continuous b)
    (hc : Continuous fun p : G × G ↦ X.ρ p.1 (b p.2) - b (p.1 * p.2) + b p.1) :
    ((TopRep.homogeneousCochains X).d 1 2).hom (homCochainOne hX b hb) =
      homCochainTwo hX (fun p ↦ X.ρ p.1 (b p.2) - b (p.1 * p.2) + b p.1) hc := by
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  ext g h k
  change X.ρ h (b (h⁻¹ * k)) - (X.ρ g (b (g⁻¹ * k)) - X.ρ g (b (g⁻¹ * h))) =
    X.ρ g (X.ρ (g⁻¹ * h) (b (h⁻¹ * k)) - b (g⁻¹ * h * (h⁻¹ * k)) + b (g⁻¹ * h))
  rw [map_add, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, mul_assoc,
    mul_inv_cancel_left]
  abel

/-- The homogeneous form of a two-cocycle is a cycle. -/
theorem d_homCochainTwo {c : G × G → X} (hc : c ∈ contZ2 X) :
    ((TopRep.homogeneousCochains X).d 2 3).hom (homCochainTwo hX c hc.1) = 0 := by
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  ext a b d e
  change X.ρ b (c (b⁻¹ * d, d⁻¹ * e)) - (X.ρ a (c (a⁻¹ * d, d⁻¹ * e)) -
    (X.ρ a (c (a⁻¹ * b, b⁻¹ * e)) - X.ρ a (c (a⁻¹ * b, b⁻¹ * d)))) = (0 : X)
  have h := congrArg (X.ρ a) (hc.2 (a⁻¹ * b) (b⁻¹ * d) (d⁻¹ * e))
  rw [map_zero, map_sub, map_add, map_sub, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left] at h
  linear_combination (norm := abel) h

/-- The class in `H²(G, X)` of a continuous two-cocycle, as a linear map. -/
def cocycleClass₂ : contZ2 X →ₗ[R] continuousCohomology 2 X :=
  (clsₗ (TopRep.homogeneousCochains X) 2).comp
    ({toFun := fun c ↦ ⟨homCochainTwo hX c.1 c.2.1, d_homCochainTwo hX c.2⟩
      map_add' := fun c d ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        ext g h k
        exact map_add (X.ρ g) _ _
      map_smul' := fun r c ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        ext g h k
        exact map_smul (X.ρ g) r ((c : G × G → X) (g⁻¹ * h, h⁻¹ * k)) } :
    contZ2 X →ₗ[R] LinearMap.ker ((TopRep.homogeneousCochains X).d 2 3).hom.toLinearMap)

theorem cocycleClass₂_apply (c : contZ2 X) : cocycleClass₂ hX c =
    cls (TopRep.homogeneousCochains X) 2 (homCochainTwo hX c.1 c.2.1) (d_homCochainTwo hX c.2) :=
  rfl

/-- A class vanishes exactly when the cocycle is the coboundary of a continuous one-cochain. -/
theorem cocycleClass₂_eq_zero_iff (c : contZ2 X) : cocycleClass₂ hX c = 0 ↔
    ∃ b : G → X, Continuous b ∧
      ∀ g h, (c : G × G → X) (g, h) = X.ρ g (b h) - b (g * h) + b g := by
  rw [cocycleClass₂_apply, cls_eq_zero_iff (j := 1) (by simp)]
  constructor
  · rintro ⟨w, hw⟩
    let F : X.ρ.coind₁.coind₁.invariants := w
    have hF (g h : G) : X.ρ g (F.val 1 h) = F.val g (g * h) := by
      have e := congr($(F.property g) g (g * h))
      change X.ρ g (F.val (g⁻¹ * g) (g⁻¹ * (g * h))) = F.val g (g * h) at e
      rwa [inv_mul_cancel, inv_mul_cancel_left] at e
    refine ⟨fun g ↦ F.val 1 g, (F.val 1).continuous, fun g h ↦ ?_⟩
    have e := congrArg Subtype.val hw
    rw [TopRep.homogeneousCochains.d_apply] at e
    have e' := congr($(e) 1 g (g * h))
    change F.val g (g * h) - (F.val 1 (g * h) - F.val 1 g) =
      X.ρ 1 ((c : G × G → X) (1⁻¹ * g, g⁻¹ * (g * h))) at e'
    rw [map_one (X.ρ), inv_one, one_mul, inv_mul_cancel_left] at e'
    rw [hF]
    refine (Eq.symm e').trans ?_
    abel
  · rintro ⟨b, hb, hbc⟩
    have hc : Continuous fun p : G × G ↦ X.ρ p.1 (b p.2) - b (p.1 * p.2) + b p.1 :=
      ((hX.comp (continuous_fst.prodMk (hb.comp continuous_snd))).sub
        (hb.comp continuous_mul)).add (hb.comp continuous_fst)
    refine ⟨homCochainOne hX b hb, (d_homCochainOne hX b hb hc).trans ?_⟩
    congr 1
    funext p
    exact (hbc p.1 p.2).symm

/-- Every class in `H²(G, X)` has a continuous inhomogeneous representative. -/
theorem cocycleClass₂_surjective [LocallyCompactSpace G] :
    Function.Surjective (cocycleClass₂ hX) := by
  intro z
  obtain ⟨x, hx, rfl⟩ := exists_cls (TopRep.homogeneousCochains X) 2 z
  let F : X.ρ.coind₁.coind₁.coind₁.invariants := x
  have hF (g h k : G) : X.ρ g (F.val 1 (g⁻¹ * h) (g⁻¹ * k)) = F.val g h k := by
    have e := congr($(F.property g) g h k)
    change X.ρ g (F.val (g⁻¹ * g) (g⁻¹ * h) (g⁻¹ * k)) = F.val g h k at e
    rwa [inv_mul_cancel] at e
  have hc : (fun p : G × G ↦ F.val 1 p.1 (p.1 * p.2)) ∈ contZ2 X := by
    refine ⟨(F.val 1).uncurry.continuous.comp
      (continuous_fst.prodMk (continuous_fst.mul continuous_snd)), fun g h k ↦ ?_⟩
    have e := congrArg Subtype.val hx
    rw [TopRep.homogeneousCochains.d_apply] at e
    have e' := congr($(e) 1 g (g * h) (g * h * k))
    change F.val g (g * h) (g * h * k) - (F.val 1 (g * h) (g * h * k) -
      (F.val 1 g (g * h * k) - F.val 1 g (g * h))) = (0 : X) at e'
    rw [← hF g, inv_mul_cancel_left, mul_assoc g h k, inv_mul_cancel_left] at e'
    dsimp only
    rw [mul_assoc g h k]
    linear_combination (norm := abel) e'
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [cocycleClass₂_apply]
  congr 1
  apply Subtype.ext
  ext g h k
  change X.ρ g (F.val 1 (g⁻¹ * h) (g⁻¹ * h * (h⁻¹ * k))) = F.val g h k
  rw [mul_assoc, mul_inv_cancel_left, hF]

end Two

section Naturality

variable {R G H : Type} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{0} R G} {Y : TopRep.{0} R H}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Pulling a two-cocycle back along `φ` and pushing it along `f`. -/
theorem comp_mem_contZ2 (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) (c : contZ2 X) :
    (fun p : H × H ↦ f.hom ((c : G × G → X) (φ p.1, φ p.2))) ∈ contZ2 Y := by
  refine ⟨f.hom.cont.comp (c.2.1.comp (φ.continuous.prodMap φ.continuous)), fun g h k ↦ ?_⟩
  have e : Y.ρ g (f.hom ((c : G × G → X) (φ h, φ k))) =
      f.hom (X.ρ (φ g) ((c : G × G → X) (φ h, φ k))) :=
    (congr($(f.hom.isIntertwining' g) ((c : G × G → X) (φ h, φ k)))).symm
  have h0 := congrArg f.hom (c.2.2 (φ g) (φ h) (φ k))
  dsimp only
  rw [e, map_mul, map_mul]
  exact ((by simp only [map_sub, map_add]) : _ = f.hom _).trans (h0.trans (map_zero _))

/-- **Naturality of classes of two-cocycles.** -/
theorem map_cocycleClass₂ (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (hY : Continuous fun p : H × Y ↦ Y.ρ p.1 p.2)
    (c : contZ2 X) :
    ContinuousCohomology.map φ f 2 (cocycleClass₂ hX c) =
      cocycleClass₂ hY ⟨_, comp_mem_contZ2 φ f c⟩ := by
  rw [cocycleClass₂_apply, cocycleClass₂_apply, homologyMap_cls]
  congr 1
  apply Subtype.ext
  ext h₁ h₂ h₃
  change f.hom (X.ρ (φ h₁) ((c : G × G → X) ((φ h₁)⁻¹ * φ h₂, (φ h₂)⁻¹ * φ h₃))) =
    Y.ρ h₁ (f.hom ((c : G × G → X) (φ (h₁⁻¹ * h₂), φ (h₂⁻¹ * h₃))))
  rw [map_mul, map_mul, map_inv, map_inv]
  exact congr($(f.hom.isIntertwining' h₁) _)

end Naturality

end

end SectionConjecture.Standard
