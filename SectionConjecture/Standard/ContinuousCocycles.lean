import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology

/-!
# Classes of continuous one-cocycles in continuous cohomology

For a topological representation `X` of a topological group `G` whose action `G × X → X` is
jointly continuous, a continuous map `c : G → X` with `c (g * h) = c g + g • c h` has a class in
Mathlib's `continuousCohomology 1 X` (`cocycleClass`): the class of its homogeneous form
`(g, h) ↦ g • c (g⁻¹ * h)`, a cocycle of the complex of homogeneous cochains. The class is additive
in `c`, every class in `H¹` is one (`cocycleClass_surjective`), and a cocycle has class zero
exactly when it is a coboundary `g ↦ g • t - t` (`cocycleClass_eq_zero_iff`). Classes are natural:
`ContinuousCohomology.map φ f` sends the class of `c` to the class of `h ↦ f (c (φ h))`
(`map_cocycleClass`).

The coefficients need not be discrete. This is what the local Kummer map
`A(K_v) → H¹(K_v, T_pA)` of item A10 (#577) needs, with `X = T_pA`.

TauCeti proves the comparison of explicit and homogeneous one-cocycles for discrete coefficients
(`TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology`, from `ofDiscreteModule`), and
Mathlib has only the comparison in degree zero (`ContinuousCohomology.zeroIso`). Neither applies to
the Tate module with its inverse-limit topology, so the degree-one map is constructed here, after
TauCeti's `cochainEquiv1` and `cocycleEquiv1`.
-/

open CategoryTheory Limits

namespace SectionConjecture.Standard

noncomputable section

variable {R G : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  (X : TopRep R G)

/-- Continuous inhomogeneous one-cocycles `c : G → X`, `c (g * h) = c g + g • c h`. -/
def contZ1 : Submodule R (G → X) where
  carrier := {c | Continuous c ∧ ∀ g h, c (g * h) = c g + X.ρ g (c h)}
  add_mem' {c d} hc hd := ⟨hc.1.add hd.1, fun g h ↦ by
    have h1 : c (g * h) = c g + X.ρ g (c h) := hc.2 g h
    have h2 : d (g * h) = d g + X.ρ g (d h) := hd.2 g h
    simp only [Pi.add_apply, h1, h2, map_add]; abel⟩
  zero_mem' := ⟨continuous_const, fun g h ↦ by simp⟩
  smul_mem' r c hc := ⟨hc.1.const_smul r, fun g h ↦ by
    have h1 : c (g * h) = c g + X.ρ g (c h) := hc.2 g h
    simp only [Pi.smul_apply, h1, smul_add, map_smul]⟩

variable {X}

/-- Membership in `contZ1`. -/
theorem mem_contZ1_iff {c : G → X} :
    c ∈ contZ1 X ↔ Continuous c ∧ ∀ g h, c (g * h) = c g + X.ρ g (c h) := Iff.rfl

variable (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)

include hX in
/-- The coboundary `g ↦ g • t - t` of `t : X` is a continuous one-cocycle. -/
theorem coboundary_mem_contZ1 (t : X) : (fun g ↦ X.ρ g t - t) ∈ contZ1 X :=
  ⟨(hX.comp (continuous_id.prodMk continuous_const)).sub continuous_const, fun g h ↦ by
    simp only [map_mul, mul_apply_eq_comp, map_sub]; abel⟩

variable [IsTopologicalGroup G]

/-- The homogeneous form `(g, h) ↦ g • c (g⁻¹ * h)` of a continuous one-cocycle, a homogeneous
one-cochain in Mathlib's complex. -/
def homCochain1 (c : contZ1 X) : X.ρ.coind₁.coind₁.invariants :=
  ⟨ContinuousMap.curry ⟨fun p : G × G ↦ X.ρ p.1 ((c : G → X) (p.1⁻¹ * p.2)),
      hX.comp (continuous_fst.prodMk ((mem_contZ1_iff.mp c.2).1.comp
        (continuous_fst.inv.mul continuous_snd)))⟩, by
    intro g
    ext h k
    change X.ρ g (X.ρ (g⁻¹ * h) ((c : G → X) ((g⁻¹ * h)⁻¹ * (g⁻¹ * k)))) =
      X.ρ h ((c : G → X) (h⁻¹ * k))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]⟩

/-- The value of the homogeneous form. -/
theorem homCochain1_apply (c : contZ1 X) (g h : G) :
    (homCochain1 hX c).val g h = X.ρ g ((c : G → X) (g⁻¹ * h)) :=
  rfl

/-- The homogeneous form of a cocycle is a homogeneous cocycle. -/
theorem d_homCochain1 (c : contZ1 X) :
    ((TopRep.homogeneousCochains X).d 1 2).hom (homCochain1 hX c) = 0 := by
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  ext g h k
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change X.ρ h ((c : G → X) (h⁻¹ * k)) -
    (X.ρ g ((c : G → X) (g⁻¹ * k)) - X.ρ g ((c : G → X) (g⁻¹ * h))) = (0 : X)
  rw [show g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) by rw [mul_assoc, mul_inv_cancel_left],
    (mem_contZ1_iff.mp c.2).2 (g⁻¹ * h) (h⁻¹ * k), map_add, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel_left]
  abel

/-- The homogeneous form of a continuous one-cocycle, as an element of the kernel of the
degree-one differential. -/
def toKer : contZ1 X →+ TopModuleCat.ker ((TopRep.homogeneousCochains X).d 1 2) where
  toFun c := ⟨(homCochain1 hX c :), d_homCochain1 hX c⟩
  map_zero' := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_))
    change X.ρ g (((0 : contZ1 X) : G → X) (g⁻¹ * h)) = 0
    simp
  map_add' c d := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_))
    change X.ρ g (((c + d : contZ1 X) : G → X) (g⁻¹ * h)) =
      X.ρ g ((c : G → X) (g⁻¹ * h)) + X.ρ g ((d : G → X) (g⁻¹ * h))
    simp

variable (X) in
/-- The kernel of the degree-one differential is the object of cocycles. -/
def kerIsoCocycles :
    TopModuleCat.ker ((TopRep.homogeneousCochains X).d 1 2) ≅ ContinuousCohomology.cocycles X 1 :=
  IsLimit.conePointUniqueUpToIso (TopModuleCat.isLimitKer _)
    ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))

/-- The class in `H¹(G, X)` of a continuous one-cocycle. -/
def cocycleClass : contZ1 X →+ continuousCohomology 1 X :=
  ((ContinuousCohomology.π X 1).hom.toLinearMap.toAddMonoidHom.comp
    (kerIsoCocycles X).hom.hom.toLinearMap.toAddMonoidHom).comp (toKer hX)

/-- Coboundaries have class zero. -/
theorem cocycleClass_coboundary (t : X) :
    cocycleClass hX ⟨_, coboundary_mem_contZ1 hX t⟩ = 0 := by
  let f : (TopRep.homogeneousCochains X).X 0 :=
    (⟨⟨fun g ↦ X.ρ g t, hX.comp (continuous_id.prodMk continuous_const)⟩, by
      intro g
      ext h
      change X.ρ g (X.ρ (g⁻¹ * h) t) = X.ρ h t
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩ : X.ρ.coind₁.invariants)
  have key : toKer hX ⟨_, coboundary_mem_contZ1 hX t⟩ =
      (kerIsoCocycles X).inv (((TopRep.homogeneousCochains X).toCycles 0 1) f) := by
    apply Subtype.ext
    have e1 := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp
      (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
      WalkingParallelPair.zero) (((TopRep.homogeneousCochains X).toCycles 0 1) f)
    have e2 := ConcreteCategory.congr_hom ((TopRep.homogeneousCochains X).toCycles_i 0 1) f
    simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at e1 e2
    refine (?_ : _ = ((TopRep.homogeneousCochains X).d 0 1) f).trans (e1.trans e2).symm
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply]
    ext g h
    simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
      ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
      ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    change X.ρ g (X.ρ (g⁻¹ * h) t - t) = X.ρ h t - X.ρ g t
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  change (ContinuousCohomology.π X 1) ((kerIsoCocycles X).hom (toKer hX _)) = 0
  rw [key, Iso.inv_hom_id_apply]
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  simp

/-- The inclusion of cycles, applied to the image of an element of the kernel. -/
theorem iCycles_kerIsoCocycles_hom (w : TopModuleCat.ker ((TopRep.homogeneousCochains X).d 1 2)) :
    (TopRep.homogeneousCochains X).iCycles 1 ((kerIsoCocycles X).hom w) =
      TopModuleCat.kerι _ w := by
  have := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    WalkingParallelPair.zero) w
  simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at this
  exact this

/-- An invariant homogeneous one-cochain is determined by its values at `(1, g)`. -/
theorem invariant_cochain1_apply (F : X.ρ.coind₁.coind₁.invariants) (g h : G) :
    X.ρ g ((F : C(G, C(G, X))) 1 (g⁻¹ * h)) = (F : C(G, C(G, X))) g h := by
  simpa using congr($(F.2 g) g h)

/-- **Every class in `H¹(G, X)` is the class of a continuous one-cocycle**: a homogeneous cocycle
`F` is the homogeneous form of `g ↦ F (1, g)`. -/
theorem cocycleClass_surjective : Function.Surjective (cocycleClass hX) := by
  intro y
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective _ 1 y
  let F : X.ρ.coind₁.coind₁.invariants := (TopRep.homogeneousCochains X).iCycles 1 z
  have hd (g h k : G) : (F : C(G, C(G, X))) h k -
      ((F : C(G, C(G, X))) g k - (F : C(G, C(G, X))) g h) = 0 := by
    have e := HomologicalComplex.d_iCycles_apply (TopRep.homogeneousCochains X) 2 z
    have e2 := congrArg Subtype.val e
    rw [TopRep.homogeneousCochains.d_apply] at e2
    have e' := congr(($e2 : C(G, C(G, C(G, X)))) g h k)
    simpa only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
      ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
      ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ZeroMemClass.coe_zero, ContinuousMap.zero_apply] using e'
  refine ⟨⟨fun g ↦ (F : C(G, C(G, X))) 1 g, ((F : C(G, C(G, X))) 1).continuous,
    fun g h ↦ ?_⟩, ?_⟩
  · have h1 := invariant_cochain1_apply F g (g * h)
    rw [inv_mul_cancel_left] at h1
    have h2 := hd 1 g (g * h)
    rw [sub_eq_zero] at h2
    change (F : C(G, C(G, X))) 1 (g * h) = (F : C(G, C(G, X))) 1 g + X.ρ g _
    rw [h1, h2]
    abel
  · change ContinuousCohomology.π X 1 ((kerIsoCocycles X).hom (toKer hX _)) = _
    congr 1
    apply HomologicalComplex.iCycles_injective
    rw [iCycles_kerIsoCocycles_hom]
    apply Subtype.ext
    ext g h
    exact invariant_cochain1_apply F g h

/-- **A one-cocycle has class zero exactly when it is a coboundary** `g ↦ g • t - t`. -/
theorem cocycleClass_eq_zero_iff (c : contZ1 X) :
    cocycleClass hX c = 0 ↔ ∃ t : X, ∀ g, (c : G → X) g = X.ρ g t - t := by
  constructor
  · intro h
    change ContinuousCohomology.π X 1 ((kerIsoCocycles X).hom (toKer hX c)) = 0 at h
    rw [HomologicalComplex.homologyπ_eq_zero_iff _ _ (m := 0) (by simp)] at h
    obtain ⟨f, hf⟩ := h
    have e := congr((TopRep.homogeneousCochains X).iCycles 1 $hf)
    rw [HomologicalComplex.iCycles_toCycles_apply, iCycles_kerIsoCocycles_hom] at e
    have e2 := congrArg Subtype.val e
    rw [TopRep.homogeneousCochains.d_apply] at e2
    let f' : X.ρ.coind₁.invariants := f
    refine ⟨(f' : C(G, X)) 1, fun g ↦ ?_⟩
    have e' := congr(($e2 : C(G, C(G, X))) 1 g)
    simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
      ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
      ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at e'
    have hf' : X.ρ g ((f' : C(G, X)) (g⁻¹ * g)) = (f' : C(G, X)) g := by
      simpa using congr($(f'.2 g) g)
    rw [inv_mul_cancel] at hf'
    have e'' : X.ρ 1 ((c : G → X) (1⁻¹ * g)) = (f' : C(G, X)) g - (f' : C(G, X)) 1 := e'.symm
    rw [hf', ← e'']
    simp
  · rintro ⟨t, ht⟩
    rw [show c = ⟨_, coboundary_mem_contZ1 hX t⟩ from Subtype.ext (funext ht)]
    exact cocycleClass_coboundary hX t

end

section Naturality

noncomputable section

universe v

variable {R : Type*} [Ring R] [TopologicalSpace R] {G H : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Pulling a continuous one-cocycle back along `φ` and pushing it along `f`. -/
theorem comp_mem_contZ1 (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) (c : contZ1 X) :
    (fun h ↦ f.hom ((c : G → X) (φ h))) ∈ contZ1 Y := by
  refine ⟨f.hom.cont.comp ((mem_contZ1_iff.mp c.2).1.comp φ.continuous), fun g h ↦ ?_⟩
  dsimp only
  rw [map_mul, (mem_contZ1_iff.mp c.2).2, map_add]
  congr 1
  exact congr($(f.hom.isIntertwining' g) ((c : G → X) (φ h)))

/-- The class of a continuous one-cocycle, unfolded. -/
theorem cocycleClass_apply (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (c : contZ1 X) :
    cocycleClass hX c = ContinuousCohomology.π X 1 ((kerIsoCocycles X).hom (toKer hX c)) :=
  rfl

/-- **Naturality of cocycle classes**: `ContinuousCohomology.map φ f` sends the class of `c` to the
class of `h ↦ f (c (φ h))`. -/
theorem map_cocycleClass (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (hY : Continuous fun p : H × Y ↦ Y.ρ p.1 p.2)
    (c : contZ1 X) :
    ContinuousCohomology.map φ f 1 (cocycleClass hX c) =
      cocycleClass hY ⟨_, comp_mem_contZ1 φ f c⟩ := by
  rw [cocycleClass_apply, cocycleClass_apply, ← ConcreteCategory.comp_apply,
    ContinuousCohomology.π_map, ConcreteCategory.comp_apply]
  congr 1
  set z := ContinuousCohomology.cocyclesMap φ f 1 ((kerIsoCocycles X).hom (toKer hX c))
  rw [← Iso.inv_hom_id_apply (kerIsoCocycles Y) z]
  congr 1
  apply Subtype.ext
  have e1 := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp
    (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains Y).cyclesIsKernel 1 2 (by simp))
    WalkingParallelPair.zero) z
  have e2 := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (ContinuousCohomology.cochainsMap φ f) 1)
    ((kerIsoCocycles X).hom (toKer hX c))
  have e3 : (TopRep.homogeneousCochains X).iCycles 1 ((kerIsoCocycles X).hom (toKer hX c)) =
      TopModuleCat.kerι _ (toKer hX c) := by
    have := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
      (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
      WalkingParallelPair.zero) (toKer hX c)
    simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at this
    exact this
  simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at e1 e2
  refine e1.trans (e2.trans ?_)
  rw [e3]
  apply Subtype.ext
  ext h₁ h₂
  change f.hom (X.ρ (φ h₁) ((c : G → X) ((φ h₁)⁻¹ * φ h₂))) =
    Y.ρ h₁ (f.hom ((c : G → X) (φ (h₁⁻¹ * h₂))))
  rw [map_mul, map_inv]
  exact congr($(f.hom.isIntertwining' h₁) _)

end

end Naturality

end SectionConjecture.Standard
