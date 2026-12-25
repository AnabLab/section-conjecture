import SectionConjecture.Standard.ContinuousCocycles
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology

/-!
# Representatives of continuous cohomology classes in degree one

For a jointly continuous action, evaluation of a homogeneous cocycle at `(1, g)` gives a
continuous crossed homomorphism. Evaluating a boundary at the same pair identifies the
kernel of `cocycleClass`.
-/

open CategoryTheory Limits

namespace SectionConjecture.Standard

variable {R G : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : TopRep R G} (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)

/-- Every class in continuous `H¹(G, X)` has a continuous one-cocycle representative. -/
theorem cocycleClass_surjective : Function.Surjective (cocycleClass hX) := by
  intro z
  obtain ⟨y, hy⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective 1 z
  let k := (kerIsoCocycles X).inv y
  let F : X.ρ.coind₁.coind₁.invariants := k.val
  have he (g h : G) : X.ρ g (F.val 1 (g⁻¹ * h)) = F.val g h := by
    have e := congr($(F.property g) g h)
    change X.ρ g (F.val (g⁻¹ * g) (g⁻¹ * h)) = F.val g h at e
    rwa [inv_mul_cancel] at e
  have hc : (fun g ↦ F.val 1 g) ∈ contZ1 X := by
    refine ⟨(F.val 1).continuous, fun g h ↦ ?_⟩
    have hd : ((TopRep.homogeneousCochains X).d 1 2).hom F = 0 := k.property
    have e := congrArg Subtype.val hd
    rw [TopRep.homogeneousCochains.d_apply] at e
    have e' := congr($(e) 1 g (g * h))
    change F.val g (g * h) - (F.val 1 (g * h) - F.val 1 g) = 0 at e'
    rw [← he g (g * h), inv_mul_cancel_left, sub_eq_zero] at e'
    exact sub_eq_iff_eq_add'.mp e'.symm
  have hk : toKer hX ⟨_, hc⟩ = k := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_))
    exact he g h
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [cocycleClass_apply, hk]
  dsimp only [k]
  rw [Iso.inv_hom_id_apply]
  exact hy

/-- A continuous one-cocycle of class zero is a coboundary. -/
theorem coboundary_of_cocycleClass_eq_zero (c : contZ1 X) (hc : cocycleClass hX c = 0) :
    ∃ t : X, ∀ g, (c : G → X) g = X.ρ g t - t := by
  rw [cocycleClass_apply] at hc
  obtain ⟨f, hf⟩ := ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff 1
    (m := 0) (by simp)).mp hc
  have e1 := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp
    (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    WalkingParallelPair.zero) (((TopRep.homogeneousCochains X).toCycles 0 1) f)
  have e2 := ConcreteCategory.congr_hom ((TopRep.homogeneousCochains X).toCycles_i 0 1) f
  simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at e1 e2
  have hd : ((kerIsoCocycles X).inv (((TopRep.homogeneousCochains X).toCycles 0 1) f)).val =
      ((TopRep.homogeneousCochains X).d 0 1) f := e1.trans e2
  change ((TopRep.homogeneousCochains X).toCycles 0 1) f =
    (kerIsoCocycles X).hom (toKer hX c) at hf
  rw [hf, Iso.hom_inv_id_apply] at hd
  let F : X.ρ.coind₁.invariants := f
  refine ⟨F.val 1, fun g ↦ ?_⟩
  have e := congrArg Subtype.val hd
  rw [TopRep.homogeneousCochains.d_apply] at e
  have e' := congr($(e) 1 g)
  change X.ρ 1 ((c : G → X) (1⁻¹ * g)) = F.val g - F.val 1 at e'
  have h := congr($(F.property g) g)
  change X.ρ g (F.val (g⁻¹ * g)) = F.val g at h
  rw [inv_mul_cancel] at h
  simpa [h] using e'

end SectionConjecture.Standard
