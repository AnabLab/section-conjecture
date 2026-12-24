import SectionConjecture.Standard.CocycleRepresentatives
import Mathlib.GroupTheory.QuotientGroup.Finite
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.Topology.Compactness.InverseSystem

/-!
# Detection in degree two by finite coefficient systems

The fibres of the differential on one-cochains are finite when both the coefficients and
`H¹` are finite. A compatible family of coboundaries then admits a compatible family of
primitives, even when the transition maps on primitives are not surjective.
-/

open CategoryTheory TauCeti

namespace SectionConjecture.Standard

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem finite_homogeneousCycles_one (Y : TopRep ℤ G) [Finite Y]
    [Finite (continuousCohomology 1 Y)] : Finite (Y.homogeneousCochains.cycles 1) := by
  let C := Y.homogeneousCochains
  have : Finite (C.X 0) := by
    let ev (f : C.X 0) : Y := f.val 1
    have he (f : C.X 0) (g : G) : Y.ρ g (ev f) = f.val g := by
      have hg := congr($(f.property g) g)
      change Y.ρ g (f.val (g⁻¹ * g)) = f.val g at hg
      simpa only [inv_mul_cancel, ev] using hg
    apply Finite.of_injective ev
    intro f h e
    exact Subtype.ext (ContinuousMap.ext fun g ↦ (he f g).symm.trans
      ((congrArg (Y.ρ g) e).trans (he h g)))
  let : Fintype (C.X 0) := Fintype.ofFinite _
  let : Fintype (continuousCohomology 1 Y) := Fintype.ofFinite _
  let f := (C.toCycles 0 1).hom.toLinearMap.toAddMonoidHom
  let g := (C.homologyπ 1).hom.toLinearMap.toAddMonoidHom
  have hexact : g.ker ≤ f.range := by
    intro x hx
    change C.homologyπ 1 x = 0 at hx
    obtain ⟨v, hv⟩ := (C.homologyπ_eq_zero_iff 1 (m := 0) (by simp)).mp hx
    exact ⟨v, hv⟩
  let := AddGroup.fintypeOfKerLeRange f g hexact
  exact Finite.of_fintype _

/-- For finite coefficients and finite continuous `H¹`, a two-cochain has finitely many
one-cochains whose differential equals it. -/
theorem finite_homogeneousCochains_primitives (Y : TopRep ℤ G) [Finite Y]
    [Finite (continuousCohomology 1 Y)] (u : Y.homogeneousCochains.X 2) :
    Finite {t : Y.homogeneousCochains.X 1 // Y.homogeneousCochains.d 1 2 t = u} := by
  let C := Y.homogeneousCochains
  let P := {t : C.X 1 // C.d 1 2 t = u}
  change Finite P
  by_cases h : Nonempty P
  · obtain ⟨base⟩ := h
    have := finite_homogeneousCycles_one Y
    let shift (t : P) : C.cycles 1 := C.cyclesMkOfEq (t.val - base.val) 2 (by simp) (by
      rw [map_sub]
      change C.d 1 2 t.val - C.d 1 2 base.val = 0
      rw [t.property, base.property, sub_self])
    apply Finite.of_injective shift
    intro x y he
    have hxy : x.val - base.val = y.val - base.val := by
      simpa only [shift, C.iCycles_cyclesMkOfEq] using congrArg (fun z ↦ C.iCycles 1 z) he
    exact Subtype.ext (sub_left_inj.mp hxy)
  · have : IsEmpty P := ⟨fun t ↦ h ⟨t⟩⟩
    infer_instance

/-- Finite sets of primitives and lifting of compatible one-cochains ensure that the coefficient
projections jointly detect classes in continuous cohomology in degree two. -/
theorem eq_zero_of_all_coeffMap_eq_zero_H2 {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : TopRep ℤ G} {Y : ℕ → TopRep ℤ G}
    (q : ∀ n, X ⟶ Y n) (r : ∀ n, Y (n + 1) ⟶ Y n)
    (hqr : ∀ n, q (n + 1) ≫ r n = q n)
    (hinj : ∀ {a b : X}, (∀ n, (q n).hom a = (q n).hom b) → a = b)
    (hlift : ∀ (f : ∀ n, (Y n).homogeneousCochains.X 1),
      (∀ n, (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (r n)).f 1
        (f (n + 1)) = f n) →
      ∃ g : X.homogeneousCochains.X 1, ∀ n,
        (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (q n)).f 1 g = f n)
    (hfinite : ∀ n (u : (Y n).homogeneousCochains.X 2),
      Finite {t : (Y n).homogeneousCochains.X 1 // (Y n).homogeneousCochains.d 1 2 t = u})
    (x : continuousCohomology 2 X)
    (hx : ∀ n, ContinuousCohomology.coeffMap (q n) 2 x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := X.homogeneousCochains.homologyπ_surjective 2 x
  let project (n : ℕ) := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (q n)
  let transition (n : ℕ) := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (r n)
  let c := X.homogeneousCochains.iCycles 2 z
  let u (n : ℕ) := (project n).f 2 c
  let P (n : ℕ) := {t : (Y n).homogeneousCochains.X 1 // (Y n).homogeneousCochains.d 1 2 t = u n}
  have : ∀ n, Finite (P n) := fun n ↦ hfinite n (u n)
  have : ∀ n, Nonempty (P n) := by
    intro n
    have hπ :=
      (ContinuousCohomology.map_π_apply (X := X) (ContinuousMonoidHom.id G) (q n) 2 z).symm.trans
        (hx n)
    obtain ⟨t, ht⟩ :=
      ((Y n).homogeneousCochains.homologyπ_eq_zero_iff 2 (m := 1) (by simp)).mp hπ
    refine ⟨⟨t, ?_⟩⟩
    have e := ConcreteCategory.congr_hom ((Y n).homogeneousCochains.toCycles_i 1 2) t
    refine e.symm.trans ?_
    rw [ConcreteCategory.comp_apply]
    change (Y n).homogeneousCochains.toCycles 1 2 t = _ at ht
    rw [ht]
    exact ContinuousCohomology.iCycles_cocyclesMap_apply (X := X)
      (ContinuousMonoidHom.id G) (q n) 2 z
  have htransition (n : ℕ) : (transition n).f 2 (u (n + 1)) = u n := by
    apply Subtype.ext
    ext a b d
    change (r n).hom ((q (n + 1)).hom (c.val a b d)) = (q n).hom (c.val a b d)
    exact congrArg (fun m : X ⟶ Y n ↦ m.hom (c.val a b d)) (hqr n)
  let step (n : ℕ) (t : P (n + 1)) : P n := ⟨(transition n).f 1 t.val, by
    have e := ConcreteCategory.congr_hom ((transition n).comm 1 2) t.val
    simp only [ConcreteCategory.comp_apply] at e
    rw [e, t.property, htransition]⟩
  obtain ⟨s, hs⟩ := exists_forall_map_succ_eq_of_finite step
  obtain ⟨g, hg⟩ := hlift (fun n ↦ (s n).val) fun n ↦ congrArg Subtype.val (hs n)
  apply (X.homogeneousCochains.homologyπ_eq_zero_iff 2 (m := 1) (by simp)).mpr
  refine ⟨g, X.homogeneousCochains.iCycles_injective 2 ?_⟩
  have e := ConcreteCategory.congr_hom (X.homogeneousCochains.toCycles_i 1 2) g
  refine e.trans ?_
  have hproj (n : ℕ) : (project n).f 2 (X.homogeneousCochains.d 1 2 g) = u n := by
    have h := ConcreteCategory.congr_hom ((project n).comm 1 2) g
    simp only [ConcreteCategory.comp_apply] at h
    rw [← h, hg n]
    exact (s n).property
  apply Subtype.ext
  ext a b d
  apply hinj
  intro n
  exact congrArg (fun v : (Y n).homogeneousCochains.X 2 ↦ v.val a b d) (hproj n)

end SectionConjecture.Standard
