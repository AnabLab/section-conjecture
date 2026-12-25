import SectionConjecture.Standard.PermutationModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Shapiro's lemma and duality for a twisted permutation representation

Let `Y` be the space of functions on a finite `G`-set with values in `X`, with the diagonal
action. For each point, restriction to its open stabilizer and evaluation there induce a
surjection on cohomology. Extending a cochain equivariantly over that orbit gives the inverse
on the orbit summand (`sh_surjective_and_proj`).

For the pairing in §5 of the manuscript (splitglobal.tex, lines 333–337), the dot product is
the trace of the pointwise product. On one orbit the composite of the diagonal map with
projection and trace is multiplication by the orbit size. This detects the top-degree cup
product when the top cohomology groups are lines, giving `perfect`.
-/

noncomputable section

open CategoryTheory ContRepresentation TauCeti
open scoped Classical

namespace SectionConjecture

section Helpers

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A sum of maps of representations, evaluated. -/
theorem TopRep.sum_hom_apply {A B : TopRep R G} {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B))
    (v : A.V) : (∑ i ∈ s, f i).hom v = ∑ i ∈ s, (f i).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TopRep.hom_add,
      ContIntertwiningMap.add_apply, ih]

omit [IsTopologicalRing R] in
/-- A finite sum of coefficient maps on cohomology, evaluated on a class. -/
theorem ContinuousCohomology.coeffMap_finset_sum_apply {X Y : TopRep R G} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (n : ℕ) (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap (∑ i ∈ s, f i) n z =
      ∑ i ∈ s, ContinuousCohomology.coeffMap (f i) n z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change (TauCeti.ContinuousCohomology.continuousCohomologyFunctor R G n).map
      (0 : X ⟶ Y) z = 0
    rw [Functor.map_zero]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact ConcreteCategory.congr_hom
      (TauCeti.ContinuousCohomology.map_add (ContinuousMonoidHom.id G) (f a) (∑ i ∈ s, f i) n) z

omit [IsTopologicalRing R] in
/-- Coefficient maps are linear in the morphism: a scalar multiple, evaluated. -/
theorem ContinuousCohomology.coeffMap_smul_apply {X Y : TopRep R G} (a : R) (f : X ⟶ Y) (n : ℕ)
    (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap (a • f) n z = a • ContinuousCohomology.coeffMap f n z :=
  ConcreteCategory.congr_hom
    (Functor.map_smul (TauCeti.ContinuousCohomology.continuousCohomologyFunctor R G n) a f) z

end Helpers

end SectionConjecture

namespace SectionConjecture.Standard.OrbitShapiro

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type} [MulAction G I] {X Y : TopRep.{0} R G}

/-- A representation on functions on a finite set with coefficients in another
representation, written by giving its coordinate isomorphism. -/
structure Coordinates (G : Type) [Group G] (I : Type) [MulAction G I] (X Y : TopRep.{0} R G) where
  e : Y.V ≃L[R] (I → X.V)
  comm : ∀ (g : G) (i : I) (y : Y.V), e (Y.ρ g y) (g • i) = X.ρ g (e y i)

variable (d : Coordinates G I X Y)

/-- Evaluation at one point intertwines the action of its stabilizer. -/
def eval (i : I) : TopRep.res (MulAction.stabilizer G i).subtype Y ⟶
    TopRep.res (MulAction.stabilizer G i).subtype X :=
  TopRep.ofHom
    { toContinuousLinearMap := (ContinuousLinearMap.proj i).comp d.e.toContinuousLinearMap
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun y ↦ by
        change d.e (Y.ρ (g : G) y) i = X.ρ (g : G) (d.e y i)
        have h := d.comm g.1 i y
        rw [show (g : G) • i = i from g.2] at h
        exact h }

/-- Restriction to a stabilizer followed by evaluation. -/
abbrev sh (i : I) (n : ℕ) :=
  ContinuousCohomology.map (permRep.subtypeHom (MulAction.stabilizer G i)) (eval d i) n

private def coordProj (i : I) : (I → X.V) →L[R] (I → X.V) :=
  ContinuousLinearMap.pi fun j ↦
    if j ∈ MulAction.orbit G i then ContinuousLinearMap.proj j else 0

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem coordProj_apply (i : I) (y : I → X.V) (j : I) :
    coordProj (X := X) i y j = if j ∈ MulAction.orbit G i then y j else 0 := by
  rw [coordProj, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Projection onto the functions supported on the orbit of a point. -/
def proj (i : I) : Y ⟶ Y :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        d.e.symm.toContinuousLinearMap.comp ((coordProj i).comp d.e.toContinuousLinearMap)
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun y ↦ by
        apply d.e.injective
        funext j
        obtain ⟨j, rfl⟩ := (MulAction.bijective g).surjective j
        change d.e (d.e.symm (coordProj i (d.e (Y.ρ g y)))) (g • j) =
          d.e (Y.ρ g (d.e.symm (coordProj i (d.e y)))) (g • j)
        rw [ContinuousLinearEquiv.apply_symm_apply, coordProj_apply, d.comm, d.comm,
          ContinuousLinearEquiv.apply_symm_apply, coordProj_apply]
        have hj : g • j ∈ MulAction.orbit G i ↔ j ∈ MulAction.orbit G i := by
          constructor
          · rintro ⟨a, ha⟩
            change a • i = g • j at ha
            refine ⟨g⁻¹ * a, ?_⟩
            change (g⁻¹ * a) • i = j
            rw [mul_smul, ha, inv_smul_smul]
          · rintro ⟨a, rfl⟩
            exact ⟨g * a, mul_smul _ _ _⟩
        rw [hj]
        split_ifs <;> simp }

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem proj_apply (i : I) (y : Y.V) (j : I) :
    d.e ((proj d i).hom y) j = if j ∈ MulAction.orbit G i then d.e y j else 0 := by
  change d.e (d.e.symm (coordProj i (d.e y))) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply, coordProj_apply]

/-- The diagonal map to the functions on the coordinate set. -/
def const : X ⟶ Y :=
  TopRep.ofHom
    { toContinuousLinearMap := d.e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id R X.V)
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        apply d.e.injective
        funext j
        obtain ⟨i, rfl⟩ := (MulAction.bijective g).surjective j
        change d.e (d.e.symm (fun _ ↦ X.ρ g x)) (g • i) =
          d.e (Y.ρ g (d.e.symm (fun _ ↦ x))) (g • i)
        rw [ContinuousLinearEquiv.apply_symm_apply, d.comm,
          ContinuousLinearEquiv.apply_symm_apply] }

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem const_apply (x : X.V) (j : I) : d.e ((const d).hom x) j = x := by
  change d.e (d.e.symm (fun _ ↦ x)) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Summation over the coordinate set. -/
def trace [Finite I] : Y ⟶ X :=
  letI := Fintype.ofFinite I
  TopRep.ofHom
    { toContinuousLinearMap := (∑ j : I, ContinuousLinearMap.proj j).comp d.e.toContinuousLinearMap
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun y ↦ by
        simp only [ContinuousLinearMap.comp_apply, sum_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, map_sum]
        calc
          ∑ j : I, d.e (Y.ρ g y) j = ∑ j : I, d.e (Y.ρ g y) (g • j) :=
            (Equiv.sum_comp (MulAction.toPerm g) (fun j ↦ d.e (Y.ρ g y) j)).symm
          _ = _ := Finset.sum_congr rfl fun j _ ↦ d.comm g j y }

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem trace_apply [Fintype I] (y : Y.V) : (trace d).hom y = ∑ j : I, d.e y j := by
  change (∑ j ∈ @Finset.univ I (Fintype.ofFinite I), ContinuousLinearMap.proj j) (d.e y) = _
  rw [sum_apply]
  simp only [ContinuousLinearMap.proj_apply]
  have h : @Finset.univ I (Fintype.ofFinite I) = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ @Finset.mem_univ I (Fintype.ofFinite I) j)
  rw [h]

omit [IsTopologicalRing R] in
/-- The linear map induced on continuous cohomology by a coefficient morphism. -/
def onH {X Y : TopRep.{0} R G} (f : X ⟶ Y) (n : ℕ) :
    continuousCohomology n X →ₗ[R] continuousCohomology n Y :=
  (ContinuousCohomology.coeffMap f n).hom.toLinearMap

omit [IsTopologicalRing R] in
@[simp]
theorem onH_apply {X Y : TopRep.{0} R G} (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X) :
    onH f n x = ContinuousCohomology.coeffMap f n x := rfl

omit [IsTopologicalRing R] in
@[simp]
theorem onH_id (n : ℕ) (x : continuousCohomology n X) : onH (𝟙 X) n x = x := by
  rw [onH_apply, ContinuousCohomology.coeffMap_id]
  rfl

omit [IsTopologicalRing R] in
/-- Composition of coefficient maps induces composition on cohomology. -/
theorem onH_comp {Z : TopRep.{0} R G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : continuousCohomology n X) : onH (f ≫ g) n x = onH g n (onH f n x) := by
  simp only [onH_apply, ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply]

omit [IsTopologicalRing R] in
/-- The orbit projections detect cohomology classes. -/
theorem eq_zero_of_onH_proj [Finite I] (n : ℕ) (a : continuousCohomology n Y)
    (ha : ∀ i : I, onH (proj d i) n a = 0) : a = 0 := by
  let O := MulAction.orbitRel.Quotient G I
  let : Fintype O := Fintype.ofFinite _
  have horb (j : I) (o : O) :
      j ∈ MulAction.orbit G (Quotient.out o) ↔ (Quotient.mk'' j : O) = o := by
    rw [← MulAction.orbitRel.Quotient.orbit_mk, Quotient.out_eq']
    exact MulAction.orbitRel.Quotient.mem_orbit
  have hsum : ∑ o : O, proj d (Quotient.out o) = 𝟙 Y := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro y
    apply d.e.injective
    funext j
    change d.e ((∑ o : O, proj d (Quotient.out o)).hom y) j = d.e y j
    rw [TopRep.sum_hom_apply, map_sum, Finset.sum_apply]
    change ∑ o : O, d.e ((proj d (Quotient.out o)).hom y) j = d.e y j
    simp_rw [proj_apply, horb j]
    rw [Finset.sum_eq_single (Quotient.mk'' j : O)]
    · simp
    · intro o _ ho
      simp [Ne.symm ho]
    · simp
  rw [← onH_id n a, ← hsum, onH_apply, ContinuousCohomology.coeffMap_finset_sum_apply]
  simp only [← onH_apply, ha, Finset.sum_const_zero]

omit [IsTopologicalRing R] in
/-- Summing a constant over one orbit multiplies it by the size of that orbit. -/
theorem onH_trace_proj_const [Finite I] (i : I) (n : ℕ) (a : continuousCohomology n X) :
    onH (trace d) n (onH (proj d i) n (onH (const d) n a)) =
      (Nat.card (MulAction.orbit G i) : R) • a := by
  let : Fintype I := Fintype.ofFinite I
  have hcard : (Finset.univ.filter fun j ↦ j ∈ MulAction.orbit G i).card =
      Nat.card (MulAction.orbit G i) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (fun j ↦ by simp)).symm
  have he : const d ≫ proj d i ≫ trace d = (Nat.card (MulAction.orbit G i) : R) • 𝟙 X := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro x
    change (trace d).hom ((proj d i).hom ((const d).hom x)) =
      ((Nat.card (MulAction.orbit G i) : R) • 𝟙 X).hom x
    rw [trace_apply]
    simp only [proj_apply, const_apply, TopRep.hom_smul, ContIntertwiningMap.smul_apply]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]
    rfl
  rw [← onH_comp, ← onH_comp, he, onH_apply, ContinuousCohomology.coeffMap_smul_apply,
    ← onH_apply, onH_id]

omit [IsTopologicalRing R] in
/-- Evaluation at a point only sees the cohomology supported on its orbit. -/
theorem sh_proj (i : I) (n : ℕ) (a : continuousCohomology n Y) :
    sh d i n (onH (proj d i) n a) = sh d i n a := by
  let v := permRep.subtypeHom (MulAction.stabilizer G i)
  have he : (TopRep.resFunctor v.toMonoidHom).map (proj d i) ≫ eval d i =
      eval d i ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro y
    change d.e ((proj d i).hom y) i = d.e y i
    simp [MulAction.mem_orbit_self]
  have h := TauCeti.ContinuousCohomology.map_comp_coeffMap v (eval d i)
    (eval d i) (proj d i) (𝟙 _) he n
  rw [ContinuousCohomology.coeffMap_id, Category.comp_id] at h
  exact (ConcreteCategory.congr_hom h a).symm

section
open _root_.TopRep

variable (i : I)

local notation "H" => MulAction.stabilizer G i

private abbrev coordinate (j : I) : Y.V →L[R] X.V :=
  (ContinuousLinearMap.proj j).comp d.e.toContinuousLinearMap

private def liftHom (m : ℕ) : TopRep.res (H).subtype (resolutionX Y m) ⟶
    TopRep.res (H).subtype (resolutionX X m) :=
  TopRep.ofHom
    { toContinuousLinearMap := Shapiro.lift (coordinate d i) m
      isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun v ↦ Shapiro.lift_comm (h : G)
        (fun y ↦ by
          change d.e (Y.ρ h.1 y) i = X.ρ h.1 (d.e y i)
          simpa only [MulAction.mem_stabilizer_iff.mp h.2] using d.comm h.1 i y) m v }

omit [IsTopologicalRing R] in
private theorem resolutionMap_eval : ∀ m v,
    (ContinuousCohomology.resolutionMap (permRep.subtypeHom H) (eval d i) m).hom v =
      (Shapiro.resMap H X m).hom (Shapiro.lift (coordinate d i) m v)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun h ↦ resolutionMap_eval m (F h)

/-- Evaluate at the marked coordinate while retaining the variables in `G`. -/
def evalChain : homogeneousCochains Y ⟶
    ((invariantsFunctor R H).mapHomologicalComplex _).obj (Shapiro.resComplex H X) where
  f n := invariantsResMap (Shapiro.ι H : H →* G) (liftHom d i (n + 1))
  comm' n m hnm := by
    subst hnm
    rw [homogeneousCochains.d_eq]
    simp only [CochainComplex.of_d, Functor.mapHomologicalComplex_obj_d]
    ext v : 2
    exact Subtype.ext (Shapiro.lift_d (coordinate d i) (n + 1) v.1).symm

omit [IsTopologicalRing R] in
/-- The Shapiro map on cochains is evaluation followed by restriction of variables. -/
theorem cochainsMap_eq :
    ContinuousCohomology.cochainsMap (permRep.subtypeHom H) (eval d i) =
      evalChain d i ≫ ((invariantsFunctor R H).mapHomologicalComplex _).map
        (Shapiro.resChain H X) := by
  ext n v : 3
  exact Subtype.ext (resolutionMap_eval d i (n + 1) v.1)

section Frobenius

variable [Finite I]

attribute [local instance] Fintype.ofFinite

private def singleton (j : I) : X.V →L[R] Y.V :=
  d.e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single R (fun _ : I ↦ X.V) j)

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] [Finite I] in
private theorem singleton_apply (j : I) (x : X.V) (a : I) :
    d.e (singleton d j x) a = (Pi.single j x : I → X.V) a := by
  simp [singleton]

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] [Finite I] in
private theorem singleton_comm (g : G) (j : I) (x : X.V) :
    singleton d (g • j) (X.ρ g x) = Y.ρ g (singleton d j x) := by
  apply d.e.injective
  funext a
  obtain ⟨b, rfl⟩ : ∃ b : I, g • b = a := ⟨g⁻¹ • a, smul_inv_smul _ _⟩
  rw [d.comm, singleton_apply, singleton_apply]
  by_cases h : j = b
  · subst b
    simp
  · have h' : g • j ≠ g • b := fun he ↦ h (MulAction.injective g he)
    rw [Pi.single_eq_of_ne (Ne.symm h'), Pi.single_eq_of_ne (Ne.symm h), map_zero]

private def representative (i j : I) : G :=
  if h : j ∈ MulAction.orbit G i then h.choose else 1

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite I] in
private theorem representative_smul {j : I} (hj : j ∈ MulAction.orbit G i) :
    representative (G := G) i j • i = j := by
  rw [representative, dite_eq_left hj]
  exact hj.choose_spec

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite I] in
private theorem smul_mem_orbit_iff' (g : G) (j : I) :
    g • j ∈ MulAction.orbit G i ↔ j ∈ MulAction.orbit G i := by
  constructor
  · rintro ⟨r, hr⟩
    change r • i = g • j at hr
    refine ⟨g⁻¹ * r, ?_⟩
    change (g⁻¹ * r) • i = j
    rw [mul_smul, hr, inv_smul_smul]
  · rintro ⟨r, hr⟩
    change r • i = j at hr
    refine ⟨g * r, ?_⟩
    change (g * r) • i = g • j
    rw [mul_smul, hr]

private def frob (m : ℕ) : (resolutionX X m).V →L[R] (resolutionX Y m).V :=
  ∑ j : I, if j ∈ MulAction.orbit G i then
    (Shapiro.lift (singleton d j) m).comp ((resolutionX X m).ρ (representative (G := G) i j)) else 0

omit [IsTopologicalRing R] in
private theorem frob_apply (m : ℕ) (v : (resolutionX X m).V) :
    frob d i m v = ∑ j : I, if j ∈ MulAction.orbit G i then
      Shapiro.lift (singleton d j) m ((resolutionX X m).ρ (representative (G := G) i j) v)
    else 0 := by
  rw [frob, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

omit [IsTopologicalRing R] in
private theorem frob_mem (m : ℕ) {v : (resolutionX X m).V}
    (hv : v ∈ (TopRep.res (H).subtype (resolutionX X m)).ρ.invariants) :
    frob d i m v ∈ (resolutionX Y m).ρ.invariants := fun g ↦ by
  rw [frob_apply, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MulAction.toPerm_apply]
  by_cases hj : j ∈ MulAction.orbit G i
  · rw [ite_eq_left hj, ite_eq_left ((smul_mem_orbit_iff' i g j).mpr hj),
      ← Shapiro.lift_comm g (singleton_comm d g j) m]
    congr 1
    let r := representative (G := G) i (g • j)
    let t := representative (G := G) i j
    have ht : t • i = j := representative_smul i hj
    have hr : r • i = g • j := representative_smul i ((smul_mem_orbit_iff' i g j).mpr hj)
    have hmem : r⁻¹ * (g * t) ∈ H := MulAction.mem_stabilizer_iff.mpr (by
      rw [mul_smul, mul_smul, ht, ← hr, inv_smul_smul])
    have hm (a b : G) : (resolutionX X m).ρ (a * b) v =
        (resolutionX X m).ρ a ((resolutionX X m).ρ b v) := by rw [map_mul]; rfl
    change (resolutionX X m).ρ g ((resolutionX X m).ρ t v) = (resolutionX X m).ρ r v
    rw [← hm, show g * t = r * ((⟨_, hmem⟩ : H) : G) by simp, hm]
    exact congrArg _ (hv ⟨_, hmem⟩)
  · rw [ite_eq_right hj, ite_eq_right ((smul_mem_orbit_iff' i g j).not.mpr hj), map_zero]

omit [IsTopologicalRing R] in
private theorem lift_frob (m : ℕ) {v : (resolutionX X m).V}
    (hv : v ∈ (TopRep.res (H).subtype (resolutionX X m)).ρ.invariants) :
    Shapiro.lift (coordinate d i) m (frob d i m v) = v := by
  rw [frob_apply, map_sum, Finset.sum_eq_single i]
  · have hi : i ∈ MulAction.orbit G i := ⟨1, one_smul _ _⟩
    rw [ite_eq_left hi, ← Shapiro.lift_comp, show coordinate d i ∘L singleton d i =
      ContinuousLinearMap.id R X.V from ContinuousLinearMap.ext fun x ↦ by
        change d.e (singleton d i x) i = x
        rw [singleton_apply, Pi.single_eq_same], Shapiro.lift_id]
    exact hv ⟨_, MulAction.mem_stabilizer_iff.mpr (representative_smul i hi)⟩
  · intro j _ hj
    by_cases hj' : j ∈ MulAction.orbit G i
    · rw [ite_eq_left hj', ← Shapiro.lift_comp, show coordinate d i ∘L singleton d j = 0 from
        ContinuousLinearMap.ext fun x ↦ by
          change d.e (singleton d j x) i = 0
          rw [singleton_apply, Pi.single_eq_of_ne (Ne.symm hj)], Shapiro.lift_zero]
    · rw [ite_eq_right hj', map_zero]
  · simp

omit [IsTopologicalRing R] in
private theorem frob_lift (q : Y ⟶ Y)
    (hq : ∀ y j, d.e (q.hom y) j = if j ∈ MulAction.orbit G i then d.e y j else 0)
    (m : ℕ) {v : (resolutionX Y m).V} (hv : v ∈ (resolutionX Y m).ρ.invariants) :
    frob d i m (Shapiro.lift (coordinate d i) m v) =
      Shapiro.lift q.hom.toContinuousLinearMap m v := by
  have hsum : (∑ j : I, if j ∈ MulAction.orbit G i then
      singleton d j ∘L coordinate d j else 0) = q.hom.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    apply d.e.injective
    funext j
    change d.e _ j = d.e (q.hom y) j
    rw [hq, sum_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases hj : j ∈ MulAction.orbit G i
      · rw [ite_eq_left hj, ite_eq_left hj]
        change d.e (singleton d j (d.e y j)) j = d.e y j
        rw [singleton_apply, Pi.single_eq_same]
      · rw [ite_eq_right hj, ite_eq_right hj, zero_apply, map_zero]
        rfl
    · intro a _ ha
      by_cases ha' : a ∈ MulAction.orbit G i
      · rw [ite_eq_left ha']
        change d.e (singleton d a (d.e y a)) j = 0
        rw [singleton_apply, Pi.single_eq_of_ne (Ne.symm ha)]
      · rw [ite_eq_right ha', zero_apply, map_zero]
        rfl
    · simp
  rw [← hsum, Shapiro.lift_sum, frob_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ MulAction.orbit G i
  · rw [ite_eq_left hj, ite_eq_left hj, Shapiro.lift_comp]
    let r := representative (G := G) i j
    have he := Shapiro.lift_comm (X := Y) (Y := X) (f := coordinate d (r • i))
      (f' := coordinate d i) r (d.comm r i) m v
    rw [show r • i = j from representative_smul i hj, hv] at he
    rw [← he]
  · rw [ite_eq_right hj, ite_eq_right hj, Shapiro.lift_zero]

omit [IsTopologicalRing R] in
private theorem frob_d (m : ℕ) (v : (resolutionX X m).V) :
    frob d i (m + 1) ((TopRep.d X m).hom v) = (TopRep.d Y m).hom (frob d i m v) := by
  rw [frob_apply, frob_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ MulAction.orbit G i
  · rw [ite_eq_left hj, ite_eq_left hj, ← Shapiro.lift_d]
    congr 1
    exact (DFunLike.congr_fun ((TopRep.d X m).hom.isIntertwining' (representative i j)) v).symm
  · rw [ite_eq_right hj, ite_eq_right hj, map_zero]

/-- Extend cochains equivariantly from one coordinate to its orbit. -/
def frobChain : ((invariantsFunctor R H).mapHomologicalComplex _).obj
    (Shapiro.resComplex H X) ⟶ homogeneousCochains Y where
  f n := TopModuleCat.ofHom ((frob d i (n + 1)).restrict fun _ hv ↦ frob_mem d i (n + 1) hv)
  comm' n m hnm := by
    subst hnm
    rw [homogeneousCochains.d_eq]
    simp only [CochainComplex.of_d, Functor.mapHomologicalComplex_obj_d]
    ext v : 2
    exact Subtype.ext (frob_d d i (n + 1) v.1).symm

omit [IsTopologicalRing R] in
/-- Evaluation recovers the cochain used to extend equivariantly over its orbit. -/
theorem frobChain_evalChain : frobChain d i ≫ evalChain d i = 𝟙 _ := by
  ext n v : 3
  exact Subtype.ext (lift_frob d i (n + 1) v.2)

omit [IsTopologicalRing R] in
private theorem resolutionMap_id_eq (q : Y ⟶ Y) : ∀ m v,
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) q m).hom v =
      Shapiro.lift q.hom.toContinuousLinearMap m v
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun g ↦ resolutionMap_id_eq q m (F g)

omit [IsTopologicalRing R] in
/-- Evaluating and re-extending equivariantly gives projection onto the same orbit. -/
theorem evalChain_frobChain (q : Y ⟶ Y)
    (hq : ∀ y j, d.e (q.hom y) j = if j ∈ MulAction.orbit G i then d.e y j else 0) :
    evalChain d i ≫ frobChain d i =
      ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) q := by
  ext n v : 3
  exact Subtype.ext
    ((frob_lift d i q hq (n + 1) v.2).trans (resolutionMap_id_eq q (n + 1) v.1).symm)

end Frobenius
end

omit [IsTopologicalRing R] in
/-- Evaluation on a stabilizer is onto. Its kernel is killed by projection
onto the corresponding orbit. -/
theorem sh_surjective_and_proj (i : I) (hi : IsOpen (MulAction.stabilizer G i : Set G))
    [Finite I] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (n : ℕ) :
    Function.Surjective (sh d i n) ∧ ∀ x, sh d i n x = 0 → onH (proj d i) n x = 0 := by
  let H := MulAction.stabilizer G i
  obtain ⟨r, hr, hr1⟩ := Shapiro.exists_retraction H hi
  let E := HomologicalComplex.homologyMap (evalChain d i) n
  let F := HomologicalComplex.homologyMap (frobChain d i) n
  let U := HomologicalComplex.homologyMap
    (((TopRep.invariantsFunctor R H).mapHomologicalComplex _).map (Shapiro.resChain H X)) n
  have hU : Function.Bijective U := by
    have := Shapiro.isIso_homologyMap_resChain X r hr hr1 n
    exact ConcreteCategory.bijective_of_isIso _
  have hsh : sh d i n = E ≫ U := by
    change HomologicalComplex.homologyMap
      (ContinuousCohomology.cochainsMap (permRep.subtypeHom H) (eval d i)) n = _
    rw [cochainsMap_eq]
    exact HomologicalComplex.homologyMap_comp (evalChain d i)
      (((TopRep.invariantsFunctor R H).mapHomologicalComplex _).map (Shapiro.resChain H X)) n
  have hFE : F ≫ E = 𝟙 _ := by
    unfold F E
    rw [← HomologicalComplex.homologyMap_comp, frobChain_evalChain,
      HomologicalComplex.homologyMap_id]
  have hEF : E ≫ F = ContinuousCohomology.coeffMap (proj d i) n := by
    unfold E F
    rw [← HomologicalComplex.homologyMap_comp,
      evalChain_frobChain d i (proj d i) (proj_apply d i)]
    rfl
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := hU.surjective y
    refine ⟨F z, ?_⟩
    rw [hsh]
    change U (E (F z)) = U z
    congr 1
    exact ConcreteCategory.congr_hom hFE z
  · intro x hx
    rw [hsh] at hx
    have hEx : E x = 0 := hU.injective (by rw [map_zero]; exact hx)
    change ContinuousCohomology.coeffMap (proj d i) n x = 0
    rw [← hEF]
    change F (E x) = 0
    rw [hEx, map_zero]

section
variable {Z W : TopRep.{0} R G} (e : Coordinates G I Z W)

omit [IsTopologicalRing R] in
/-- The Shapiro map at a point sends a coordinatewise cup product to the cup product on its
stabilizer. -/
theorem sh_cup (P : TopPairing X X Z) (Q : TopPairing Y Y W)
    (hQ : ∀ a b i, e.e (Q.bil a b) i = P.bil (d.e a i) (d.e b i))
    (i : I) (a b : continuousCohomology 2 Y) :
    sh e i 4 (Q.cup 2 2 a b) =
      (P.res (MulAction.stabilizer G i).subtype).cup 2 2 (sh d i 2 a) (sh d i 2 b) :=
  Q.cup_map (P.res (MulAction.stabilizer G i).subtype)
    (permRep.subtypeHom (MulAction.stabilizer G i)) (eval d i) (eval d i) (eval e i)
    (fun x y ↦ hQ x y i) 2 2 a b

omit [IsTopologicalRing R] in
/-- The trace of the orbit projection of a coordinatewise cup product equals the dot-product cup
product with the second argument projected onto that orbit. -/
theorem onH_trace_proj_cup [Fintype I] (P : TopPairing X X Z) (Q : TopPairing Y Y W)
    (D : TopPairing Y Y Z)
    (hQ : ∀ a b i, e.e (Q.bil a b) i = P.bil (d.e a i) (d.e b i))
    (hD : ∀ a b, D.bil a b = ∑ i : I, e.e (Q.bil a b) i)
    (i : I) (a b : continuousCohomology 2 Y) :
    onH (trace e) 4 (onH (proj e i) 4 (Q.cup 2 2 a b)) =
      D.cup 2 2 a (onH (proj d i) 2 b) := by
  have hcompat (x y : Y.V) :
      (proj e i ≫ trace e) (Q.bil x y) = D.bil x ((proj d i) y) := by
    change (trace e).hom ((proj e i).hom (Q.bil x y)) = D.bil x ((proj d i).hom y)
    rw [trace_apply, hD]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [proj_apply, hQ, hQ, proj_apply]
    split_ifs <;> simp
  have h := Q.cup_coeffMap_left_id D (proj d i) (proj e i ≫ trace e) hcompat 2 2 a b
  rw [TauCeti.ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply] at h
  exact h

end

variable {Z W : TopRep.{0} R G} (e : Coordinates G I Z W)

/-- Apply the pairing separately at every point of the permutation set. -/
def pointwise (P : TopPairing X X Z) (d : Coordinates G I X Y) : TopPairing Y Y W where
  bil := LinearMap.mk₂ R (fun a b ↦ e.e.symm fun i ↦ P.bil (d.e a i) (d.e b i))
    (fun a b c ↦ by apply e.e.injective; ext i; simp)
    (fun r a b ↦ by apply e.e.injective; ext i; simp)
    (fun a b c ↦ by apply e.e.injective; ext i; simp)
    (fun r a b ↦ by apply e.e.injective; ext i; simp)
  cont := by
    refine e.e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
    exact P.cont.comp (((continuous_apply i).comp (d.e.continuous.comp continuous_fst)).prodMk
      ((continuous_apply i).comp (d.e.continuous.comp continuous_snd)))
  equivariant g a b := by
    apply e.e.injective
    funext j
    obtain ⟨i, rfl⟩ := (MulAction.toPerm g).surjective j
    change e.e (e.e.symm fun i ↦ P.bil (d.e (Y.ρ g a) i) (d.e (Y.ρ g b) i)) (g • i) =
      e.e (W.ρ g (e.e.symm fun i ↦ P.bil (d.e a i) (d.e b i))) (g • i)
    simp only [e.comm, ContinuousLinearEquiv.apply_symm_apply, d.comm, P.equivariant]

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem pointwise_apply (P : TopPairing X X Z) (d : Coordinates G I X Y)
    (a b : Y.V) (i : I) :
    e.e ((pointwise e P d).bil a b) i = P.bil (d.e a i) (d.e b i) :=
  congrFun (e.e.apply_symm_apply _) i

end SectionConjecture.Standard.OrbitShapiro

namespace SectionConjecture.Standard.OrbitShapiro

/-- Restricting to the whole group viewed as a subgroup preserves cohomology. -/
theorem finrank_res_top {R G : Type} [Field R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Z : TopRep.{0} R G) (n : ℕ) :
    Module.finrank R (continuousCohomology n Z) =
      Module.finrank R (continuousCohomology n (TopRep.res (⊤ : Subgroup G).subtype Z)) := by
  let i := permRep.subtypeHom (⊤ : Subgroup G)
  let j : G →ₜ* (⊤ : Subgroup G) :=
    ⟨(MonoidHom.id G).codRestrict ⊤ (fun _ ↦ trivial), continuous_id.subtype_mk _⟩
  let Y := TopRep.res (⊤ : Subgroup G).subtype Z
  let f := ContinuousCohomology.map i (X := Z) (Y := Y) (𝟙 _) n
  let g := ContinuousCohomology.map j (X := Y) (Y := Z) (𝟙 _) n
  have hfg : f ≫ g = 𝟙 _ := by
    exact (ContinuousCohomology.map_comp (X := Z) (Y := Y) (Z := Z) i j (𝟙 _) (𝟙 _) n).symm.trans
      (ContinuousCohomology.map_id Z n)
  have hgf : g ≫ f = 𝟙 _ := by
    exact (ContinuousCohomology.map_comp (X := Y) (Y := Z) (Z := Y) j i (𝟙 _) (𝟙 _) n).symm.trans
      (ContinuousCohomology.map_id Y n)
  have : IsIso f := ⟨g, hfg, hgf⟩
  have hbij := ConcreteCategory.bijective_of_isIso f
  exact (LinearEquiv.ofBijective f.hom.toLinearMap hbij).finrank_eq

/-- On one orbit the trace detects top-degree classes. Indeed, constants already
surject onto the one-dimensional space for the stabilizer, since their trace is
multiplication by the (nonzero) orbit size. -/
theorem eq_zero_of_trace_eq_zero {R U V W : Type*} [Field R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (hU : Module.finrank R U = 1)
    (hW : Module.finrank R W = 1)
    (ev : V →ₗ[R] W) (proj : V →ₗ[R] V) (incl : U →ₗ[R] V) (tr : V →ₗ[R] U)
    (hker : ∀ a, ev a = 0 → proj a = 0)
    {c : R} (hc : c ≠ 0) (hcomp : ∀ b, tr (proj (incl b)) = c • b)
    (a : V) (ha : tr (proj a) = 0) : ev a = 0 := by
  have : FiniteDimensional R U := Module.finite_of_finrank_eq_succ hU
  have : FiniteDimensional R W := Module.finite_of_finrank_eq_succ hW
  have inj : Function.Injective (ev.comp incl) := by
    refine (injective_iff_map_eq_zero _).mpr fun b hb ↦ ?_
    have he := hcomp b
    rw [hker _ hb, map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hc
  obtain ⟨b, hb⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hU.trans hW.symm)).mp inj (ev a)
  have he : proj (incl b) = proj a := by
    rw [← sub_eq_zero, ← map_sub]
    apply hker
    rw [map_sub, sub_eq_zero]
    exact hb
  have he' := hcomp b
  rw [he, ha] at he'
  have hb0 := (smul_eq_zero.mp he'.symm).resolve_left hc
  rw [← hb, hb0, map_zero]

/-- Duality for a twisted permutation representation follows from duality at the
open stabilizers. The cup product is evaluated one orbit at a time. -/
theorem perfect {R G I : Type} [Field R] [CharZero R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [MulAction G I] [Fintype I]
    {X Y Z W : TopRep.{0} R G} (d : Coordinates G I X Y) (e : Coordinates G I Z W)
    (P : TopPairing X X Z) (D : TopPairing Y Y Z)
    (hD : ∀ a b, D.bil a b = ∑ i : I, P.bil (d.e a i) (d.e b i))
    (hopen : ∀ i : I, IsOpen (MulAction.stabilizer G i : Set G))
    (hPD : ∀ U : Subgroup G, IsOpen (U : Set G) →
      FiniteDimensional R (continuousCohomology 2 (TopRep.res U.subtype X)) ∧
      Module.finrank R (continuousCohomology 4 (TopRep.res U.subtype Z)) = 1 ∧
      Function.Injective ((P.res U.subtype).cup 2 2)) :
    FiniteDimensional R (continuousCohomology 2 Y) ∧
    Module.finrank R (continuousCohomology 4 Z) = 1 ∧ Function.Injective (D.cup 2 2) := by
  let H (i : I) := MulAction.stabilizer G i
  have htop : Module.finrank R (continuousCohomology 4 Z) = 1 :=
    (finrank_res_top Z 4).trans (hPD ⊤ isOpen_univ).2.1
  let f := LinearMap.pi (fun i : I ↦ (sh d i 2).hom.toLinearMap)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    apply eq_zero_of_onH_proj d 2 a
    exact fun i ↦ (sh_surjective_and_proj d i (hopen i) 2).2 a (congrFun ha i)
  have : ∀ i : I, FiniteDimensional R (continuousCohomology 2 (TopRep.res (H i).subtype X)) :=
    fun i ↦ (hPD (H i) (hopen i)).1
  refine ⟨FiniteDimensional.of_injective f hf, htop, ?_⟩
  let Q := pointwise e P d
  have hQ : ∀ a b i, e.e (Q.bil a b) i = P.bil (d.e a i) (d.e b i) :=
    pointwise_apply e P d
  have hD' : ∀ a b, D.bil a b = ∑ i : I, e.e (Q.bil a b) i := by
    intro a b
    simp only [hQ, hD]
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ hf ?_
  rw [map_zero]
  funext i
  have hi := hPD (H i) (hopen i)
  change sh d i 2 a = 0
  refine (injective_iff_map_eq_zero _).mp hi.2.2 _ ?_
  apply LinearMap.ext
  intro b
  obtain ⟨b, rfl⟩ := (sh_surjective_and_proj d i (hopen i) 2).1 b
  rw [LinearMap.zero_apply, ← sh_cup d e P Q hQ]
  have : Nonempty (MulAction.orbit G i) := ⟨i, MulAction.mem_orbit_self i⟩
  have hc : (Nat.card (MulAction.orbit G i) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine eq_zero_of_trace_eq_zero htop hi.2.1 (sh e i 4).hom.toLinearMap
    (onH (proj e i) 4) (onH (const e) 4) (onH (trace e) 4)
    (sh_surjective_and_proj e i (hopen i) 4).2 hc
    (onH_trace_proj_const e i 4) (Q.cup 2 2 a b) ?_
  rw [onH_trace_proj_cup d e P Q D hQ hD', ha, LinearMap.zero_apply]

end SectionConjecture.Standard.OrbitShapiro
