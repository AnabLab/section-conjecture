import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology

/-! # Inverse limits of continuous homogeneous cochains

The limit of the finite coefficient representations in draft §5
(`splitglobal.tex` l.120–129) is computed degreewise on continuous homogeneous cochains.
-/

/-! ## Cochain limits for coefficient towers -/

namespace SectionConjecture.Standard

open CategoryTheory TopRep _root_.ContinuousCohomology
open TauCeti.ContinuousCohomology (cochainsMap_id_f_surjective_of_section)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "iG" => ContinuousMonoidHom.id G

private theorem resolution_jointly_injective {X : TopRep ℤ G} {Y : ℕ → TopRep ℤ G}
    (π : ∀ n, X ⟶ Y n) (hπ : Function.Injective (fun x : X.V ↦ fun n ↦ (π n).hom x))
    (m : ℕ) :
    Function.Injective (fun a : (resolutionX X m).V ↦ fun n ↦ (resolutionMap iG (π n) m).hom a) := by
  induction m with
  | zero => exact hπ
  | succ m ih =>
      intro a b hab
      apply ContinuousMap.ext
      intro g
      apply ih
      funext n
      exact DFunLike.congr_fun (congrFun hab n) g

/-- Projections which jointly detect equality of coefficients also jointly detect equality
of continuous homogeneous cochains in every degree. -/
theorem homogeneousCochains_jointly_injective {X : TopRep ℤ G} {Y : ℕ → TopRep ℤ G}
    (π : ∀ n, X ⟶ Y n) (hπ : Function.Injective (fun x : X.V ↦ fun n ↦ (π n).hom x))
    (m : ℕ) :
    Function.Injective (fun a : (X.homogeneousCochains).X m ↦
      fun n ↦ (cochainsMap iG (π n)).f m a) := by
  intro a b hab
  apply Subtype.ext
  apply resolution_jointly_injective π hπ (m + 1)
  funext n
  exact congrArg Subtype.val (congrFun hab n)

variable [LocallyCompactSpace G]

private theorem exists_resolution_lift {X : TopRep ℤ G} {Y : ℕ → TopRep ℤ G}
    (π : ∀ n, X ⟶ Y n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (hcont : ∀ {T : Type} [TopologicalSpace T] (f : T → X.V),
      (∀ n, Continuous (fun x ↦ (π n).hom (f x))) → Continuous f)
    (hlift : ∀ y : ∀ n, (Y n).V, (∀ n, (t n).hom (y (n + 1)) = y n) →
      ∃ a : X.V, ∀ n, (π n).hom a = y n) (m : ℕ)
    {T : Type} [TopologicalSpace T] (y : ∀ n, C(T, (resolutionX (Y n) m).V))
    (hy : ∀ n v, (resolutionMap iG (t n) m).hom (y (n + 1) v) = y n v) :
    ∃ a : C(T, (resolutionX X m).V),
      ∀ n v, (resolutionMap iG (π n) m).hom (a v) = y n v := by
  induction m generalizing T with
  | zero =>
      choose a ha using fun v : T ↦ hlift (fun n ↦ y n v) (fun n ↦ hy n v)
      exact ⟨⟨a, hcont a (fun n ↦ (y n).continuous.congr (fun v ↦ (ha v n).symm))⟩,
        fun n v ↦ ha v n⟩
  | succ m ih =>
      let y' (n : ℕ) : C(T × G, (resolutionX (Y n) m).V) := (y n).uncurry
      have hy' (n : ℕ) (v : T × G) :
          (resolutionMap iG (t n) m).hom (y' (n + 1) v) = y' n v :=
        DFunLike.congr_fun (hy n v.1) v.2
      obtain ⟨a, ha⟩ := ih y' hy'
      exact ⟨a.curry, fun n v ↦ ContinuousMap.ext fun g ↦ ha n (v, g)⟩

/-- A compatible family of cochains lifts when compatible coefficient families lift and
continuity into the coefficient limit is detected by its projections. -/
theorem homogeneousCochains_exists_lift {X : TopRep ℤ G} {Y : ℕ → TopRep ℤ G}
    (π : ∀ n, X ⟶ Y n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (hπ : Function.Injective (fun x : X.V ↦ fun n ↦ (π n).hom x))
    (hcont : ∀ {T : Type} [TopologicalSpace T] (f : T → X.V),
      (∀ n, Continuous (fun x ↦ (π n).hom (f x))) → Continuous f)
    (hlift : ∀ y : ∀ n, (Y n).V, (∀ n, (t n).hom (y (n + 1)) = y n) →
      ∃ a : X.V, ∀ n, (π n).hom a = y n)
    (m : ℕ) (y : ∀ n, ((Y n).homogeneousCochains).X m)
    (hy : ∀ n, (cochainsMap iG (t n)).f m (y (n + 1)) = y n) :
    ∃ a : X.homogeneousCochains.X m, ∀ n, (cochainsMap iG (π n)).f m a = y n := by
  let y' (n : ℕ) : C(Unit, (resolutionX (Y n) (m + 1)).V) :=
    ContinuousMap.const _ (y n).val
  have hy' (n : ℕ) (v : Unit) :
      (resolutionMap iG (t n) (m + 1)).hom (y' (n + 1) v) = y' n v :=
    congrArg Subtype.val (hy n)
  obtain ⟨a, ha⟩ := exists_resolution_lift π t hcont hlift (m + 1) y' hy'
  have ha' (n : ℕ) : (resolutionMap iG (π n) (m + 1)).hom (a ()) = (y n).val := ha n ()
  have hfix (g : G) : (resolutionX X (m + 1)).ρ g (a ()) = a () := by
    apply resolution_jointly_injective π hπ (m + 1)
    funext n
    let f : resolutionX X (m + 1) ⟶ resolutionX (Y n) (m + 1) :=
      resolutionMap iG (π n) (m + 1)
    change f.hom ((resolutionX X (m + 1)).ρ g (a ())) = f.hom (a ())
    rw [TopRep.hom_comm_apply]
    have ha'' : f.hom (a ()) = (y n).val := ha' n
    rw [ha'', (y n).property g]
  exact ⟨⟨a (), hfix⟩, fun n ↦ Subtype.ext (ha' n)⟩

private def equivariantSection {X Y : TopRep ℤ G} [DiscreteTopology Y.V] (s : Y.V → X.V)
    (hX : Continuous (fun p : G × X.V ↦ X.ρ p.1 p.2))
    (hY : Continuous (fun p : G × Y.V ↦ Y.ρ p.1 p.2)) : C(G × Y.V, X.V) :=
  ⟨fun p ↦ X.ρ p.1 (s (Y.ρ p.1⁻¹ p.2)), hX.comp (continuous_fst.prodMk
    ((continuous_of_discreteTopology (f := s)).comp
      (hY.comp (continuous_fst.inv.prodMk continuous_snd))))⟩

omit [LocallyCompactSpace G] in
private theorem equivariantSection_smul {X Y : TopRep ℤ G} [DiscreteTopology Y.V]
    (s : Y.V → X.V) (hX : Continuous (fun p : G × X.V ↦ X.ρ p.1 p.2))
    (hY : Continuous (fun p : G × Y.V ↦ Y.ρ p.1 p.2))
    (k h : G) (y : Y.V) :
    X.ρ k (equivariantSection s hX hY (h, y)) =
      equivariantSection s hX hY (k * h, Y.ρ k y) := by
  let : DistribMulAction G X.V := X.distribMulAction
  let : DistribMulAction G Y.V := Y.distribMulAction
  change k • (h • s (h⁻¹ • y)) = (k * h) • s ((k * h)⁻¹ • (k • y))
  rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

omit [LocallyCompactSpace G] in
private theorem map_equivariantSection {X Y : TopRep ℤ G} [DiscreteTopology Y.V]
    (f : X ⟶ Y) (s : Y.V → X.V) (hs : Function.RightInverse s f.hom)
    (hX : Continuous (fun p : G × X.V ↦ X.ρ p.1 p.2))
    (hY : Continuous (fun p : G × Y.V ↦ Y.ρ p.1 p.2))
    (h : G) (y : Y.V) :
    f.hom (equivariantSection s hX hY (h, y)) = y := by
  let : DistribMulAction G Y.V := Y.distribMulAction
  change f.hom (X.ρ h (s (Y.ρ h⁻¹ y))) = y
  rw [TopRep.hom_comm_apply, hs]
  exact smul_inv_smul h y

/-- A surjective equivariant coefficient map with discrete target induces a surjection on
homogeneous cochains if the actions on both coefficient modules are jointly continuous. -/
theorem homogeneousCochains_surjective {X Y : TopRep.{0} ℤ G} [DiscreteTopology Y.V]
    (f : X ⟶ Y) (hf : Function.Surjective f.hom)
    (hX : Continuous (fun p : G × X.V ↦ X.ρ p.1 p.2))
    (hY : Continuous (fun p : G × Y.V ↦ Y.ρ p.1 p.2)) (m : ℕ) :
    Function.Surjective ((cochainsMap iG f).f m).hom := by
  let s : Y.V → X.V := Function.surjInv hf
  have hs : Function.RightInverse s f.hom := Function.surjInv_eq hf
  let σ : C(G × Y.V, X.V) := equivariantSection s hX hY
  have hσ (h : G) (y : Y.V) : f.hom (σ (h, y)) = y := map_equivariantSection f s hs hX hY h y
  have hσ' (k h : G) (y : Y.V) : X.ρ k (σ (h, y)) = σ (k * h, Y.ρ k y) :=
    equivariantSection_smul s hX hY k h y
  exact @cochainsMap_id_f_surjective_of_section ℤ _ _ G _ _ _ X Y _ f σ hσ hσ' m

end SectionConjecture.Standard

/-! ## Homology of cochain towers -/

namespace SectionConjecture.Standard

open CategoryTheory HomologicalComplex

private abbrev IntCochain := CochainComplex (TopModuleCat.{0} ℤ) ℕ

private theorem cochainMap_d_apply {K L : IntCochain} (f : K ⟶ L) (i j : ℕ) (x : K.X i) :
    L.d i j (f.f i x) = f.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

private theorem iCycles_map_apply {K L : IntCochain} (f : K ⟶ L) (n : ℕ) (x : K.cycles n) :
    L.iCycles n (cyclesMap f n x) = f.f n (K.iCycles n x) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) x

private theorem homologyπ_map_apply {K L : IntCochain} (f : K ⟶ L) (n : ℕ) (x : K.cycles n) :
    homologyMap f n (K.homologyπ n x) = L.homologyπ n (cyclesMap f n x) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) x

private theorem iCycles_toCycles_apply (K : IntCochain) (i j : ℕ) (x : K.X i) :
    K.iCycles j (K.toCycles i j x) = K.d i j x :=
  ConcreteCategory.congr_hom (K.toCycles_i i j) x

private theorem homologyπ_toCycles_apply (K : IntCochain) (i j : ℕ) (x : K.X i) :
    K.homologyπ j (K.toCycles i j x) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i j) x

private theorem d_iCycles_apply (K : IntCochain) (i j : ℕ) (x : K.cycles i) :
    K.d i j (K.iCycles i x) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i j) x

/-- A representative of the prescribed lift of a class can be chosen to lift the cycle itself
if cochains in the preceding degree lift. -/
private theorem exists_cycle_lift_class {K L : IntCochain} (f : K ⟶ L) (n : ℕ)
    (hprev : Function.Surjective (f.f n)) (a : K.homology (n + 1)) (z : L.cycles (n + 1))
    (ha : homologyMap f (n + 1) a = L.homologyπ (n + 1) z) :
    ∃ w : K.cycles (n + 1), K.homologyπ (n + 1) w = a ∧ cyclesMap f (n + 1) w = z := by
  obtain ⟨w, hw⟩ := K.homologyπ_surjective (n + 1) a
  have hd : L.homologyπ (n + 1) (cyclesMap f (n + 1) w - z) = 0 := by
    rw [map_sub, ← homologyπ_map_apply, hw, ha, sub_self]
  obtain ⟨b, hb⟩ := (L.homologyπ_eq_zero_iff (n + 1) (CochainComplex.prev_nat_succ n)).mp hd
  obtain ⟨b', hb'⟩ := hprev b
  refine ⟨w - K.toCycles n (n + 1) b', ?_, ?_⟩
  · rw [map_sub, hw, homologyπ_toCycles_apply, sub_zero]
  · change L.toCycles n (n + 1) b = _ at hb
    have hu : L.iCycles (n + 1) (L.toCycles n (n + 1) b) =
        L.iCycles (n + 1) (cyclesMap f (n + 1) w - z) := congrArg (L.iCycles (n + 1)) hb
    rw [iCycles_toCycles_apply, map_sub, iCycles_map_apply] at hu
    apply L.iCycles_injective (n + 1)
    rw [iCycles_map_apply, map_sub, map_sub, iCycles_toCycles_apply, ← cochainMap_d_apply, hb',
      hu, sub_sub_cancel]

private theorem exists_coherent_sequence {A : ℕ → Type} (R : ∀ n, A n → A (n + 1) → Prop)
    (a₀ : A 0) (h : ∀ n (a : A n), ∃ b, R n a b) :
    ∃ a : ∀ n, A n, ∀ n, R n (a n) (a (n + 1)) := by
  classical
  let a := Nat.rec (motive := A) a₀ (fun n x ↦ (h n x).choose)
  exact ⟨a, fun n ↦ (h n (a n)).choose_spec⟩

/-- Degree-two cohomology commutes with a coherent tower whose cochains are the pointwise
inverse limit, with surjective cochain and degree-one cohomology transition maps. -/
theorem cochainTower_homologyTwo
    (C : CochainComplex (TopModuleCat.{0} ℤ) ℕ) (D : ℕ → CochainComplex (TopModuleCat.{0} ℤ) ℕ)
    (π : ∀ n, C ⟶ D n) (t : ∀ n, D (n + 1) ⟶ D n)
    (hπ : ∀ n, π (n + 1) ≫ t n = π n)
    (hinj : ∀ k, Function.Injective (fun x : C.X k ↦ fun n ↦ (π n).f k x))
    (hlift : ∀ k (x : ∀ n, (D n).X k), (∀ n, (t n).f k (x (n + 1)) = x n) →
      ∃ y : C.X k, ∀ n, (π n).f k y = x n)
    (ht : ∀ n k, Function.Surjective ((t n).f k))
    (hH1 : ∀ n, Function.Surjective (homologyMap (t n) 1)) :
    Function.Injective (fun z : C.homology 2 ↦ fun n ↦ homologyMap (π n) 2 z) ∧
      ∀ a : ∀ n, (D n).homology 2, (∀ n, homologyMap (t n) 2 (a (n + 1)) = a n) →
        ∃ b : C.homology 2, ∀ n, homologyMap (π n) 2 b = a n := by
  classical
  have hπ' (n k : ℕ) (x : C.X k) :
      (t n).f k ((π (n + 1)).f k x) = (π n).f k x :=
    ConcreteCategory.congr_hom (congrArg (fun f : C ⟶ D n ↦ f.f k) (hπ n)) x
  have hzero (x : C.homology 2) (hx : ∀ n, homologyMap (π n) 2 x = 0) : x = 0 := by
    obtain ⟨z, rfl⟩ := C.homologyπ_surjective 2 x
    let a := C.iCycles 2 z
    let P (n : ℕ) := {u : (D n).X 1 // (D n).d 1 2 u = (π n).f 2 a}
    have hP (n : ℕ) : Nonempty (P n) := by
      have hz := hx n
      rw [homologyπ_map_apply] at hz
      obtain ⟨b, hb⟩ := ((D n).homologyπ_eq_zero_iff 2 (CochainComplex.prev_nat_succ 1)).mp hz
      have h : (D n).iCycles 2 ((D n).toCycles 1 2 b) = (D n).iCycles 2 (cyclesMap (π n) 2 z) :=
        congrArg ((D n).iCycles 2) hb
      rw [iCycles_toCycles_apply, iCycles_map_apply] at h
      exact ⟨⟨b, h⟩⟩
    have hstep (n : ℕ) (u : P n) : ∃ v : P (n + 1), (t n).f 1 v.val = u.val := by
      obtain ⟨v⟩ := hP (n + 1)
      let b := (t n).f 1 v.val - u.val
      have hb : (D n).d 1 2 b = 0 := by
        dsimp only [b]
        rw [map_sub, cochainMap_d_apply, v.property, u.property, hπ', sub_self]
      let z' := (D n).cyclesMkOfEq b 2 (by simp) hb
      obtain ⟨q, hq⟩ := hH1 n ((D n).homologyπ 1 z')
      obtain ⟨w, -, hw⟩ := exists_cycle_lift_class (t n) 0 (ht n 0) q z' hq
      have hw' := congrArg ((D n).iCycles 1) hw
      rw [iCycles_map_apply, iCycles_cyclesMkOfEq] at hw'
      refine ⟨⟨v.val - (D (n + 1)).iCycles 1 w, ?_⟩, ?_⟩
      · rw [map_sub, v.property, d_iCycles_apply, sub_zero]
      · change (t n).f 1 (v.val - (D (n + 1)).iCycles 1 w) = u.val
        rw [map_sub, hw']
        exact sub_sub_cancel _ _
    obtain ⟨u, hu⟩ := exists_coherent_sequence (fun n u v ↦ (t n).f 1 v.val = u.val)
      (hP 0).some hstep
    obtain ⟨v, hv⟩ := hlift 1 (fun n ↦ (u n).val) hu
    apply (C.homologyπ_eq_zero_iff 2 (CochainComplex.prev_nat_succ 1)).mpr
    refine ⟨v, C.iCycles_injective 2 ?_⟩
    change C.iCycles 2 (C.toCycles 1 2 v) = C.iCycles 2 z
    rw [iCycles_toCycles_apply]
    apply hinj 2
    funext n
    change (π n).f 2 (C.d 1 2 v) = (π n).f 2 a
    rw [← cochainMap_d_apply, hv]
    exact (u n).property
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    intro n
    have hn : homologyMap (π n) 2 x = homologyMap (π n) 2 y := congrFun hxy n
    rw [map_sub, hn, sub_self]
  · intro a ha
    let P (n : ℕ) := {x : (D n).cycles 2 // (D n).homologyπ 2 x = a n}
    have hP (n : ℕ) : Nonempty (P n) := by
      obtain ⟨x, hx⟩ := (D n).homologyπ_surjective 2 (a n)
      exact ⟨⟨x, hx⟩⟩
    have hstep (n : ℕ) (x : P n) : ∃ y : P (n + 1), cyclesMap (t n) 2 y.val = x.val := by
      obtain ⟨y, hy, hy'⟩ := exists_cycle_lift_class (t n) 1 (ht n 1) (a (n + 1)) x.val
        ((ha n).trans x.property.symm)
      exact ⟨⟨y, hy⟩, hy'⟩
    obtain ⟨x, hx⟩ := exists_coherent_sequence (fun n x y ↦ cyclesMap (t n) 2 y.val = x.val)
      (hP 0).some hstep
    have hc (n : ℕ) : (t n).f 2 ((D (n + 1)).iCycles 2 (x (n + 1)).val) =
        (D n).iCycles 2 (x n).val := by
      rw [← iCycles_map_apply, hx n]
    obtain ⟨y, hy⟩ := hlift 2 (fun n ↦ (D n).iCycles 2 (x n).val) hc
    have hdy : C.d 2 3 y = 0 := by
      apply hinj 3
      funext n
      change (π n).f 3 (C.d 2 3 y) = (π n).f 3 0
      rw [← cochainMap_d_apply, hy, d_iCycles_apply, map_zero]
    let z := C.cyclesMkOfEq y 3 (by simp) hdy
    refine ⟨C.homologyπ 2 z, fun n ↦ ?_⟩
    rw [homologyπ_map_apply, ← (x n).property]
    refine congrArg ((D n).homologyπ 2) ((D n).iCycles_injective 2 ?_)
    rw [iCycles_map_apply, iCycles_cyclesMkOfEq, hy]

end SectionConjecture.Standard

/-! ## Application to continuous group cohomology -/

namespace SectionConjecture.Standard

open CategoryTheory _root_.ContinuousCohomology
open TauCeti.ContinuousCohomology (coeffMap continuousCochainsFunctor)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- In draft §5 (`splitglobal.tex` l.120–129), degree-two continuous cohomology commutes
with a coherent tower of discrete coefficients when the coefficient limit topology is detected
by the projections and both the coefficient and degree-one cohomology transitions are surjective. -/
theorem continuousCohomology_two_of_coefficient_tower
    {X : TopRep.{0} ℤ G} {Y : ℕ → TopRep.{0} ℤ G} [∀ n, DiscreteTopology (Y n).V]
    (π : ∀ n, X ⟶ Y n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (hπ : ∀ n, π (n + 1) ≫ t n = π n)
    (hinj : Function.Injective (fun x : X.V ↦ fun n ↦ (π n).hom x))
    (hcont : ∀ {T : Type} [TopologicalSpace T] (f : T → X.V),
      (∀ n, Continuous (fun x ↦ (π n).hom (f x))) → Continuous f)
    (hlift : ∀ y : ∀ n, (Y n).V, (∀ n, (t n).hom (y (n + 1)) = y n) →
      ∃ a : X.V, ∀ n, (π n).hom a = y n)
    (hact : ∀ n, Continuous (fun p : G × (Y n).V ↦ (Y n).ρ p.1 p.2))
    (ht : ∀ n, Function.Surjective (t n).hom)
    (hH1 : ∀ n, Function.Surjective (coeffMap (t n) 1)) :
    Function.Injective (fun a : continuousCohomology 2 X ↦ fun n ↦ coeffMap (π n) 2 a) ∧
      ∀ y : ∀ n, continuousCohomology 2 (Y n),
        (∀ n, coeffMap (t n) 2 (y (n + 1)) = y n) →
        ∃ a : continuousCohomology 2 X, ∀ n, coeffMap (π n) 2 a = y n := by
  let F := continuousCochainsFunctor ℤ G
  have hπ' (n : ℕ) : F.map (π (n + 1)) ≫ F.map (t n) = F.map (π n) := by
    rw [← F.map_comp, hπ]
  exact cochainTower_homologyTwo (F.obj X) (fun n ↦ F.obj (Y n))
    (fun n ↦ F.map (π n)) (fun n ↦ F.map (t n)) hπ'
    (homogeneousCochains_jointly_injective π hinj)
    (homogeneousCochains_exists_lift π t hinj hcont hlift)
    (fun n m ↦ homogeneousCochains_surjective (t n) (ht n) (hact (n + 1)) (hact n) m) hH1

end SectionConjecture.Standard
