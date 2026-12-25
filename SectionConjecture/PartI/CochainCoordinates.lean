import SectionConjecture.PartI.CohomologySpecialization
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology

/-!
# Homogeneous cochains as functions of several variables

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–222) computes cohomology with functions
on powers of the group. Mathlib's homogeneous cochains of degree `n` are the invariant elements of
`C(G, C(G, …, C(G, X)))` with `n + 1` copies of `G`. For a locally compact group and a jointly
continuous action, evaluation of the first variable at `1` identifies them with the continuous
functions on `Gⁿ` (`Pw G n`). The differential becomes `diffF`, and the classes of
`continuousCohomology n X` are the kernel of `diffF` modulo its image (`cocycleClass`).
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open CategoryTheory TopRep ContRepresentation

/-- The power `Gⁿ`, as an iterated product. -/
def Pw (G : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => G × Pw G n

instance (G : Type) [TopologicalSpace G] : ∀ n, TopologicalSpace (Pw G n)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | n + 1 => letI := instTopologicalSpacePw G n; inferInstanceAs (TopologicalSpace (G × Pw G n))

instance (G : Type) [TopologicalSpace G] [CompactSpace G] : ∀ n, CompactSpace (Pw G n)
  | 0 => inferInstanceAs (CompactSpace Unit)
  | n + 1 => haveI := instCompactSpacePw G n; inferInstanceAs (CompactSpace (G × Pw G n))

/-- Add a first variable. -/
def consPw {G : Type} {n : ℕ} (g : G) (s : Pw G n) : Pw G (n + 1) := (g, s)

section Raw

variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- Simultaneous left translation. -/
def trPw : (n : ℕ) → G → Pw G n → Pw G n
  | 0, _, s => s
  | n + 1, g, s => (g * s.1, trPw n g s.2)

/-- The differential `C(Gⁿ, V) → C(Gⁿ⁺¹, V)` of the coinduced resolution. -/
def resF : (n : ℕ) → (Pw G n → V) → Pw G (n + 1) → V
  | 0, h, _ => h ()
  | n + 1, h, s => h s.2 - resF n (fun t ↦ h (s.1, t)) s.2

/-- The differential of the inhomogeneous description: `s ↦ s₀ h(s₀⁻¹ s') - (d h)(s)`. -/
def diffF (a : G → V → V) (n : ℕ) (h : Pw G n → V) (s : Pw G (n + 1)) : V :=
  a s.1 (h (trPw n s.1⁻¹ s.2)) - resF n h s

theorem trPw_one : ∀ (n : ℕ) (s : Pw G n), trPw n (1 : G) s = s
  | 0, _ => rfl
  | n + 1, s => Prod.ext (one_mul _) (trPw_one n s.2)

theorem trPw_mul (g g' : G) : ∀ (n : ℕ) (s : Pw G n), trPw n (g * g') s = trPw n g (trPw n g' s)
  | 0, _ => rfl
  | n + 1, s => Prod.ext (mul_assoc _ _ _) (trPw_mul g g' n s.2)

omit [Group G] in
theorem resF_map (f : V →+ W) : ∀ (n : ℕ) (h : Pw G n → V) (s : Pw G (n + 1)),
    resF n (fun t ↦ f (h t)) s = f (resF n h s)
  | 0, _, _ => rfl
  | n + 1, h, s => by
    rw [resF, resF, map_sub, ← resF_map f n]

omit [Group G] in
theorem resF_add : ∀ (n : ℕ) (h h' : Pw G n → V) (s : Pw G (n + 1)),
    resF n (fun t ↦ h t + h' t) s = resF n h s + resF n h' s
  | 0, _, _, _ => rfl
  | n + 1, h, h', s => by
    rw [resF, resF, resF, resF_add n]
    abel

theorem diffF_map {a : G → V → V} {b : G → W → W} (f : V →+ W) (hf : ∀ g v, f (a g v) = b g (f v))
    (n : ℕ) (h : Pw G n → V) (s : Pw G (n + 1)) :
    diffF b n (fun t ↦ f (h t)) s = f (diffF a n h s) := by
  rw [diffF, diffF, resF_map, map_sub, hf]

theorem diffF_add {a : G → V → V} (ha : ∀ g v w, a g (v + w) = a g v + a g w)
    (n : ℕ) (h h' : Pw G n → V) (s : Pw G (n + 1)) :
    diffF a n (fun t ↦ h t + h' t) s = diffF a n h s + diffF a n h' s := by
  rw [diffF, diffF, diffF, resF_add, ha]
  abel

variable [TopologicalSpace G]

theorem continuous_trPw [ContinuousMul G] : ∀ n, Continuous fun x : G × Pw G n ↦ trPw n x.1 x.2
  | 0 => continuous_snd
  | n + 1 => by
    have h := continuous_trPw n
    refine Continuous.prodMk (f := fun x : G × G × Pw G n ↦ x.1 * x.2.1)
      (g := fun x ↦ trPw n x.1 x.2.2) (by fun_prop) (h.comp (by fun_prop : Continuous
        fun x : G × G × Pw G n ↦ (x.1, x.2.2)))

omit [Group G] in
theorem continuous_resF [TopologicalSpace V] [IsTopologicalAddGroup V] :
    ∀ (n : ℕ) {T : Type} [TopologicalSpace T] (h : T × Pw G n → V), Continuous h →
      Continuous fun x : T × Pw G (n + 1) ↦ resF n (fun t ↦ h (x.1, t)) x.2
  | 0, _, _, h, hh => hh.comp (continuous_fst.prodMk continuous_const)
  | n + 1, T, _, h, hh => by
    have ih := continuous_resF n (T := T × G) (fun x ↦ h (x.1.1, (x.1.2, x.2)))
      (hh.comp (by
        change Continuous fun x : (T × G) × Pw G n ↦ (x.1.1, (x.1.2, x.2))
        fun_prop))
    change Continuous fun x : T × G × Pw G (n + 1) ↦
      h (x.1, x.2.2) - resF n (fun t ↦ h (x.1, (x.2.1, t))) x.2.2
    exact (hh.comp (by fun_prop)).sub (ih.comp (by fun_prop :
      Continuous fun x : T × G × Pw G (n + 1) ↦ ((x.1, x.2.1), x.2.2)))

theorem continuous_diffF [IsTopologicalGroup G] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {a : G → V → V} (ha : Continuous fun x : G × V ↦ a x.1 x.2) (n : ℕ) {h : Pw G n → V}
    (hh : Continuous h) : Continuous (diffF a n h) := by
  have h1 := continuous_resF n (T := Unit) (fun x ↦ h x.2) (hh.comp continuous_snd)
  change Continuous fun s : G × Pw G n ↦ a s.1 (h (trPw n s.1⁻¹ s.2)) - resF n h s
  refine (ha.comp (continuous_fst.prodMk (hh.comp ((continuous_trPw n).comp
    (by fun_prop : Continuous fun s : G × Pw G n ↦ (s.1⁻¹, s.2)))))).sub ?_
  exact h1.comp ((continuous_const (y := ())).prodMk continuous_id)

end Raw

section Resolution

variable {k G : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep.{0} k G)

/-- The function of `n` variables underlying an element of the coinduced resolution. -/
def unc : (n : ℕ) → (resolutionX X n).V → Pw G n → X.V
  | 0, x, _ => x
  | n + 1, x, s => unc n ((x : C(G, (resolutionX X n).V)) s.1) s.2

theorem unc_injective : ∀ n, Function.Injective (unc X n)
  | 0 => fun _ _ h ↦ congrFun h ()
  | n + 1 => fun _ _ h ↦ ContinuousMap.ext fun g ↦ unc_injective n
      (funext fun s ↦ congrFun h (g, s))

theorem unc_add : ∀ (n : ℕ) (x y : (resolutionX X n).V) (s : Pw G n),
    unc X n (x + y) s = unc X n x s + unc X n y s
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => unc_add n _ _ _

theorem unc_sub : ∀ (n : ℕ) (x y : (resolutionX X n).V) (s : Pw G n),
    unc X n (x - y) s = unc X n x s - unc X n y s
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => unc_sub n _ _ _

theorem unc_smul (r : k) : ∀ (n : ℕ) (x : (resolutionX X n).V) (s : Pw G n),
    unc X n (r • x) s = r • unc X n x s
  | 0, _, _ => rfl
  | n + 1, _, _ => unc_smul r n _ _

theorem unc_ρ (g : G) : ∀ (n : ℕ) (x : (resolutionX X n).V) (s : Pw G n),
    unc X n ((resolutionX X n).ρ g x) s = X.ρ g (unc X n x (trPw n g⁻¹ s))
  | 0, _, _ => rfl
  | n + 1, x, s => by
    rw [unc, resolutionX_succ_ρ_apply_apply, unc_ρ g n]
    rfl

theorem unc_d : ∀ (n : ℕ) (x : (resolutionX X n).V) (s : Pw G (n + 1)),
    unc X (n + 1) ((d X n).hom x) s = resF n (unc X n x) s
  | 0, _, _ => rfl
  | n + 1, x, s => by
    rw [unc, hom_d_succ_apply_apply, unc_sub, unc_d n]
    rfl

theorem continuous_unc [LocallyCompactSpace G] : ∀ (n : ℕ) {T : Type} [TopologicalSpace T]
    (f : C(T, (resolutionX X n).V)), Continuous fun x : T × Pw G n ↦ unc X n (f x.1) x.2
  | 0, _, _, f => f.continuous.comp continuous_fst
  | n + 1, T, _, f => by
    let f : C(T, C(G, (resolutionX X n).V)) := f
    exact (continuous_unc n f.uncurry).comp (by fun_prop :
      Continuous fun x : T × G × Pw G n ↦ ((x.1, x.2.1), x.2.2))

theorem exists_unc_eq : ∀ (n : ℕ) {T : Type} [TopologicalSpace T] (h : T × Pw G n → X.V),
    Continuous h → ∃ f : C(T, (resolutionX X n).V), ∀ t s, unc X n (f t) s = h (t, s)
  | 0, _, _, h, hh => ⟨⟨fun t ↦ h (t, ()), hh.comp (by fun_prop)⟩, fun _ _ ↦ rfl⟩
  | n + 1, T, _, h, hh => by
    obtain ⟨f, hf⟩ := exists_unc_eq n (T := T × G) (fun x ↦ h (x.1.1, (x.1.2, x.2)))
      (hh.comp (by
        change Continuous fun x : (T × G) × Pw G n ↦ (x.1.1, (x.1.2, x.2))
        fun_prop))
    exact ⟨f.curry, fun t s ↦ hf (t, s.1) s.2⟩

end Resolution

section Cohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep.{0} k G)

/-- The function on `Gⁿ` of a homogeneous cochain: evaluate the first variable at `1`. -/
def coordF (n : ℕ) (F : (homogeneousCochains X).X n) (s : Pw G n) : X.V :=
  unc X (n + 1) F.val (consPw 1 s)

theorem unc_eq_coordF (n : ℕ) (F : (homogeneousCochains X).X n) (g : G) (s : Pw G n) :
    unc X (n + 1) F.val (consPw g s) = X.ρ g (coordF X n F (trPw n g⁻¹ s)) := by
  conv_lhs => rw [← F.prop g]
  refine (unc_ρ X g (n + 1) F.val (consPw g s)).trans ?_
  change X.ρ g (unc X (n + 1) F.val (consPw (g⁻¹ * g) (trPw n g⁻¹ s))) = _
  rw [inv_mul_cancel]
  rfl

theorem coordF_injective (n : ℕ) : Function.Injective (coordF X n) := fun F F' h ↦
  Subtype.ext (unc_injective X (n + 1) (funext fun s ↦
    (unc_eq_coordF X n F s.1 s.2).trans (by rw [h]; exact (unc_eq_coordF X n F' s.1 s.2).symm)))

theorem coordF_d (n : ℕ) (F : (homogeneousCochains X).X n) :
    coordF X (n + 1) (((homogeneousCochains X).d n (n + 1)).hom F) =
      diffF (fun g ↦ X.ρ g) n (coordF X n F) := by
  funext s
  rw [coordF, homogeneousCochains.d_apply]
  refine (unc_d X (n + 1) F.val (consPw 1 s)).trans ?_
  exact congrArg₂ _ (unc_eq_coordF X n F s.1 s.2) rfl

theorem continuous_coordF [LocallyCompactSpace G] (n : ℕ) (F : (homogeneousCochains X).X n) :
    Continuous (coordF X n F) := by
  have h : Continuous fun s : Pw G n ↦ ((), (consPw (1 : G) s : Pw G (n + 1))) := by
    change Continuous fun s : Pw G n ↦ ((), ((1 : G), s))
    fun_prop
  exact (continuous_unc X (n + 1) (T := Unit) (ContinuousMap.const _ F.val)).comp h

variable {X}

theorem exists_coordF_eq (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ)
    (h : C(Pw G n, X.V)) : ∃ F, coordF X n F = h := by
  obtain ⟨f, hf⟩ := exists_unc_eq X n (T := G) (fun x ↦ X.ρ x.1 (h (trPw n x.1⁻¹ x.2)))
    (hX.comp (continuous_fst.prodMk (h.continuous.comp ((continuous_trPw n).comp
      (by fun_prop : Continuous fun x : G × Pw G n ↦ (x.1⁻¹, x.2))))))
  refine ⟨⟨f, fun g ↦ unc_injective X (n + 1) (funext fun s ↦ ?_)⟩, funext fun s ↦ ?_⟩
  · rw [unc_ρ]
    refine (congrArg _ (hf _ _)).trans (Eq.trans ?_ (hf s.1 s.2).symm)
    change X.ρ g (X.ρ (g⁻¹ * s.1) (h (trPw n (g⁻¹ * s.1)⁻¹ (trPw n g⁻¹ s.2)))) = _
    have hm (g' : G) (v : X.V) : X.ρ g (X.ρ g' v) = X.ρ (g * g') v := by rw [map_mul]; rfl
    rw [← trPw_mul, hm, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
      mul_one]
  · refine (hf 1 s).trans ?_
    simp [trPw_one]

/-- The differential of functions on powers of `G` squares to zero. -/
theorem diffF_diffF (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ)
    (h : C(Pw G n, X.V)) :
    diffF (fun g ↦ X.ρ g) (n + 1) (diffF (fun g ↦ X.ρ g) n h) = 0 := by
  obtain ⟨F, hF⟩ := exists_coordF_eq hX n h
  rw [← hF, ← coordF_d, ← coordF_d]
  have := ConcreteCategory.congr_hom ((homogeneousCochains X).d_comp_d n (n + 1) (n + 1 + 1)) F
  funext s
  exact (congrArg (fun F ↦ coordF X (n + 2) F s) this).trans (by
    have := unc_sub X (n + 2 + 1) 0 0 (consPw 1 s)
    rwa [sub_zero, sub_self] at this)

variable (X) in
/-- The continuous functions on `Gⁿ` killed by the differential. -/
def cocyclesF (n : ℕ) : Submodule k C(Pw G n, X.V) where
  carrier := {h | diffF (fun g ↦ X.ρ g) n h = 0}
  zero_mem' := by
    have := diffF_map (a := fun g ↦ X.ρ g) (b := fun g ↦ X.ρ g) (0 : X.V →+ X.V)
      (fun g v ↦ by simp) n (fun _ ↦ 0)
    exact funext fun s ↦ this s
  add_mem' {h h'} hh hh' := by
    refine funext fun s ↦ (diffF_add (fun g v w ↦ map_add _ v w) n h h' s).trans ?_
    rw [Set.mem_ofPred_eq.mp hh, Set.mem_ofPred_eq.mp hh']
    simp
  smul_mem' r h hh := by
    refine funext fun s ↦ (diffF_map (a := fun g ↦ X.ρ g) (b := fun g ↦ X.ρ g)
      (DistribSMul.toAddMonoidHom X.V r) (fun g v ↦ by simp) n h s).trans ?_
    rw [Set.mem_ofPred_eq.mp hh]
    simp

omit [IsTopologicalGroup G] in
theorem mem_cocyclesF {n : ℕ} {h : C(Pw G n, X.V)} :
    h ∈ cocyclesF X n ↔ diffF (fun g ↦ X.ρ g) n h = 0 := Iff.rfl

variable [LocallyCompactSpace G]

variable (X) in
/-- The function on `Gⁿ` of a homogeneous cocycle. -/
def cocyclesToF (n : ℕ) : ContinuousCohomology.cocycles X n →ₗ[k] cocyclesF X n where
  toFun z := ⟨⟨coordF X n ((homogeneousCochains X).iCycles n z), continuous_coordF X n _⟩, by
    refine (coordF_d X n _).symm.trans ?_
    have h : ((homogeneousCochains X).d n (n + 1)).hom ((homogeneousCochains X).iCycles n z) = 0 :=
      (homogeneousCochains X).d_iCycles_apply (n + 1) z
    rw [h]
    funext s
    have := unc_sub X (n + 1 + 1) 0 0 (consPw 1 s)
    rwa [sub_zero, sub_self] at this⟩
  map_add' z w := by
    refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
    change coordF X n ((homogeneousCochains X).iCycles n (z + w)) s = _
    rw [map_add]
    exact unc_add X (n + 1) _ _ _
  map_smul' r z := by
    refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
    change coordF X n ((homogeneousCochains X).iCycles n (r • z)) s = _
    rw [map_smul]
    exact unc_smul X r (n + 1) _ _

theorem coe_cocyclesToF (n : ℕ) (z : ContinuousCohomology.cocycles X n) :
    ⇑(cocyclesToF X n z).1 = coordF X n ((homogeneousCochains X).iCycles n z) := rfl

theorem bijective_cocyclesToF (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ) :
    Function.Bijective (cocyclesToF X n) := by
  refine ⟨fun z w h ↦ (homogeneousCochains X).iCycles_injective n (coordF_injective X n
    (congrArg (fun h : cocyclesF X n ↦ ⇑h.1) h)), fun h ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_coordF_eq hX n h.1
  have hd : ((homogeneousCochains X).d n (n + 1)).hom F = 0 := coordF_injective X (n + 1) (by
    rw [coordF_d, hF, mem_cocyclesF.mp h.2]
    funext s
    have := unc_sub X (n + 1 + 1) 0 0 (consPw 1 s)
    rw [sub_zero, sub_self] at this
    exact this.symm)
  refine ⟨(homogeneousCochains X).cyclesMkOfEq F (n + 1) (CochainComplex.next ℕ n) hd,
    Subtype.ext (DFunLike.coe_injective ?_)⟩
  rw [coe_cocyclesToF, HomologicalComplex.iCycles_cyclesMkOfEq, hF]

/-- The cohomology class of a function on `Gⁿ` killed by the differential. -/
def cocycleClass (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ) :
    cocyclesF X n →ₗ[k] continuousCohomology n X :=
  (ContinuousCohomology.π X n).hom.toLinearMap ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_cocyclesToF hX n)).symm.toLinearMap

theorem cocycleClass_cocyclesToF (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ)
    (z : ContinuousCohomology.cocycles X n) :
    cocycleClass hX n (cocyclesToF X n z) = ContinuousCohomology.π X n z := by
  have : (LinearEquiv.ofBijective _ (bijective_cocyclesToF hX n)).symm (cocyclesToF X n z) = z :=
    (LinearEquiv.ofBijective _ (bijective_cocyclesToF hX n)).symm_apply_apply z
  exact congrArg (ContinuousCohomology.π X n).hom this

theorem cocycleClass_surjective (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ) :
    Function.Surjective (cocycleClass hX n) := fun c ↦ by
  obtain ⟨z, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n c
  exact ⟨_, cocycleClass_cocyclesToF hX n z⟩

/-- In degree zero only the zero function has class zero. -/
theorem cocycleClass_zero_eq_zero_iff (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2)
    (h : cocyclesF X 0) : cocycleClass hX 0 h = 0 ↔ h = 0 := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ by rw [hh, map_zero]⟩
  obtain ⟨z, rfl⟩ := (bijective_cocyclesToF hX 0).2 h
  rw [cocycleClass_cocyclesToF] at hh
  obtain ⟨w, hw⟩ := ((homogeneousCochains X).homologyπ_eq_zero_iff 0
    CochainComplex.prev_nat_zero).1 hh
  have h0 : z = 0 := (homogeneousCochains X).iCycles_injective 0 (by
    rw [← hw]
    refine (ConcreteCategory.congr_hom ((homogeneousCochains X).toCycles_i 0 0) w).trans ?_
    rw [(homogeneousCochains X).shape 0 0 (by simp), map_zero]
    rfl)
  rw [h0, map_zero]

/-- In positive degree the functions of class zero are the coboundaries. -/
theorem cocycleClass_succ_eq_zero_iff (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (n : ℕ)
    (h : cocyclesF X (n + 1)) : cocycleClass hX (n + 1) h = 0 ↔
      ∃ h' : C(Pw G n, X.V), diffF (fun g ↦ X.ρ g) n h' = h.1 := by
  obtain ⟨z, rfl⟩ := (bijective_cocyclesToF hX (n + 1)).2 h
  rw [cocycleClass_cocyclesToF, coe_cocyclesToF]
  refine ((homogeneousCochains X).homologyπ_eq_zero_iff (n + 1)
    (CochainComplex.prev_nat_succ n)).trans ?_
  have ht (u : (homogeneousCochains X).X n) :
      (homogeneousCochains X).iCycles (n + 1) (((homogeneousCochains X).toCycles n (n + 1)).hom u) =
        ((homogeneousCochains X).d n (n + 1)).hom u :=
    ConcreteCategory.congr_hom ((homogeneousCochains X).toCycles_i n (n + 1)) u
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨coordF X n w, continuous_coordF X n w⟩, ?_⟩
    rw [← hw, ht]
    exact (coordF_d X n w).symm
  · rintro ⟨h', hh'⟩
    obtain ⟨w, hw⟩ := exists_coordF_eq hX n h'
    refine ⟨w, (homogeneousCochains X).iCycles_injective (n + 1) (coordF_injective X (n + 1) ?_)⟩
    rw [ht, coordF_d, hw, hh']

end Cohomology

section Specialization

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {X : TopRep.{0} R G} {Y : TopRep.{0} S G}

omit [LocallyCompactSpace G] in
theorem unc_resolutionSpec (f : X →SL[algebraMap R S] Y) :
    ∀ (n : ℕ) (x : (resolutionX X n).V) (s : Pw G n),
      unc Y n (resolutionSpec f n x) s = f (unc X n x s)
  | 0, _, _ => rfl
  | n + 1, _, _ => unc_resolutionSpec f n _ _

/-- Specialization of classes is postcomposition with the coefficient map. -/
theorem cohomologySpecialization_cocycleClass (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2)
    (hY : Continuous fun x : G × Y ↦ Y.ρ x.1 x.2) (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (n : ℕ) (h : cocyclesF X n) (h' : cocyclesF Y n)
    (hh : ∀ s, h'.1 s = f (h.1 s)) :
    cohomologySpecialization f hf n (cocycleClass hX n h) = cocycleClass hY n h' := by
  obtain ⟨z, rfl⟩ := (bijective_cocyclesToF hX n).2 h
  rw [cocycleClass_cocyclesToF, cohomologySpecialization_π, ← cocycleClass_cocyclesToF hY]
  congr 1
  refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
  rw [hh, coe_cocyclesToF, coe_cocyclesToF, iCycles_cocyclesSpecialization]
  exact unc_resolutionSpec f (n + 1) _ _

end Specialization

end SectionConjecture.PartI.BoundedModel
