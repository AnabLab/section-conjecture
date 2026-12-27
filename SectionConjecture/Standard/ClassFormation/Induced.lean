import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RepresentationTheory.Coinduced
import SectionConjecture.Standard.ClassFormation.Basic

/-!
# Finite coinduced modules and their cyclic factors

We embed a finite module into one coinduced from the kernel of its action. The order of
the quotient has no new prime factors. The pairing on an additive image of a trivial
module can be checked on the primary cyclic factors of its underlying group.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory CategoryTheory.Limits Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The coinduced discrete module used for dimension shifting in Milne, *Arithmetic
Duality Theorems*, I.1.8. The subgroup `U` acts trivially on the coefficient group
`A`, and `G` acts on the coinduced functions by right translation of the argument. -/
noncomputable def finiteCoind (U : OpenNormalSubgroup G) (A : Type u) [AddCommGroup A] :
    DiscreteMod G := by
  let B := Rep.coind U.toSubgroup.subtype (Rep.trivial ℤ U.toSubgroup A)
  refine ⟨B, fun a ↦ Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun g hg ↦ ?_)
    U.toOpenSubgroup.isOpen⟩
  rw [mem_stab]
  apply Subtype.ext
  funext x
  change a.val (x * g) = a.val x
  let n : U.toSubgroup := ⟨x * g * x⁻¹, U.isNormal'.conj_mem g hg x⟩
  have hn : a.val ((n : G) * x) = a.val x := a.prop n x
  simpa [n, mul_assoc] using hn

/-- Reading a coinduced function at the inverse of a coset representative identifies
the underlying abelian group of `finiteCoind U A` with the functions on `G ⧸ U`. -/
noncomputable def finiteCoindEquiv (U : OpenNormalSubgroup G) (A : Type u) [AddCommGroup A] :
    (finiteCoind U A).obj.V ≃+ (G ⧸ U.toSubgroup → A) where
  toFun f := Quotient.lift (fun g : G ↦ f.val g⁻¹) fun a b hab ↦ by
    have hab' : a⁻¹ * b ∈ U.toSubgroup := QuotientGroup.leftRel_apply.mp hab
    let n : U.toSubgroup := ⟨(a⁻¹ * b)⁻¹, U.toSubgroup.inv_mem hab'⟩
    have hb : b⁻¹ = (n : G) * a⁻¹ := by simp [n, mul_inv_rev, mul_assoc]
    have hn : f.val ((n : G) * a⁻¹) = f.val a⁻¹ := f.prop n a⁻¹
    rw [hb, hn]
  invFun φ := ⟨fun g ↦ φ (QuotientGroup.mk g⁻¹), fun n g ↦ by
    change φ (QuotientGroup.mk ((n : G) * g)⁻¹) = φ (QuotientGroup.mk g⁻¹)
    rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (U.toSubgroup.inv_mem n.prop)]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    exact congrArg f.val (inv_inv g)
  right_inv φ := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg (fun x : G ↦ φ (QuotientGroup.mk x)) (inv_inv g)
  map_add' f f' := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g => rfl

omit [IsTopologicalGroup G] in
private theorem exists_openNormalSubgroup_fixes (M : DiscreteMod G) [Finite M.obj.V] :
    ∃ U : OpenNormalSubgroup G, ∀ (n : U.toSubgroup) (m : M.obj.V), M.obj.ρ n m = m := by
  have hker :
      (M.obj.ρ.ker : Set G) = ⋂ m : M.obj.V, (stab M.obj m : Set G) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, MonoidHom.mem_ker, mem_stab]
    exact ⟨fun h m ↦ DFunLike.congr_fun h m, fun h ↦ DFunLike.ext _ _ h⟩
  have hopen : IsOpen (M.obj.ρ.ker : Set G) := by
    rw [hker]
    exact isOpen_iInter_of_finite M.property
  exact ⟨⟨⟨M.obj.ρ.ker, hopen⟩, inferInstance⟩, fun n m ↦
    DFunLike.congr_fun (MonoidHom.mem_ker.mp n.prop) m⟩

private def repHomOfAddHom {H : Type u} [Group H] (X Y : Rep.{u} ℤ H)
    (f : X.V →+ Y.V) (hf : ∀ n m, f (X.ρ n m) = Y.ρ n (f m)) : X ⟶ Y := by
  letI : Module ℤ X.V := X.hV2
  letI : Module ℤ Y.V := Y.hV2
  exact ConcreteCategory.ofHom (X := X) (Y := Y)
    { toFun := f
      map_add' := map_add f
      map_smul' := fun z m ↦ by
        change f (X.hV2.smul z m) = Y.hV2.smul z (f m)
        rw [int_smul_eq_zsmul X.hV2, int_smul_eq_zsmul Y.hV2, map_zsmul]
      isIntertwining' := fun n ↦ DFunLike.ext _ _ (hf n) }

set_option maxHeartbeats 400000 in
private theorem exists_finiteCoind_shortExact_of_fixes [CompactSpace G]
    (M : DiscreteMod G) [Finite M.obj.V] (U : OpenNormalSubgroup G)
    (htriv : ∀ (n : U.toSubgroup) (m : M.obj.V), M.obj.ρ n m = m) :
    ∃ Q : DiscreteMod G, Finite Q.obj.V ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card Q.obj.V → p ∣ Nat.card M.obj.V) ∧
      ∃ (f : M ⟶ finiteCoind U M.obj.V) (g : finiteCoind U M.obj.V ⟶ Q) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact := by
  let X := Rep.res U.toSubgroup.subtype M.obj
  let Y := Rep.trivial ℤ U.toSubgroup M.obj.V
  let v : X ⟶ Y := repHomOfAddHom X Y (AddMonoidHom.id M.obj.V) htriv
  let B := finiteCoind U M.obj.V
  let f : M ⟶ B := ObjectProperty.homMk (Rep.resCoindToHom U.toSubgroup.subtype M.obj _ v)
  have hf : Function.Injective f.hom.hom := by
    intro m m' hm
    have he := congrArg (fun y : B.obj.V ↦ y.val 1) hm
    change M.obj.ρ 1 m = M.obj.ρ 1 m' at he
    simpa only [map_one, Module.End.one_apply] using he
  let : Mono f := (smooth G).ι.mono_of_mono_map ((Rep.mono_iff_injective _).mpr hf)
  let Q := cokernel f
  let g : B ⟶ Q := cokernel.π f
  have hg : Function.Surjective g.hom.hom :=
    (Rep.epi_iff_surjective ((smooth G).ι.map g)).mp
      (inferInstanceAs (Epi ((smooth G).ι.map (cokernel.π f))))
  let : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  let e := finiteCoindEquiv U M.obj.V
  let : Finite B.obj.V := Finite.of_injective _ e.injective
  have hcard : Nat.card B.obj.V = Nat.card M.obj.V ^ Nat.card (G ⧸ U.toSubgroup) :=
    (Nat.card_congr e.toEquiv).trans Nat.card_fun
  have hdvd : Nat.card Q.obj.V ∣ Nat.card B.obj.V := by
    let : Module ℤ B.obj.V := B.obj.hV2
    let : Module ℤ Q.obj.V := Q.obj.hV2
    exact AddSubgroup.card_dvd_of_surjective g.hom.hom.toLinearMap.toAddMonoidHom hg
  refine ⟨Q, Finite.of_surjective _ hg, fun p hp hd ↦ ?_, f, g, cokernel.condition f, ?_⟩
  · have hb := dvd_trans hd hdvd
    rw [hcard] at hb
    exact hp.dvd_of_dvd_pow hb
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance

/-- The dimension shift by an open normal subgroup of a profinite group in Milne,
*Arithmetic Duality Theorems*, I.1.8. The quotient of the finite coinduced module
by `M` is finite and has order divisible only by primes dividing the order of `M`. -/
theorem exists_finiteCoind_shortExact [CompactSpace G] (M : DiscreteMod G) [Finite M.obj.V] :
    ∃ U : OpenNormalSubgroup G, (∀ (n : U.toSubgroup) (m : M.obj.V), M.obj.ρ n m = m) ∧
      ∃ Q : DiscreteMod G, Finite Q.obj.V ∧
        (∀ p : ℕ, p.Prime → p ∣ Nat.card Q.obj.V → p ∣ Nat.card M.obj.V) ∧
        ∃ (f : M ⟶ finiteCoind U M.obj.V) (g : finiteCoind U M.obj.V ⟶ Q) (w : f ≫ g = 0),
          (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_fixes M
  exact ⟨U, hU, exists_finiteCoind_shortExact_of_fixes M U hU⟩

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section

variable {B C : DiscreteMod G} {I : Type} [Fintype I] {X : I → DiscreteMod G}
    (p : ∀ i, B ⟶ X i) (j : ∀ i, X i ⟶ B) (h : ∑ i, p i ≫ j i = 𝟙 B)

include h in
private lemma ext_sum (r : ℕ) (x : Ext B C r) :
    ∑ i, (Ext.mk₀ (p i)).comp ((Ext.mk₀ (j i)).comp x (zero_add _)) (zero_add _) = x := by
  simp only [Ext.mk₀_comp_mk₀_assoc, ← Ext.sum_comp, ← Ext.mk₀_sum, h, Ext.mk₀_id_comp]

include h in
private theorem bijective_alphaMap_of_sum (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ))
    (r : ℕ) (hr : r ≤ 2) (hX : ∀ i, Function.Bijective (alphaMap ι (X i) r hr)) :
    Function.Bijective (alphaMap ι B r hr) := by
  constructor
  · intro x x' hxx
    have hj (i : I) : (Ext.mk₀ (j i)).comp x (zero_add _) =
        (Ext.mk₀ (j i)).comp x' (zero_add _) := by
      apply (hX i).1
      ext y
      change ι (y.comp _ (Nat.sub_add_cancel hr)) = ι (y.comp _ (Nat.sub_add_cancel hr))
      rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero]
      exact DFunLike.congr_fun hxx (y.comp (Ext.mk₀ (j i)) (add_zero _))
    exact (ext_sum p j h r x).symm.trans (by simp_rw [hj]; exact ext_sum p j h r x')
  · intro χ
    choose x hx using fun i ↦ (hX i).2 (χ.comp ((Ext.mk₀ (j i)).postcomp (trivialZ G)
      (add_zero (2 - r))))
    refine ⟨∑ i, (Ext.mk₀ (p i)).comp (x i) (zero_add _), AddMonoidHom.ext fun y ↦ ?_⟩
    change ι (y.comp _ (Nat.sub_add_cancel hr)) = χ y
    have hc (i : I) :
        ι (y.comp ((Ext.mk₀ (p i)).comp (x i) (zero_add _)) (Nat.sub_add_cancel hr)) =
          χ (y.comp (Ext.mk₀ (p i ≫ j i)) (add_zero _)) := by
      rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.mk₀_comp_mk₀,
        ← Ext.comp_assoc_of_second_deg_zero]
      exact DFunLike.congr_fun (hx i) (y.comp (Ext.mk₀ (p i)) (add_zero _))
    simp only [Ext.comp_sum, map_sum, hc]
    rw [← map_sum, ← Ext.comp_sum, ← Ext.mk₀_sum, h, Ext.comp_mk₀_id]

end

variable (G) in
/-- The trivial discrete representation on an additive group. -/
abbrev trivialA (A : Type u) [AddCommGroup A] : DiscreteMod G :=
  ⟨Rep.trivial ℤ G A, fun a ↦ by
    convert isOpen_univ
    ext g
    simp [mem_stab]⟩

private def trivialHom {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    trivialA G A ⟶ trivialA G B :=
  ObjectProperty.homMk (Rep.ofHom ⟨f.toIntLinearMap, fun g ↦ by ext x; simp⟩)

omit [IsTopologicalGroup G] in
private theorem trivial_decomposition (A : Type u) [AddCommGroup A] [Finite A] :
    ∃ (I : Type) (_ : Fintype I) (q e : I → ℕ),
      (∀ i, (q i).Prime ∧ q i ∣ Nat.card A) ∧
      ∃ (p : ∀ i, trivialA G A ⟶ trivialZMod G (q i ^ e i))
        (j : ∀ i, trivialZMod G (q i ^ e i) ⟶ trivialA G A), ∑ i, p i ≫ j i = 𝟙 _ := by
  classical
  obtain ⟨I, _, q, hq, e, ⟨s⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  let V := fun i ↦ ZMod (q i ^ e i)
  let t : A ≃+ ∀ i, V i := s.trans (DirectSum.addEquivProd _)
  let ins (i : I) : V i →+ A :=
    t.symm.toAddMonoidHom.comp (LinearMap.single ℤ V i).toAddMonoidHom
  let pr (i : I) : A →+ V i := (LinearMap.proj (R := ℤ) (φ := V) i).toAddMonoidHom.comp
    t.toAddMonoidHom
  let J := {i : I // e i ≠ 0}
  refine ⟨J, inferInstance, fun i ↦ q i, fun i ↦ e i, ?_,
    fun i ↦ trivialHom (AddEquiv.ulift.symm.toAddMonoidHom.comp (pr i)),
    fun i ↦ trivialHom ((ins i).comp AddEquiv.ulift.toAddMonoidHom), ?_⟩
  · intro i
    refine ⟨hq i, (dvd_pow_self _ i.prop).trans ?_⟩
    rw [← Nat.card_zmod (q i ^ e i)]
    apply AddSubgroup.card_dvd_of_injective (ins i)
    intro x y heq
    have hh := congrFun (t.symm.injective heq) i.val
    simpa [LinearMap.single_apply] using hh
  · apply ObjectProperty.hom_ext
    ext a
    let evalAt : (trivialA G A ⟶ trivialA G A) →+ A :=
      AddMonoidHom.mk' (fun f ↦ f.hom.hom a) (fun _ _ ↦ rfl)
    change evalAt _ = a
    rw [map_sum]
    change ∑ i : J, t.symm (Pi.single i.val (t a i.val)) = a
    rw [← map_sum, AddEquiv.symm_apply_eq]
    funext k
    rw [Finset.sum_apply]
    by_cases hk : e k = 0
    · have : Subsingleton (V k) := by
        dsimp [V]
        rw [hk, pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : J)]
      · exact Pi.single_eq_same _ _
      · intro i _ hi
        exact Pi.single_eq_of_ne (fun he ↦ hi (Subtype.ext he.symm)) _
      · simp

section

variable {H : Type u} [Group H] [TopologicalSpace H]
    {C : DiscreteMod G} (F : DiscreteMod H ⥤ DiscreteMod G) [F.Additive]
    (A : Type u) [AddCommGroup A] [Finite A]

/-- Milne's reduction to primary cyclic factors for an induced trivial module. -/
theorem bijective_alphaMap_induced (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ))
    (r : ℕ) (hr : r ≤ 2)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → ∀ k : ℕ,
      Function.Bijective (alphaMap ι (F.obj (trivialZMod H (p ^ k))) r hr)) :
    Function.Bijective (alphaMap ι (F.obj (trivialA H A)) r hr) := by
  obtain ⟨I, _, q, e, hq, p, j, hsum⟩ := trivial_decomposition (G := H) A
  refine bijective_alphaMap_of_sum (fun i ↦ F.map (p i)) (fun i ↦ F.map (j i)) ?_ _ r hr
    (fun i ↦ h (q i) (hq i).1 (hq i).2 (e i))
  have hF := congrArg F.map hsum
  rw [F.map_sum, F.map_id] at hF
  simpa only [Functor.map_comp] using hF

end

end SectionConjecture.Standard.DiscreteMod
