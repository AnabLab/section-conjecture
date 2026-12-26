import Mathlib.GroupTheory.FiniteAbelian.Basic
import SectionConjecture.Standard.InjectiveEffacement
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

/-!
# The internal hom out of a finite module: exactness and acyclicity

Let `A` be a finite discrete module over a compact group `G`, killed by `n`. Two facts make
`B ↦ Hom(A, B)` compatible with dimension shifting on the discrete `G`-modules `B` divisible by
`n`:

* `internalHomShortExact`: `Hom(A, -)` is exact on `0 → B → B' → B'' → 0` when `B` is divisible by
  `n`. This is `Ext¹_ℤ(A, B) = 0`, proved here by lifting along a decomposition of `A` into cyclic
  groups (`exists_lift_of_nsmul_surjective`);
* `subsingleton_continuousCohomology_internalHom_discreteCoind`: `Hom(A, C(G, D))` is
  again coinduced from the trivial group, namely `C(G, Hom(A, D))` (`internalHomCoindEquiv`), so it
  has no higher cohomology.

See J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, §0,
Example 0.8, for the place where these are used.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology

section Lift

/-- **`Ext¹_ℤ(A, B) = 0` for `n`-divisible `B` and finite `A` killed by `n`**, as a lifting
property: a homomorphism from `A` to the quotient `Q` of `I` by `B` lifts to `I`. -/
theorem exists_lift_of_nsmul_surjective {A B I Q : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup B] [AddCommGroup I] [AddCommGroup Q] {i : B →+ I} {p : I →+ Q}
    (hp : Function.Surjective p) (hip : Function.Exact i p) {n : ℕ} (hA : ∀ a : A, n • a = 0)
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (φ : A →+ Q) : ∃ ψ : A →+ I, ∀ a, p (ψ a) = φ a := by
  classical
  obtain ⟨ι, _, q, -, e, ⟨σ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  -- the generator of the `j`-th cyclic summand lifts to an element of the same order
  have hgen (j : ι) : ∃ x : I, (q j ^ e j) • x = 0 ∧
      p x = φ (σ.symm (DirectSum.of (fun j ↦ ZMod (q j ^ e j)) j 1)) := by
    set m := q j ^ e j
    set a := σ.symm (DirectSum.of (fun j ↦ ZMod (q j ^ e j)) j 1) with ha
    have hma : m • a = 0 := by
      rw [ha, ← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero,
        map_zero]
    obtain ⟨k, hk⟩ : m ∣ n := by
      have h := hA a
      rw [ha, ← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_one, map_eq_zero_iff _ σ.symm.injective,
        map_eq_zero_iff _ (DirectSum.of_injective j)] at h
      exact (ZMod.natCast_eq_zero_iff n m).mp h
    obtain ⟨x, hx⟩ := hp (φ a)
    obtain ⟨b, hb⟩ := (hip (m • x)).mp (by rw [map_nsmul, hx, ← map_nsmul, hma, map_zero])
    obtain ⟨b₀, hb₀⟩ := hB b
    refine ⟨x - i (k • b₀), ?_, ?_⟩
    · rw [smul_sub, ← map_nsmul, smul_smul, ← hk, hb₀, hb, sub_self]
    · rw [map_sub, (hip _).mpr ⟨_, rfl⟩, sub_zero, hx]
  choose x hx hpx using hgen
  let F : (DirectSum ι fun j ↦ ZMod (q j ^ e j)) →+ I :=
    DirectSum.toAddMonoid fun j ↦ ZMod.lift (q j ^ e j)
      ⟨zmultiplesHom I (x j), (natCast_zsmul _ _).trans (hx j)⟩
  have hF : p.comp F = φ.comp σ.symm.toAddMonoidHom := by
    refine DirectSum.addHom_ext fun j y ↦ ?_
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    have hy : DirectSum.of (fun j ↦ ZMod (q j ^ e j)) j (y : ZMod (q j ^ e j)) =
        y • DirectSum.of (fun j ↦ ZMod (q j ^ e j)) j 1 := by
      rw [← map_zsmul, zsmul_eq_mul, mul_one]
    have hj : F (DirectSum.of (fun j ↦ ZMod (q j ^ e j)) j 1) = x j := by
      have h := ZMod.lift_coe (q j ^ e j)
        (⟨zmultiplesHom I (x j), (natCast_zsmul _ _).trans (hx j)⟩ :
          {f : ℤ →+ I // f (q j ^ e j : ℕ) = 0}) 1
      rw [Int.cast_one] at h
      refine (DirectSum.toAddMonoid_of _ _ _).trans (h.trans ?_)
      simp
    rw [hy, map_zsmul, map_zsmul, AddMonoidHom.comp_apply, hj, hpx]
    rfl
  refine ⟨F.comp σ.toAddMonoidHom, fun a ↦ ?_⟩
  refine (DFunLike.congr_fun hF (σ a)).trans ?_
  exact congrArg φ (σ.symm_apply_apply a)

end Lift

section Exact

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] [DistribMulAction G A] [Finite A]
  {B I Q : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [AddCommGroup I] [TopologicalSpace I] [DiscreteTopology I] [DistribMulAction G I]
  [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q]

/-- **`Hom(A, -)` is exact on `0 → B → I → Q → 0`** for a finite `A` killed by `n` and a `B`
divisible by `n`. -/
def internalHomShortExact (S : DiscreteShortExact G B I Q) {n : ℕ} (hA : ∀ a : A, n • a = 0)
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) :
    DiscreteShortExact G (InternalHom G A B) (InternalHom G A I) (InternalHom G A Q) where
  incl := (InternalHom.postcomp G (M := A)
    ({ S.incl with map_smul' := S.incl_equivariant } : B →+[G] I)).toAddMonoidHom
  proj := (InternalHom.postcomp G (M := A)
    ({ S.proj with map_smul' := S.proj_equivariant } : I →+[G] Q)).toAddMonoidHom
  incl_equivariant g φ := map_smul (InternalHom.postcomp G (M := A)
    ({ S.incl with map_smul' := S.incl_equivariant } : B →+[G] I)) g φ
  proj_equivariant g φ := map_smul (InternalHom.postcomp G (M := A)
    ({ S.proj with map_smul' := S.proj_equivariant } : I →+[G] Q)) g φ
  incl_injective := InternalHom.postcomp_injective (M := A)
    (f := ({ S.incl with map_smul' := S.incl_equivariant } : B →+[G] I)) S.incl_injective
  proj_surjective φ := by
    obtain ⟨ψ, hψ⟩ := exists_lift_of_nsmul_surjective S.proj_surjective S.exact hA hB
      φ.toAddMonoidHom
    exact ⟨InternalHom.of G ψ, InternalHom.ext (AddMonoidHom.ext hψ)⟩
  exact φ := by
    constructor
    · intro h
      have hφ (a : A) : ∃ b, S.incl b = φ.toAddMonoidHom a := (S.exact _).mp
        (DFunLike.congr_fun (congrArg InternalHom.toAddMonoidHom h) a)
      choose ψ hψ using hφ
      refine ⟨InternalHom.of G (AddMonoidHom.mk' ψ fun a a' ↦ S.incl_injective ?_),
        InternalHom.ext (AddMonoidHom.ext hψ)⟩
      rw [map_add, hψ, hψ, hψ, map_add]
    · rintro ⟨ψ, rfl⟩
      exact InternalHom.ext (AddMonoidHom.ext fun a ↦ S.proj_incl _)

end Exact

section Acyclic

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A] [Finite A] (D : Type) [AddCommGroup D]
  [DistribMulAction (⊥ : Subgroup G) D]

/-- **The internal hom into a module coinduced from the trivial group is coinduced**:
`Hom(A, C(G, D)) ≃ C(G, Hom(A, D))`, sending `Φ` to `x ↦ (a ↦ Φ (x⁻¹ • a) x)`, for a finite
`A`. -/
def internalHomCoindEquiv :
    InternalHom G A (DiscreteCoind G ⊥ D) ≃+ DiscreteCoind G ⊥ (A →+ D) where
  toFun Φ := DiscreteCoind.mk G ⊥ (A →+ D)
    (fun x ↦ AddMonoidHom.mk' (fun a ↦ Φ.toAddMonoidHom (x⁻¹ • a) x) fun a a' ↦ by
      rw [smul_add, map_add, DiscreteCoind.coe_add, Pi.add_apply])
    (by
      let : TopologicalSpace D := ⊥
      have : DiscreteTopology D := ⟨rfl⟩
      refine IsLocallyConstant.desc _ (fun f : A →+ D ↦ (f : A → D)) ?_ DFunLike.coe_injective
      refine (IsLocallyConstant.iff_continuous _).mpr (continuous_pi fun a ↦ ?_)
      have h : Continuous fun q : A × G ↦ Φ.toAddMonoidHom q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun a ↦
          (DiscreteCoind.isLocallyConstant (Φ.toAddMonoidHom a)).continuous
      exact h.comp ((continuous_inv.smul continuous_const).prodMk continuous_id))
    (by
      rintro ⟨u, hu⟩ g
      obtain rfl := Subgroup.mem_bot.mp hu
      rw [one_mul]
      exact (one_smul _ _).symm)
  invFun F := InternalHom.of G (AddMonoidHom.mk'
    (fun a ↦ DiscreteCoind.mk G ⊥ D (fun x ↦ F x (x • a))
      (by
        let : TopologicalSpace D := ⊥
        have : DiscreteTopology D := ⟨rfl⟩
        refine (IsLocallyConstant.iff_continuous _).mpr ?_
        have h : Continuous fun q : A × G ↦ F q.2 q.1 :=
          continuous_prod_of_discrete_left.2 fun a ↦
            ((DiscreteCoind.isLocallyConstant F).comp fun f : A →+ D ↦ f a).continuous
        exact h.comp ((continuous_id.smul continuous_const).prodMk continuous_id))
      (by
        rintro ⟨u, hu⟩ g
        obtain rfl := Subgroup.mem_bot.mp hu
        rw [one_mul]
        exact (one_smul _ _).symm))
    fun a a' ↦ by
      ext x
      simp [smul_add])
  left_inv Φ := by
    ext a x
    simp
  right_inv F := by
    ext x a
    simp
  map_add' Φ Ψ := by
    ext x a
    simp

variable {G A D} in
lemma internalHomCoindEquiv_apply (Φ : InternalHom G A (DiscreteCoind G ⊥ D)) (x : G) (a : A) :
    internalHomCoindEquiv G A D Φ x a = Φ.toAddMonoidHom (x⁻¹ • a) x := rfl

variable {G A D} in
lemma internalHomCoindEquiv_smul (g : G) (Φ : InternalHom G A (DiscreteCoind G ⊥ D)) :
    internalHomCoindEquiv G A D (g • Φ) = g • internalHomCoindEquiv G A D Φ := by
  ext x a
  rw [DiscreteCoind.coe_smul, internalHomCoindEquiv_apply, internalHomCoindEquiv_apply,
    InternalHom.toAddMonoidHom_smul, homAction_apply, DiscreteCoind.coe_smul, mul_inv_rev,
    mul_smul]

/-- **`Hom(A, C(G, D))` has no higher cohomology**, for a finite `A`. -/
theorem subsingleton_continuousCohomology_internalHom_discreteCoind [CompactSpace G] (r : ℕ) :
    Subsingleton (continuousCohomology (r + 1)
      (ofDiscreteModule ℤ G (InternalHom G A (DiscreteCoind G ⊥ D)))) :=
  ContinuousCohomology.subsingleton_continuousCohomology_of_iso
    (ofDiscreteModuleIso (internalHomCoindEquiv G A D).toIntLinearEquiv
      internalHomCoindEquiv_smul) (r + 1)

end Acyclic

end SectionConjecture.Standard
