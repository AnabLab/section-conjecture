import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.EpiMono
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# Embedding a discrete module into an injective, cohomologically trivial one

Let `G` be a compact topological group and `M` a discrete `G`-module. Choose an embedding of the
abelian group `M` into an injective (that is, divisible) abelian group `D`. Then
`m ↦ (x ↦ x • m)` embeds `M` into the module `C(G, D)` of locally constant maps `G → D`, on which
`G` acts by right translation. This module is

* cohomologically trivial: `Hⁿ⁺¹(G, C(G, D)) = 0`
  (`TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot_int`);
* injective among discrete modules (`InjCoind.exists_extend`), since equivariant maps
  `X → C(G, D)` are additive maps `X → D`. The extension property is stated for a pair
  consisting of a continuous homomorphism of groups and an additive map compatible with it, so that
  it also covers restriction along that homomorphism.

So `C(G, D)` effaces both `Extⁿ(ℤ, -)` and continuous cohomology in positive degrees, which is what
their comparison in `SectionConjecture.Standard.DiscreteExt` needs. See J.-P. Serre, *Galois
Cohomology*, Springer, 1997, Chapter I, §2.2 and §2.5.

## Main definitions and results

* `InjCoind G M`: the module `C(G, D)`; `InjCoindQuotient G M`: its quotient by `M`.
* `injCoindShortExact G M`: the sequence `0 → M → C(G, D) → C(G, D) ⧸ M → 0`.
* `exists_extend_injCoindShortExact`: a compatible pair out of the kernel of a short exact sequence
  extends to a morphism from that sequence to the sequence of `C(G, D)`.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology

universe u

/-- An injective abelian group containing `M`. -/
def InjHull (M : Type u) [AddCommGroup M] : Type u :=
  (Injective.under (AddCommGrpCat.of M) : AddCommGrpCat.{u})

namespace InjHull

variable (M : Type u) [AddCommGroup M]

instance : AddCommGroup (InjHull M) :=
  inferInstanceAs (AddCommGroup (Injective.under (AddCommGrpCat.of M) : AddCommGrpCat.{u}))

/-- The trivial action of the trivial subgroup, for which `InjHull M` is coinduced. -/
instance {G : Type u} [Group G] : DistribMulAction (⊥ : Subgroup G) (InjHull M) where
  smul _ d := d
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The embedding of `M` into an injective abelian group. -/
def ι : M →+ InjHull M := (Injective.ι (AddCommGrpCat.of M)).hom

lemma ι_injective : Function.Injective (ι M) :=
  (AddCommGrpCat.mono_iff_injective _).mp (Injective.ι_mono (AddCommGrpCat.of M))

variable {M}

/-- Additive maps into `InjHull M` extend along injections. -/
lemma exists_extend {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (i : X →+ Y)
    (hi : Function.Injective i) (f : X →+ InjHull M) :
    ∃ k : Y →+ InjHull M, ∀ x, k (i x) = f x := by
  have : Mono (AddCommGrpCat.ofHom i) := (AddCommGrpCat.mono_iff_injective _).mpr hi
  let f' : AddCommGrpCat.of X ⟶ Injective.under (AddCommGrpCat.of M) := AddCommGrpCat.ofHom f
  refine ⟨(Injective.factorThru f' (AddCommGrpCat.ofHom i)).hom, fun x ↦ ?_⟩
  exact ConcreteCategory.congr_hom (Injective.comp_factorThru f' (AddCommGrpCat.ofHom i)) x

end InjHull

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The discrete `G`-module `C(G, D)` of locally constant maps from `G` to an injective abelian
group `D` containing `M`, with `G` acting by right translation. -/
abbrev InjCoind (M : Type u) [AddCommGroup M] : Type u := DiscreteCoind G ⊥ (InjHull M)

variable {G}

namespace InjCoind

variable {M : Type u} [AddCommGroup M]

/-- A locally constant map as an element of `C(G, D)`. -/
def mk (f : G → InjHull M) (hf : IsLocallyConstant f) : InjCoind G M :=
  DiscreteCoind.mk G ⊥ (InjHull M) f hf (by
    rintro ⟨u, hu⟩ g
    obtain rfl := Subgroup.mem_bot.mp hu
    rw [one_mul]
    rfl)

@[simp]
lemma mk_apply (f : G → InjHull M) (hf : IsLocallyConstant f) (g : G) : mk f hf g = f g := rfl

variable [IsTopologicalGroup G] {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]

/-- The map `b ↦ (h ↦ k (φ h • b))` into `C(H, D)` attached to an additive map `k : B → D` from
a discrete `G`-module and a continuous homomorphism `φ : H → G`. -/
def lift (φ : H →ₜ* G) (k : B →+ InjHull M) : B →+ InjCoind H M where
  toFun b := mk (fun h ↦ k (φ h • b)) (((IsLocallyConstant.iff_continuous _).mpr
    (φ.continuous_toFun.smul continuous_const : Continuous fun h : H ↦ φ h • b)).comp k)
  map_zero' := by ext h; simp
  map_add' a b := by ext h; simp

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp]
lemma lift_apply (φ : H →ₜ* G) (k : B →+ InjHull M) (b : B) (h : H) :
    lift φ k b h = k (φ h • b) := rfl

omit [IsTopologicalGroup G] in
lemma lift_smul (φ : H →ₜ* G) (k : B →+ InjHull M) (h : H) (b : B) :
    lift φ k (φ h • b) = h • lift φ k b := by
  ext x
  rw [DiscreteCoind.coe_smul, lift_apply, lift_apply, map_mul, mul_smul]

omit [IsTopologicalGroup G] in
/-- **`C(H, D)` is injective among discrete modules**, for compatible pairs: for a continuous
homomorphism `φ : H → G`, an injective additive map `i : A → B` which is equivariant for `H` and a
map `f : A → C(H, D)` equivariant for `H`, there is an equivariant extension of `f` to the discrete
`G`-module `B`. -/
lemma exists_extend (φ : H →ₜ* G) {A : Type u} [AddCommGroup A] [DistribMulAction H A]
    (i : A →+ B) (hi : Function.Injective i) (hiH : ∀ (h : H) (a : A), i (h • a) = φ h • i a)
    (f : A →+ InjCoind H M) (hf : ∀ (h : H) (a : A), f (h • a) = h • f a) :
    ∃ F : B →+ InjCoind H M, (∀ (h : H) (b : B), F (φ h • b) = h • F b) ∧ ∀ a, F (i a) = f a := by
  obtain ⟨k, hk⟩ := InjHull.exists_extend i hi ((DiscreteCoind.eval H ⊥ (InjHull M)).comp f)
  refine ⟨lift φ k, lift_smul φ k, fun a ↦ ?_⟩
  ext h
  rw [lift_apply, ← hiH, hk, AddMonoidHom.comp_apply, hf, DiscreteCoind.eval_apply,
    DiscreteCoind.coe_smul, one_mul]

variable (G M) [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- The embedding `m ↦ (x ↦ x • m)` of `M` into `C(G, D)`. -/
def unit : M →+ InjCoind G M := lift (ContinuousMonoidHom.id G) (InjHull.ι M)

omit [IsTopologicalGroup G] in
@[simp]
lemma unit_apply (m : M) (g : G) : unit G M m g = InjHull.ι M (g • m) := rfl

lemma unit_smul (g : G) (m : M) : unit G M (g • m) = g • unit G M m :=
  lift_smul (ContinuousMonoidHom.id G) _ g m

omit [IsTopologicalGroup G] in
lemma unit_injective : Function.Injective (unit G M) := fun m n h ↦ by
  have := DFunLike.congr_fun h 1
  rw [unit_apply, unit_apply, one_smul, one_smul] at this
  exact InjHull.ι_injective M this

end InjCoind

variable (G) [IsTopologicalGroup G] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]

/-- The quotient `C(G, D) ⧸ M`, with the discrete topology. -/
def InjCoindQuotient : Type u := InjCoind G M ⧸ (InjCoind.unit G M).range

namespace InjCoindQuotient

instance : AddCommGroup (InjCoindQuotient G M) :=
  inferInstanceAs (AddCommGroup (InjCoind G M ⧸ (InjCoind.unit G M).range))

instance : TopologicalSpace (InjCoindQuotient G M) := ⊥

instance : DiscreteTopology (InjCoindQuotient G M) := ⟨rfl⟩

/-- The projection `C(G, D) → C(G, D) ⧸ M`. -/
def mk : InjCoind G M →+ InjCoindQuotient G M := QuotientAddGroup.mk' _

omit [IsTopologicalGroup G] in
lemma mk_surjective : Function.Surjective (mk G M) := QuotientAddGroup.mk'_surjective _

instance : DistribMulAction G (InjCoindQuotient G M) where
  smul g := QuotientAddGroup.map _ _ (DistribSMul.toAddMonoidHom (InjCoind G M) g) <| by
    rintro _ ⟨m, rfl⟩
    exact ⟨g • m, InjCoind.unit_smul G M g m⟩
  one_smul q := by
    obtain ⟨f, rfl⟩ := mk_surjective G M q
    exact congrArg (mk G M) (one_smul G f)
  mul_smul g h q := by
    obtain ⟨f, rfl⟩ := mk_surjective G M q
    exact congrArg (mk G M) (mul_smul g h f)
  smul_zero g := map_zero (QuotientAddGroup.map _ _ _ _)
  smul_add g := map_add (QuotientAddGroup.map _ _ _ _)

lemma mk_smul (g : G) (f : InjCoind G M) : mk G M (g • f) = g • mk G M f := rfl

instance [CompactSpace G] : ContinuousSMul G (InjCoindQuotient G M) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun q ↦ ?_
  obtain ⟨f, rfl⟩ := mk_surjective G M q
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) (stabilizer_isOpen G f)
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  rw [← mk_smul, hg]

end InjCoindQuotient

/-- The short exact sequence `0 → M → C(G, D) → C(G, D) ⧸ M → 0` of discrete `G`-modules, whose
middle term is injective and cohomologically trivial. -/
def injCoindShortExact : DiscreteShortExact G M (InjCoind G M) (InjCoindQuotient G M) where
  incl := InjCoind.unit G M
  proj := InjCoindQuotient.mk G M
  incl_equivariant := InjCoind.unit_smul G M
  proj_equivariant := InjCoindQuotient.mk_smul G M
  incl_injective := InjCoind.unit_injective G M
  proj_surjective := InjCoindQuotient.mk_surjective G M
  exact f := QuotientAddGroup.eq_zero_iff f

variable {G M} {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B C N : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C] [TopologicalSpace C]
  [DiscreteTopology C] [DistribMulAction G C] [AddCommGroup N] [TopologicalSpace N]
  [DiscreteTopology N] [DistribMulAction H N] [ContinuousSMul H N]

omit [IsTopologicalGroup G] in
/-- **Compatible pairs extend to effacements.** Let `0 → A → B → C → 0` be a short exact sequence
of discrete `G`-modules, `φ : H → G` a continuous homomorphism and `f : A → N` an additive map to a
discrete `H`-module with `f (φ h • a) = h • f a`. Then `f` extends to a morphism, compatible with
`φ`, to the sequence `0 → N → C(H, D) → C(H, D) ⧸ N → 0`. -/
theorem exists_extend_injCoindShortExact (S : DiscreteShortExact G A B C) (φ : H →ₜ* G)
    (f : A →+ N) (hf : ∀ (h : H) (a : A), f (φ h • a) = h • f a) :
    ∃ (fB : B →+ InjCoind H N) (fC : C →+ InjCoindQuotient H N),
      (∀ (h : H) (b : B), fB (φ h • b) = h • fB b) ∧
      (∀ (h : H) (c : C), fC (φ h • c) = h • fC c) ∧
      (∀ a : A, fB (S.incl a) = (injCoindShortExact H N).incl (f a)) ∧
      ∀ b : B, fC (S.proj b) = (injCoindShortExact H N).proj (fB b) := by
  let : DistribMulAction H A := DistribMulAction.compHom A (φ : H →* G)
  obtain ⟨fB, hB, hBA⟩ := InjCoind.exists_extend φ S.incl S.incl_injective
    (fun h a ↦ S.incl_equivariant (φ h) a) ((InjCoind.unit H N).comp f) (fun h a ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← InjCoind.unit_smul, ← hf]
      rfl)
  have hker : S.proj.ker ≤ ((injCoindShortExact H N).proj.comp fB).ker := by
    intro b hb
    obtain ⟨a, rfl⟩ := (S.exact b).mp hb
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hBA]
    exact (injCoindShortExact H N).proj_incl (f a)
  let fC : C →+ InjCoindQuotient H N :=
    S.proj.liftOfRightInverse _ (Function.rightInverse_surjInv S.proj_surjective)
      ⟨(injCoindShortExact H N).proj.comp fB, hker⟩
  have hC (b : B) : fC (S.proj b) = (injCoindShortExact H N).proj (fB b) :=
    S.proj.liftOfRightInverse_comp_apply _ _ ⟨(injCoindShortExact H N).proj.comp fB, hker⟩ b
  refine ⟨fB, fC, hB, fun h c ↦ ?_, hBA, hC⟩
  obtain ⟨b, rfl⟩ := S.proj_surjective c
  rw [← S.proj_equivariant, hC, hC, hB, (injCoindShortExact H N).proj_equivariant]

end SectionConjecture.Standard
