import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Ultra.Basic
import SectionConjecture.Standard.CohomologyRationalization
import SectionConjecture.Standard.ContinuousCohomologyTower
import TauCeti.Algebra.GroupAction.QuotientAddGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-!
# Continuous cohomology of a `ℚ_p`-Banach representation above the cohomological dimension

Let `Q` be a compact group with `cd_p Q ≤ n`, and `W` a `ℚ_p`-Banach space with ultrametric norm
on which `Q` acts continuously. Then `Hⁱ(Q, W) = 0` for `i > n`
(`BanachVanishing.subsingleton_continuousCohomology`).

* `BanachVanishing.subsingleton_continuousCohomology_of_tower`: let `X` be a topological
  `Q`-module, without `p`-torsion, whose subgroups `pᵐX` form a basis of neighbourhoods of `0`,
  and which is `p`-adically separated and complete. Then `Hⁱ(Q, X) = 0` for `i > n`. Indeed `X`
  is the inverse limit of the discrete `p`-primary torsion modules `X/pᵐ` (`Level`), so the
  homogeneous cochains of `X` are the inverse limit of those of the `X/pᵐ`
  (`CohomologyLimit.isLimTower_of_isSmoothDiscrete`). The groups `Hⁱ(Q, X/pᵐ)` vanish for
  `i > n`, and the maps `Hⁱ⁻¹(Q, X/pᵐ⁺¹) → Hⁱ⁻¹(Q, X/pᵐ)` are onto by the long exact sequence of
  `0 → X/p → X/pᵐ⁺¹ → X/pᵐ → 0` (`levelShortExact`), as `Hⁱ(Q, X/p) = 0`. So the `lim¹` term
  vanishes (`CohomologyLimit.IsLimTower.eq_zero_of_homologyMap_eq_zero_of_surjective`).
* For the Banach space `W`, the vectors whose orbit stays in the unit ball form an open,
  bounded, `Q`-stable `ℤ_p`-lattice `W°` (`lattice`; open by the tube lemma, as `Q` is compact),
  to which the first step applies. Every class of `Hⁱ(Q, W)` is, up to a power of `p`, the image
  of a class of `Hⁱ(Q, W°)` (`exists_pow_smul_eq_cohomologySpecialization`), so it vanishes.
-/

namespace SectionConjecture.Standard.BanachVanishing

open CategoryTheory TauCeti Topology Filter

/-! ### The levels `V / pᵐV` -/

section Levels

variable (p : ℕ) (V : Type) [AddCommGroup V]

/-- The subgroup `pᵐV` of an abelian group `V`. -/
def powSubgroup (m : ℕ) : AddSubgroup V :=
  (nsmulAddMonoidHom (p ^ m) : V →+ V).range

variable {p V}

/-- Membership in `pᵐV`. -/
theorem mem_powSubgroup {m : ℕ} {x : V} :
    x ∈ powSubgroup p V m ↔ ∃ y : V, (p ^ m) • y = x :=
  AddMonoidHom.mem_range

variable (p V) in
/-- The subgroups `pᵐV` decrease with `m`. -/
theorem powSubgroup_antitone : Antitone (powSubgroup p V) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_powSubgroup.1 hx
    exact mem_powSubgroup.2 ⟨p • y, by rw [smul_smul, ← pow_succ]⟩

/-- `pᵐV` is stable under any distributive action. -/
theorem smul_mem_powSubgroup {G : Type*} [Monoid G] [DistribMulAction G V] (g : G) {m : ℕ}
    {x : V} (hx : x ∈ powSubgroup p V m) : g • x ∈ powSubgroup p V m := by
  obtain ⟨y, rfl⟩ := mem_powSubgroup.1 hx
  exact mem_powSubgroup.2 ⟨g • y, (map_nsmul (DistribSMul.toAddMonoidHom V g) _ y).symm⟩

variable (p V) in
/-- The level `V / pᵐV`, with the discrete topology. -/
def Level (m : ℕ) : Type := V ⧸ powSubgroup p V m

/-- The group structure of `V / pᵐV`. -/
instance (m : ℕ) : AddCommGroup (Level p V m) :=
  inferInstanceAs (AddCommGroup (V ⧸ powSubgroup p V m))

/-- `V / pᵐV` carries the discrete topology. -/
instance (m : ℕ) : TopologicalSpace (Level p V m) := ⊥

/-- `V / pᵐV` is discrete. -/
instance (m : ℕ) : DiscreteTopology (Level p V m) := ⟨rfl⟩

/-- The action on `V / pᵐV` induced by an action on `V`. -/
instance {G : Type*} [Monoid G] [DistribMulAction G V] (m : ℕ) :
    DistribMulAction G (Level p V m) :=
  (powSubgroup p V m).quotientDistribMulAction fun g _ hx ↦ smul_mem_powSubgroup g hx

variable (p V) in
/-- The projection `V → V / pᵐV`. -/
def Level.mk (m : ℕ) : V →+ Level p V m :=
  QuotientAddGroup.mk' (powSubgroup p V m)

/-- The projection `V → V / pᵐV` is onto. -/
theorem Level.mk_surjective (m : ℕ) : Function.Surjective (Level.mk p V m) :=
  QuotientAddGroup.mk'_surjective _

/-- The kernel of `V → V / pᵐV` is `pᵐV`. -/
theorem Level.mk_eq_zero_iff {m : ℕ} {x : V} : Level.mk p V m x = 0 ↔ x ∈ powSubgroup p V m :=
  QuotientAddGroup.eq_zero_iff x

/-- The projection `V → V / pᵐV` is equivariant. -/
theorem Level.smul_mk {G : Type*} [Monoid G] [DistribMulAction G V] (g : G) (m : ℕ) (x : V) :
    g • Level.mk p V m x = Level.mk p V m (g • x) :=
  rfl

variable (p V) in
/-- The transition map `V / pᵐ⁺¹V → V / pᵐV`. -/
def Level.trans (m : ℕ) : Level p V (m + 1) →+ Level p V m :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id V) (powSubgroup_antitone p V (Nat.le_succ m))

/-- The transition map on classes. -/
theorem Level.trans_mk (m : ℕ) (x : V) :
    Level.trans p V m (Level.mk p V (m + 1) x) = Level.mk p V m x :=
  rfl

/-- The transition map is equivariant. -/
theorem Level.trans_smul {G : Type*} [Monoid G] [DistribMulAction G V] (m : ℕ) (g : G)
    (b : Level p V (m + 1)) : Level.trans p V m (g • b) = g • Level.trans p V m b := by
  obtain ⟨x, rfl⟩ := Level.mk_surjective (m + 1) b
  rfl

variable (p V) in
/-- Multiplication by `pᵐ`, as a map `V / pV → V / pᵐ⁺¹V`. -/
def Level.mulPow (m : ℕ) : Level p V 1 →+ Level p V (m + 1) :=
  QuotientAddGroup.map _ _ (nsmulAddMonoidHom (p ^ m)) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_powSubgroup.1 hx
    exact AddSubgroup.mem_comap.2 (mem_powSubgroup.2 ⟨y, by
      rw [nsmulAddMonoidHom_apply, smul_smul, pow_one, ← pow_succ]⟩)

/-- Multiplication by `pᵐ` on classes. -/
theorem Level.mulPow_mk (m : ℕ) (x : V) :
    Level.mulPow p V m (Level.mk p V 1 x) = Level.mk p V (m + 1) ((p ^ m) • x) :=
  rfl

/-- Multiplication by `pᵐ` is equivariant. -/
theorem Level.mulPow_smul {G : Type*} [Monoid G] [DistribMulAction G V] (m : ℕ) (g : G)
    (b : Level p V 1) : Level.mulPow p V m (g • b) = g • Level.mulPow p V m b := by
  obtain ⟨x, rfl⟩ := Level.mk_surjective 1 b
  rw [Level.smul_mk, Level.mulPow_mk, Level.mulPow_mk, Level.smul_mk]
  exact congrArg _ (map_nsmul (DistribSMul.toAddMonoidHom V g) _ x).symm

variable (p) in
/-- `V / pᵐV` is `p`-primary torsion. -/
theorem isPPrimaryTorsion_level (m : ℕ) : IsPPrimaryTorsion p (Level p V m) := fun b ↦ by
  obtain ⟨x, rfl⟩ := Level.mk_surjective m b
  refine AddCommGroup.mem_primaryComponent.2 ⟨m, ?_⟩
  rw [← map_nsmul, Level.mk_eq_zero_iff, mem_powSubgroup]
  exact ⟨x, rfl⟩

/-- The short exact sequence `0 → V/p → V/pᵐ⁺¹ → V/pᵐ → 0` of a `p`-torsion-free `G`-module `V`,
the first map being multiplication by `pᵐ`. -/
def levelShortExact {G : Type} [Monoid G] [DistribMulAction G V]
    (hfree : ∀ (k : ℕ) (x : V), (p ^ k) • x = 0 → x = 0) (m : ℕ) :
    ContCohomology.DiscreteShortExact G (Level p V 1) (Level p V (m + 1)) (Level p V m) where
  incl := Level.mulPow p V m
  proj := Level.trans p V m
  incl_equivariant g b := Level.mulPow_smul m g b
  proj_equivariant g b := Level.trans_smul m g b
  incl_injective := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Level.mk_surjective 1 a
    rw [Level.mulPow_mk, Level.mk_eq_zero_iff, mem_powSubgroup] at ha
    obtain ⟨y, hy⟩ := ha
    rw [Level.mk_eq_zero_iff, mem_powSubgroup]
    refine ⟨y, sub_eq_zero.1 (hfree m _ ?_)⟩
    rw [smul_sub, smul_smul, pow_one, ← pow_succ, hy, sub_self]
  proj_surjective c := by
    obtain ⟨x, rfl⟩ := Level.mk_surjective m c
    exact ⟨_, Level.trans_mk m x⟩
  exact b := by
    obtain ⟨x, rfl⟩ := Level.mk_surjective (m + 1) b
    rw [Level.trans_mk, Level.mk_eq_zero_iff, mem_powSubgroup]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Level.mk p V 1 y, Level.mulPow_mk m y⟩
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := Level.mk_surjective 1 a
      change Level.mulPow p V m _ = _ at ha
      rw [Level.mulPow_mk] at ha
      have h : Level.mk p V (m + 1) (x - (p ^ m) • y) = 0 := by
        rw [map_sub, ha, sub_self]
      obtain ⟨z, hz⟩ := mem_powSubgroup.1
        (powSubgroup_antitone p V (Nat.le_succ m) (Level.mk_eq_zero_iff.1 h))
      exact ⟨z + y, by rw [smul_add, hz, sub_add_cancel]⟩

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The projection `V → V / pᵐV` is continuous when `pᵐV` is open. -/
theorem Level.continuous_mk {m : ℕ} (h : IsOpen (powSubgroup p V m : Set V)) :
    Continuous (Level.mk p V m) := by
  refine continuous_discrete_rng.2 fun b ↦ ?_
  obtain ⟨y, rfl⟩ := Level.mk_surjective m b
  have : (Level.mk p V m) ⁻¹' {Level.mk p V m y} =
      (fun x ↦ x - y) ⁻¹' (powSubgroup p V m : Set V) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      ← Level.mk_eq_zero_iff, map_sub, sub_eq_zero]
  rw [this]
  exact h.preimage (continuous_sub_right y)

/-- A continuous action on `V` induces a continuous action on the discrete `V / pᵐV` when
`pᵐV` is open. -/
theorem Level.continuousSMul {G : Type*} [Monoid G] [TopologicalSpace G] [DistribMulAction G V]
    [ContinuousSMul G V] {m : ℕ} (h : IsOpen (powSubgroup p V m : Set V)) :
    ContinuousSMul G (Level p V m) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Level.mk_surjective m b
  simp only [Level.smul_mk]
  exact (Level.continuous_mk h).comp (continuous_id.smul continuous_const)

end Levels

/-! ### Vanishing for `p`-adically complete coefficients -/

section Tower

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  (p : ℕ)

/-- Let `Q` be a compact group with `cd_p Q ≤ n` and `V` a topological `Q`-module with
continuous action `σ`, without `p`-torsion, such that the subgroups `pᵐV` form a basis of
neighbourhoods of `0`, and `p`-adically separated and complete. Then `Hⁱ(Q, V) = 0` for `i > n`:
`V` is the inverse limit of the discrete `p`-primary torsion modules `V / pᵐV`, whose
cohomology vanishes above `n`, and the `lim¹` term vanishes by Mittag-Leffler, see the module
docstring. -/
theorem subsingleton_continuousCohomology_of_tower {n : ℕ}
    (hcd : CohomologicalDimensionLE.{0} p Q n) {V : Type} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (σ : ContRepresentation ℤ Q V)
    (hσ : Continuous fun x : Q × V ↦ σ x.1 x.2)
    (hfree : ∀ (k : ℕ) (x : V), (p ^ k) • x = 0 → x = 0)
    (hbasis : (𝓝 (0 : V)).HasBasis (fun _ ↦ True) fun m ↦ (powSubgroup p V m : Set V))
    (hsep : ∀ x : V, (∀ m, x ∈ powSubgroup p V m) → x = 0)
    (hcomplete : ∀ y : ℕ → V, (∀ m, y (m + 1) - y m ∈ powSubgroup p V m) →
      ∃ x, ∀ m, x - y m ∈ powSubgroup p V m)
    {i : ℕ} (hi : n < i) : Subsingleton (continuousCohomology i (TopRep.of σ)) := by
  let : DistribMulAction Q V := TopRep.distribMulAction (TopRep.of σ)
  have : ContinuousSMul Q V := ⟨hσ⟩
  have hopen : ∀ m, IsOpen (powSubgroup p V m : Set V) := fun m ↦
    AddSubgroup.isOpen_of_mem_nhds _ (hbasis.mem_of_mem trivial)
  have : ∀ m, ContinuousSMul Q (Level p V m) := fun m ↦ Level.continuousSMul (hopen m)
  let Y : ℕ → TopRep.{0} ℤ Q := fun m ↦ ofDiscreteModule ℤ Q (Level p V m)
  let π : ∀ m, TopRep.of σ ⟶ Y m := fun m ↦ ConcreteCategory.ofHom (C := TopRep ℤ Q)
    { toContinuousLinearMap :=
        ⟨(Level.mk p V m).toIntLinearMap, Level.continuous_mk (hopen m)⟩
      isIntertwining' g := by ext x; rfl }
  let t : ∀ m, Y (m + 1) ⟶ Y m := fun m ↦
    ofDiscreteModuleMap (Level.trans p V m).toIntLinearMap (Level.trans_smul m)
  have hπ : ∀ m, π (m + 1) ≫ t m = π m := fun m ↦ by ext; rfl
  have ht : ∀ m, Function.Surjective (t m).hom := fun m c ↦ by
    obtain ⟨x, rfl⟩ := Level.mk_surjective m c
    exact ⟨Level.mk p V (m + 1) x, Level.trans_mk m x⟩
  have hemb : IsEmbedding fun (x : TopRep.of σ) (m : ℕ) ↦ (π m).hom x := by
    let φ : V →+ ∀ m, Level p V m := AddMonoidHom.pi fun m ↦ Level.mk p V m
    have hφ : (fun (x : TopRep.of σ) (m : ℕ) ↦ (π m).hom x) = φ := rfl
    have hc : Continuous φ := continuous_pi fun m ↦ Level.continuous_mk (hopen m)
    rw [hφ]
    refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_), ?_⟩
    · have h0 := (hc.tendsto 0).le_comap
      rw [map_zero] at h0
      exact h0
    · intro U hU
      obtain ⟨m, -, hm⟩ := hbasis.mem_iff.1 hU
      refine Filter.mem_comap.2 ⟨{y | y m = 0}, ?_, fun x hx ↦ hm (Level.mk_eq_zero_iff.1 hx)⟩
      exact ((isOpen_discrete {(0 : Level p V m)}).preimage (continuous_apply m)).mem_nhds rfl
    · intro x x' h
      refine sub_eq_zero.1 (hsep _ fun m ↦ Level.mk_eq_zero_iff.1 ?_)
      rw [map_sub]
      exact sub_eq_zero.2 (congrFun h m)
  have hlim : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) →
      ∃ x : TopRep.of σ, ∀ m, (π m).hom x = y m := by
    intro y hy
    choose z hz using fun m ↦ Level.mk_surjective (p := p) (V := V) m (y m)
    obtain ⟨x, hx⟩ := hcomplete z fun m ↦ by
      rw [← Level.mk_eq_zero_iff, map_sub, ← Level.trans_mk m (z (m + 1)), hz, hz]
      exact sub_eq_zero.2 (hy m)
    refine ⟨x, fun m ↦ ?_⟩
    have h := Level.mk_eq_zero_iff.2 (hx m)
    rw [map_sub, sub_eq_zero, hz] at h
    exact h
  have hT := CohomologyLimit.isLimTower_of_isSmoothDiscrete (TopRep.of σ) Y
    (fun m ↦ ofDiscreteModule_isSmoothDiscrete ℤ Q _) π t ht hπ hemb hlim
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hY : ∀ m, Subsingleton (continuousCohomology (j + 1)
      (ofDiscreteModule ℤ Q (Level p V m))) := fun m ↦
    hcd (Level p V m) (isPPrimaryTorsion_level p m) (j + 1) hi
  have key : ∀ z : continuousCohomology (j + 1) (TopRep.of σ), z = 0 := by
    intro z
    refine hT.eq_zero_of_homologyMap_eq_zero_of_surjective j (fun m ↦ ?_) z
      fun m ↦ Subsingleton.elim _ _
    have := hY 1
    have h := (levelShortExact (G := Q) hfree m).coeffMap_proj_surjective (n := j)
    exact h
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

end Tower

/-! ### The lattice of a `ℚ_p`-Banach representation -/

section Banach

variable (p : ℕ) [Fact p.Prime] {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]

/-- `W` as a `ℤ_p`-module, through `ℤ_p ⊆ ℚ_p`. -/
noncomputable abbrev padicIntModule : Module ℤ_[p] W :=
  Module.compHom W (algebraMap ℤ_[p] ℚ_[p])

attribute [local instance] padicIntModule

/-- `ℤ_p` acts on `W` through `ℚ_p`. -/
theorem padicInt_smul_def (c : ℤ_[p]) (w : W) : c • w = (c : ℚ_[p]) • w :=
  rfl

/-- The action of `ℤ_p` on `W` is continuous. -/
theorem continuousSMul_padicInt : ContinuousSMul ℤ_[p] W :=
  ⟨(continuous_smul (M := ℚ_[p]) (X := W)).comp
    (PadicInt.isOpenEmbedding_coe.continuous.prodMap continuous_id)⟩

attribute [local instance] continuousSMul_padicInt

variable [IsUltrametricDist W] {Q : Type} [Group Q] (ρ : ContRepresentation ℚ_[p] Q W)

/-- The vectors `w` whose orbit stays in the unit ball, `W°`; a `ℤ_p`-submodule as the norm is
ultrametric. -/
def lattice : Submodule ℤ_[p] W where
  carrier := {w | ∀ g, ‖ρ g w‖ ≤ 1}
  add_mem' {v w} hv hw g := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv g) (hw g))
  zero_mem' g := by simp
  smul_mem' c w hw g := by
    rw [padicInt_smul_def, map_smul, norm_smul]
    exact (mul_le_mul (PadicInt.norm_le_one c) (hw g) (norm_nonneg _) zero_le_one).trans
      (one_mul 1).le

variable {p ρ} in
/-- Membership in `W°`. -/
theorem mem_lattice {w : W} : w ∈ lattice p ρ ↔ ∀ g, ‖ρ g w‖ ≤ 1 :=
  Iff.rfl

variable {p ρ} in
/-- `W°` lies in the unit ball. -/
theorem norm_le_one_of_mem_lattice {w : W} (hw : w ∈ lattice p ρ) : ‖w‖ ≤ 1 := by
  simpa using hw 1

/-- The action of `Q` on `W°`. -/
def latticeRep : ContRepresentation ℤ_[p] Q (lattice p ρ) :=
  ContRepresentation.ofMonoidHom
    { toFun g :=
        { toFun x := ⟨ρ g (x : W), fun h ↦ by
            have := x.2 (h * g)
            rwa [map_mul] at this⟩
          map_add' x y := Subtype.ext (map_add (ρ g) (x : W) y)
          map_smul' c x := Subtype.ext (map_smul (ρ g) (c : ℚ_[p]) (x : W))
          cont := ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _ }
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp }

variable {p ρ} in
/-- `pᵐ • y` in `W°`, read in `W`. -/
theorem coe_pow_smul_lattice (m : ℕ) (y : lattice p ρ) :
    (((p ^ m) • y : lattice p ρ) : W) = ((p : ℚ_[p]) ^ m) • (y : W) := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rfl

variable {p ρ} in
/-- `pᵐW°`, read in `W`, is the image of `W°` under multiplication by `pᵐ`. -/
theorem mem_powSubgroup_lattice {m : ℕ} {x : lattice p ρ} :
    x ∈ powSubgroup p (lattice p ρ) m ↔
      (x : W) ∈ (fun w : W ↦ ((p : ℚ_[p]) ^ m) • w) '' (lattice p ρ : Set W) := by
  rw [mem_powSubgroup]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.2, (coe_pow_smul_lattice m y).symm⟩
  · rintro ⟨w, hw, hwx⟩
    exact ⟨⟨w, hw⟩, Subtype.ext ((coe_pow_smul_lattice m _).trans hwx)⟩

variable {p ρ} in
/-- The elements of `pᵐW°` have norm at most `‖p‖ᵐ`. -/
theorem norm_le_of_mem_image_lattice {m : ℕ} {w : W}
    (hw : w ∈ (fun w : W ↦ ((p : ℚ_[p]) ^ m) • w) '' (lattice p ρ : Set W)) :
    ‖w‖ ≤ ‖(p : ℚ_[p])‖ ^ m := by
  obtain ⟨y, hy, rfl⟩ := hw
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one_of_mem_lattice hy)

end Banach

attribute [local instance] padicIntModule continuousSMul_padicInt

/-- **Vanishing above the cohomological dimension for `ℚ_p`-Banach coefficients.** Let `Q` be a
compact group with `cd_p Q ≤ n` and `W` a `ℚ_p`-Banach space with ultrametric norm on which `Q`
acts continuously. Then `Hⁱ(Q, W) = 0` for `i > n`. The lattice `W°` (`lattice`) is open by the
tube lemma, so `Hⁱ(Q, W°) = 0` by `subsingleton_continuousCohomology_of_tower`, and every class
of `Hⁱ(Q, W)` is, up to a power of `p`, the image of one of `Hⁱ(Q, W°)`. -/
theorem subsingleton_continuousCohomology {Q : Type} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hcd : CohomologicalDimensionLE.{0} p Q n) {W : Type} [NormedAddCommGroup W]
    [IsUltrametricDist W] [NormedSpace ℚ_[p] W] [CompleteSpace W]
    (ρ : ContRepresentation ℚ_[p] Q W) (hρ : Continuous fun x : Q × W ↦ ρ x.1 x.2) {i : ℕ}
    (hi : n < i) : Subsingleton (continuousCohomology i (TopRep.of ρ)) := by
  set L := lattice p ρ
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : ∀ m : ℕ, (p : ℚ_[p]) ^ m ≠ 0 := fun m ↦
    pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hpow : Tendsto (fun m : ℕ ↦ ‖(p : ℚ_[p])‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1
  -- the tube lemma: `W°` is a neighbourhood of `0`
  have hnhds : (L : Set W) ∈ 𝓝 (0 : W) := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : W))
      (K := (Set.univ : Set Q)) (P := fun w g ↦ ‖ρ g w‖ < 1) fun g _ ↦ by
        have hc : Continuous fun z : W × Q ↦ ‖ρ z.2 z.1‖ := (hρ.comp continuous_swap).norm
        exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
    filter_upwards [h] with w hw g using (hw g trivial).le
  have hopenL : IsOpen (L : Set W) := AddSubgroup.isOpen_of_mem_nhds L.toAddSubgroup hnhds
  have hclosedL : IsClosed (L : Set W) := by
    have : (L : Set W) = ⋂ g, {w | ‖ρ g w‖ ≤ 1} := by
      ext w
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact mem_lattice
    rw [this]
    exact isClosed_iInter fun g ↦ isClosed_le (ρ g).continuous.norm continuous_const
  have hSopen : ∀ m, IsOpen ((fun w : W ↦ ((p : ℚ_[p]) ^ m) • w) '' (L : Set W)) := fun m ↦
    (Homeomorph.smulOfNeZero _ (hp0 m)).isOpenMap _ hopenL
  have hSclosed : ∀ m, IsClosed ((fun w : W ↦ ((p : ℚ_[p]) ^ m) • w) '' (L : Set W)) := fun m ↦
    (Homeomorph.smulOfNeZero _ (hp0 m)).isClosedMap _ hclosedL
  -- the conditions of `subsingleton_continuousCohomology_of_tower` for `W°`
  have hσ : Continuous fun x : Q × L ↦ (latticeRep p ρ).restrictScalarsInt x.1 x.2 :=
    continuous_induced_rng.2
      (hρ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hfree : ∀ (k : ℕ) (x : L), (p ^ k) • x = 0 → x = 0 := fun k x hx ↦ by
    have h := congrArg Subtype.val hx
    rw [coe_pow_smul_lattice] at h
    exact Subtype.ext ((smul_eq_zero.1 h).resolve_left (hp0 k))
  have hbasis : (𝓝 (0 : L)).HasBasis (fun _ ↦ True) fun m ↦ (powSubgroup p L m : Set L) := by
    have hmem : ∀ m, (powSubgroup p L m : Set L) ∈ 𝓝 (0 : L) := fun m ↦ by
      have : (powSubgroup p L m : Set L) =
          Subtype.val ⁻¹' ((fun w : W ↦ ((p : ℚ_[p]) ^ m) • w) '' (L : Set W)) := by
        ext x
        exact mem_powSubgroup_lattice
      rw [this]
      exact ((hSopen m).preimage continuous_subtype_val).mem_nhds ⟨0, L.zero_mem, smul_zero _⟩
    refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨m, _, hm⟩ ↦ mem_of_superset (hmem m) hm⟩⟩
    rw [nhds_subtype, Filter.mem_comap] at hU
    obtain ⟨t, ht, htU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    refine ⟨m, trivial, fun x hx ↦ htU (hball ?_)⟩
    simp only [Metric.mem_ball, ZeroMemClass.coe_zero, dist_zero_right]
    exact (norm_le_of_mem_image_lattice (mem_powSubgroup_lattice.1 hx)).trans_lt hm
  have hsep : ∀ x : L, (∀ m, x ∈ powSubgroup p L m) → x = 0 := fun x hx ↦ by
    have h : ‖(x : W)‖ ≤ 0 := ge_of_tendsto' hpow fun m ↦
      norm_le_of_mem_image_lattice (mem_powSubgroup_lattice.1 (hx m))
    exact Subtype.ext (norm_le_zero_iff.1 h)
  have hcomplete : ∀ y : ℕ → L, (∀ m, y (m + 1) - y m ∈ powSubgroup p L m) →
      ∃ x, ∀ m, x - y m ∈ powSubgroup p L m := by
    intro y hy
    have hinc : ∀ m d, y (m + d) - y m ∈ powSubgroup p L m := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, ← sub_add_sub_cancel _ (y (m + d))]
        exact add_mem (powSubgroup_antitone p L (Nat.le_add_right m d) (hy (m + d))) ih
    have hcau : CauchySeq fun m ↦ (y m : W) := by
      refine cauchySeq_of_le_geometric ‖(p : ℚ_[p])‖ 1 hp1 fun m ↦ ?_
      rw [one_mul, dist_comm, dist_eq_norm]
      exact norm_le_of_mem_image_lattice (mem_powSubgroup_lattice.1 (hy m))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
    have hxL : x ∈ L := hclosedL.mem_of_tendsto hx (Eventually.of_forall fun m ↦ (y m).2)
    refine ⟨⟨x, hxL⟩, fun m ↦ mem_powSubgroup_lattice.2 ?_⟩
    refine (hSclosed m).mem_of_tendsto (hx.sub_const (y m : W)) ?_
    refine eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact mem_powSubgroup_lattice.1 (hinc m d)
  have hL := subsingleton_continuousCohomology_of_tower p hcd (latticeRep p ρ).restrictScalarsInt
    hσ hfree hbasis hsep hcomplete hi
  -- from `W°` to `W`
  let X : TopRep.{0} ℤ_[p] Q := TopRep.of (latticeRep p ρ)
  have hL' : Subsingleton (continuousCohomology i (TopRep.restrictScalarsInt.obj X)) := hL
  have hX : Subsingleton (continuousCohomology i X) :=
    (ContCohomology.restrictScalarsIntEquiv X i).symm.injective.subsingleton
  let f : X →SL[algebraMap ℤ_[p] ℚ_[p]] TopRep.of ρ :=
    { toFun := Subtype.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_subtype_val }
  have hfe : IsOpenEmbedding f := hopenL.isOpenEmbedding_subtypeVal
  have hspan : ∀ y : W, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f := fun y ↦ by
    have ht : Tendsto (fun a : ℕ ↦ (p : ℚ_[p]) ^ a • y) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1).smul_const y
    obtain ⟨a, ha⟩ := (ht.eventually hnhds).exists
    exact ⟨a, ⟨_, ha⟩, rfl⟩
  refine ⟨fun z z' ↦ ?_⟩
  suffices h : ∀ z : continuousCohomology i (TopRep.of ρ), z = 0 by rw [h z, h z']
  intro z
  obtain ⟨a, b, hab⟩ :=
    exists_pow_smul_eq_cohomologySpecialization f (fun _ _ ↦ rfl) hfe hspan i z
  rw [Subsingleton.elim b 0, map_zero] at hab
  exact (smul_eq_zero.1 hab).resolve_left (hp0 a)

end SectionConjecture.Standard.BanachVanishing
