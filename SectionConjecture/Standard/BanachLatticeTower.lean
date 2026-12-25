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

theorem mem_powSubgroup {m : ℕ} {x : V} :
    x ∈ powSubgroup p V m ↔ ∃ y : V, (p ^ m) • y = x :=
  AddMonoidHom.mem_range

variable (p V) in
theorem powSubgroup_antitone : Antitone (powSubgroup p V) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_powSubgroup.1 hx
    exact mem_powSubgroup.2 ⟨p • y, by rw [smul_smul, ← pow_succ]⟩

theorem smul_mem_powSubgroup {G : Type*} [Monoid G] [DistribMulAction G V] (g : G) {m : ℕ}
    {x : V} (hx : x ∈ powSubgroup p V m) : g • x ∈ powSubgroup p V m := by
  obtain ⟨y, rfl⟩ := mem_powSubgroup.1 hx
  exact mem_powSubgroup.2 ⟨g • y, (map_nsmul (DistribSMul.toAddMonoidHom V g) _ y).symm⟩

variable (p V) in
/-- The level `V / pᵐV`, with the discrete topology. -/
def Level (m : ℕ) : Type := V ⧸ powSubgroup p V m

instance (m : ℕ) : AddCommGroup (Level p V m) :=
  inferInstanceAs (AddCommGroup (V ⧸ powSubgroup p V m))

instance (m : ℕ) : TopologicalSpace (Level p V m) := ⊥

instance (m : ℕ) : DiscreteTopology (Level p V m) := ⟨rfl⟩

instance {G : Type*} [Monoid G] [DistribMulAction G V] (m : ℕ) :
    DistribMulAction G (Level p V m) :=
  (powSubgroup p V m).quotientDistribMulAction fun g _ hx ↦ smul_mem_powSubgroup g hx

variable (p V) in
/-- The projection `V → V / pᵐV`. -/
def Level.mk (m : ℕ) : V →+ Level p V m :=
  QuotientAddGroup.mk' (powSubgroup p V m)

theorem Level.mk_surjective (m : ℕ) : Function.Surjective (Level.mk p V m) :=
  QuotientAddGroup.mk'_surjective _

theorem Level.mk_eq_zero_iff {m : ℕ} {x : V} : Level.mk p V m x = 0 ↔ x ∈ powSubgroup p V m :=
  QuotientAddGroup.eq_zero_iff x

theorem Level.smul_mk {G : Type*} [Monoid G] [DistribMulAction G V] (g : G) (m : ℕ) (x : V) :
    g • Level.mk p V m x = Level.mk p V m (g • x) :=
  rfl

variable (p V) in
/-- The transition map `V / pᵐ⁺¹V → V / pᵐV`. -/
def Level.trans (m : ℕ) : Level p V (m + 1) →+ Level p V m :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id V) (powSubgroup_antitone p V (Nat.le_succ m))

theorem Level.trans_mk (m : ℕ) (x : V) :
    Level.trans p V m (Level.mk p V (m + 1) x) = Level.mk p V m x :=
  rfl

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

theorem Level.mulPow_mk (m : ℕ) (x : V) :
    Level.mulPow p V m (Level.mk p V 1 x) = Level.mk p V (m + 1) ((p ^ m) • x) :=
  rfl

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

theorem padicInt_smul_def (c : ℤ_[p]) (w : W) : c • w = (c : ℚ_[p]) • w :=
  rfl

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
theorem mem_lattice {w : W} : w ∈ lattice p ρ ↔ ∀ g, ‖ρ g w‖ ≤ 1 :=
  Iff.rfl

variable {p ρ} in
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

theorem coe_latticeRep_apply (g : Q) (x : lattice p ρ) : (latticeRep p ρ g x : W) = ρ g x :=
  rfl

end Banach

end SectionConjecture.Standard.BanachVanishing
