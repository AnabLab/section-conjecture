import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.NormSubgroup
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.ArtinMap
import SectionConjecture.Standard.IdeleClassFormation.QuotientLayer
import Mathlib.Topology.Instances.ZMod

/-!
# Norms detected by finite characters

Suppose every character of U with values in ℤ/n kills W. On the abelianization
of every finer quotient U/V, the Artin symbol of a norm from U/W is then an
n-fold multiple. Surjectivity of the Artin map lifts this multiple to the ground
level, leaving a norm from the finer layer.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open TauCeti TauCeti.ClassFieldTheory

variable {n : ℕ} [NeZero n]

private theorem exists_nsmul_of_characters {A : Type} [AddCommGroup A] (x : A)
    (hx : ∀ χ : A →+ ZMod n, χ x = 0) : ∃ y : A, n • y = x := by
  let N := (n • AddMonoidHom.id A).range
  let π := QuotientAddGroup.mk' N
  suffices π x = 0 from (QuotientAddGroup.eq_zero_iff (N := N) x).mp this
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  let e := AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective n)
  have h (a : A) : χ (π a) ∈ (ZMod.toRatAddCircle n).range := by
    rw [ZMod.toRatAddCircle_range, AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ← map_nsmul]
    have hz : π (n • a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, by simp⟩
    rw [hz, map_zero]
  let f := (χ.comp π).codRestrict _ h
  have hχ : f x = 0 := e.symm.injective ((hx (e.symm.toAddMonoidHom.comp f)).trans
    (map_zero e.symm).symm)
  exact congrArg Subtype.val hχ

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (q : G →ₜ* H) (hq : Function.Surjective q) (U : Subgroup H) (hU : IsOpen (U : Set H))
  (W V : OpenNormalSubgroup U)

local notation "D" => layer q U hU W
local notation "R" => layer q U hU V
local notation "Z" => Multiplicative (ZMod n)

omit [IsTopologicalGroup H] in
private theorem refineLayer (h : V ≤ W) : LayerRefinement (D) (R) where
  same_ground := rfl
  top_le := by
    rintro g ⟨u, hu, he⟩
    exact ⟨u, h hu, he⟩

omit [NeZero n] in
include hq in
private theorem character_factors (h : V ≤ W)
    (hW : ∀ χ : U →ₜ* Z, W.toSubgroup ≤ χ.toMonoidHom.ker)
    (χ : Additive (Abelianization (R).Gal) →+ ZMod n) :
    ∃ ψ : Additive (Abelianization (D).Gal) →+ ZMod n,
      ∀ a, ψ ((refineLayer q U hU W V h).quotientHom a) = χ a := by
  let e := galEquiv q U hU V hq
  let f : (R).Gal →* Z := χ.toMultiplicative.comp Abelianization.of
  let φ := (f.comp e.symm.toMonoidHom).comp (QuotientGroup.mk' V.toSubgroup)
  have hc : Continuous φ := by
    have : DiscreteTopology (U ⧸ V.toSubgroup) :=
      QuotientGroup.discreteTopology V.toOpenSubgroup.isOpen
    exact (continuous_of_discreteTopology (f := f.comp e.symm.toMonoidHom)).comp
      QuotientGroup.continuous_mk
  let φ' := QuotientGroup.lift W.toSubgroup φ (hW ⟨φ, hc⟩)
  let f' := φ'.comp (galEquiv q U hU W hq).toMonoidHom
  refine ⟨(Abelianization.lift f').toAdditive, ?_⟩
  intro a
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  induction a using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    change Additive.ofMul (f (e.symm (e (QuotientGroup.mk g)))) =
      Additive.ofMul (f (QuotientGroup.mk g))
    rw [e.symm_apply_apply]

include hq in
/-- A norm at W is an n-fold multiple modulo norms from any finer layer V,
provided W kills all characters with values in ℤ/n. -/
theorem exists_nsmul_sub_mem_normSubgroup (h : V ≤ W)
    (hW : ∀ χ : U →ₜ* Z, W.toSubgroup ≤ χ.toMonoidHom.ker)
    {F : Formation G} (cf : ClassFormation F) (a : F.level (ground q U hU))
    (ha : a ∈ (D).normSubgroup F) :
    ∃ b : F.level (ground q U hU), a - n • b ∈ (R).normSubgroup F := by
  have hz : (refineLayer q U hU W V h).quotientHom (cf.arithmeticArtinMap (R) a) = 0 := by
    have h₀ := (cf.arithmeticArtinMap_eq_zero_iff (D) a).mpr ha
    exact (cf.arithmeticArtinMap_quotient (refineLayer q U hU W V h) a).symm.trans h₀
  have hx (χ : Additive (Abelianization (R).Gal) →+ ZMod n) :
      χ (cf.arithmeticArtinMap (R) a) = 0 := by
    obtain ⟨ψ, hψ⟩ := character_factors q hq U hU W V h hW χ
    rw [← hψ, hz, map_zero]
  obtain ⟨y, hy⟩ := exists_nsmul_of_characters _ hx
  obtain ⟨b, rfl⟩ := cf.surjective_arithmeticArtinMap (R) y
  refine ⟨b, (cf.arithmeticArtinMap_eq_zero_iff (R) _).mp ?_⟩
  exact (map_sub (cf.arithmeticArtinMap (R)) a (n • b)).trans <|
    sub_eq_zero.mpr (hy.symm.trans (map_nsmul (cf.arithmeticArtinMap (R)) n b).symm)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
private theorem exists_smaller [CompactSpace H] (ho : IsOpenMap q)
    (M : OpenSubgroup G) (hM : q.toMonoidHom.ker ≤ M.toSubgroup) (hc : CompactSpace U) :
    ∃ V : OpenNormalSubgroup U, V ≤ W ∧
      ∀ g : G, q g ∈ V.toSubgroup.map U.subtype → g ∈ M := by
  let P : OpenSubgroup U := ⟨(M.toSubgroup.map q.toMonoidHom).comap U.subtype,
    (ho _ M.isOpen).preimage continuous_subtype_val⟩
  have : Finite (U ⧸ P.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ P.isOpen
  have : P.toSubgroup.FiniteIndex := P.finiteIndex_of_finite_quotient
  let T : OpenNormalSubgroup U :=
    { toSubgroup := P.toSubgroup.normalCore
      isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (P.normalCore_isClosed P.isClosed) }
  refine ⟨T ⊓ W, inf_le_right, ?_⟩
  rintro g ⟨u, hu, he⟩
  have hg : q g ∈ M.toSubgroup.map q.toMonoidHom :=
    (show u.val = q g from he) ▸ (show u.val ∈ M.toSubgroup.map q.toMonoidHom from
      P.toSubgroup.normalCore_le hu.1)
  exact (show (M.toSubgroup.map q.toMonoidHom).comap q.toMonoidHom ≤ M.toSubgroup from
    (Subgroup.comap_map_eq_self hM).le) hg

include hq in
/-- Norms from W are multiples modulo the norm from any open subgroup M
between the kernel of q and the preimage of U. -/
theorem exists_nsmul_sub_mem_range_levelNorm [CompactSpace H] (ho : IsOpenMap q)
    (hW : ∀ χ : U →ₜ* Z, W.toSubgroup ≤ χ.toMonoidHom.ker)
    {F : Formation G} (cf : ClassFormation F) (a : F.level (ground q U hU))
    (ha : a ∈ (D).normSubgroup F)
    (M : OpenSubgroup G) (hM : q.toMonoidHom.ker ≤ M.toSubgroup) (hMU : M ≤ ground q U hU) :
    ∃ b : F.level (ground q U hU), a - n • b ∈ (F.levelNorm hMU).range := by
  have hc : CompactSpace U := isCompact_iff_compactSpace.mp
    ((U.isClosed_of_isOpen hU).isCompact)
  obtain ⟨V, hv, he⟩ := exists_smaller q U W ho M hM hc
  obtain ⟨b, hb⟩ := exists_nsmul_sub_mem_normSubgroup q hq U hU W V hv hW cf a ha
  exact ⟨b, (layer q U hU V).normSubgroup_le_range_levelNorm F (fun {g} hg ↦ he g hg) hMU hb⟩

end SectionConjecture.Standard.QuotientLayer
