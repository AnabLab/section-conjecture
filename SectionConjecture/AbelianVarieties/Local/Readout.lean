import SectionConjecture.AbelianVarieties.Local.Auxiliary
import SectionConjecture.AbelianVarieties.Logarithm
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Reading affine functions near a point of the group

An algebraic map from an affine scheme whose value at one local point
is zero can be read on the chosen origin chart on a principal open.
Powers of one denominator suffice for all regular functions.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {I : Type} {u : Ultrafilter I}

variable {G : AbVar k}

/-- Coordinates defined on one principal open, with arbitrary filler
values outside it. -/
structure Readout (O : OriginChart G) (F : spec k R ⟶ G.sch) (a : R →ₐ[k] L) where
  den : R
  nonzero : a den ≠ 0
  get : (R →ₐ[k] L) → (O.R →ₐ[k] L)
  point : ∀ x, x den ≠ 0 → Additive.toMul (O.toChart.point (get x)) = specMap x ≫ F
  repr : ∀ t : O.R, ∃ s : R, ∃ n : ℕ, ∀ x, x den ≠ 0 → get x t = x s / (x den) ^ n

def away (x : R →ₐ[k] L) (r : R) (h : x r ≠ 0) : Localization.Away r →ₐ[k] L where
  toRingHom := IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr h : IsUnit (x.toRingHom r))
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k R (Localization.Away r)]
    exact (IsLocalization.Away.lift_eq r (isUnit_iff_ne_zero.mpr h : IsUnit (x.toRingHom r))
      (algebraMap k R c)).trans (x.commutes c)

lemma away_apply (x : R →ₐ[k] L) (r : R) (h : x r ≠ 0) (s : R) :
    away x r h (algebraMap R (Localization.Away r) s) = x s :=
  IsLocalization.Away.lift_eq r (isUnit_iff_ne_zero.mpr h : IsUnit (x.toRingHom r)) s

theorem readout (O : OriginChart G) (F : spec k R ⟶ G.sch) (a : R →ₐ[k] L)
    (ha : specMap a ≫ F = Additive.toMul (0 : G.Point L)) : Nonempty (Readout O F a) := by
  classical
  let j := O.inclusion
  have he : specMap a ≫ F = specMap (O.atZero L) ≫ j :=
    ha.trans (congrArg Additive.toMul (O.point_atZero (L := L))).symm
  have hm : F.left (support a) ∈ Set.range j.left := by
    rw [← spec_support]
    exact ⟨_, congrArg (fun f : spec k L ⟶ G.sch => f.left (default : PrimeSpectrum L)) he.symm⟩
  have ho : F.left ⁻¹' Set.range j.left ∈ 𝓝 (support a) :=
    ((IsOpenImmersion.isOpen_range j.left).preimage F.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hs⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  have hn : a r ≠ 0 := (mem_basicOpen _ _).mp hr
  let R' := Localization.Away r
  let i := IsScalarTower.toAlgHom k R R'
  have hsub : Set.range (specMap i ≫ F).left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    apply hs
    change PrimeSpectrum.comap (algebraMap R R') x ∈ (basicOpen r : Set (PrimeSpectrum R))
    rw [← localization_away_comap_range R' r]
    exact Set.mem_range_self _
  obtain ⟨g, hg⟩ := SAV.lift_spec_patch j (specMap i ≫ F) hsub
  let get (x : R →ₐ[k] L) :=
    if h : x r ≠ 0 then (away x r h).comp g else O.atZero L
  refine ⟨⟨r, hn, get, ?_, ?_⟩⟩
  · intro x hx
    have hi : (away x r hx).comp i = x := by ext t; exact away_apply x r hx t
    change specMap (get x) ≫ j = _
    rw [show get x = _ from dite_eq_left hx, SAV.specMap_comp, Category.assoc, hg,
      ← Category.assoc, ← SAV.specMap_comp, hi]
  · intro t
    obtain ⟨n, s, h⟩ := IsLocalization.Away.surj r (g t)
    refine ⟨s, n, ?_⟩
    intro x hx
    have hm := congrArg (away x r hx) h
    rw [map_mul, map_pow, away_apply, away_apply] at hm
    rw [show get x = _ from dite_eq_left hx, AlgHom.comp_apply]
    exact (eq_div_iff (pow_ne_zero _ hx)).mpr hm

theorem Readout.tendsto {O : OriginChart G} {F : spec k R ⟶ G.sch} {a : R →ₐ[k] L}
    (c : Readout O F a) {l : Filter I} {x : I → R →ₐ[k] L}
    (h : ∀ r, Tendsto (fun i => x i r) l (𝓝 (a r))) (t : O.R) :
    Tendsto (fun i => c.get (x i) t) l (𝓝 (c.get a t)) := by
  obtain ⟨s, n, he⟩ := c.repr t
  rw [he a c.nonzero]
  refine ((h s).div ((h c.den).pow n) (pow_ne_zero _ c.nonzero)).congr' ?_
  filter_upwards [(h c.den).eventually (eventually_ne_nhds c.nonzero)] with i hi
  exact (he _ hi).symm

end
end SectionConjecture.AV.Local
