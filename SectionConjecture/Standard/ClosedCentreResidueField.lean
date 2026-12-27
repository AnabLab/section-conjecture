import SectionConjecture.Foundations.GaussValuation
import SectionConjecture.Foundations.RankOneValuation
import SectionConjecture.Standard.NodeResidueField
import SectionConjecture.Standard.UnramifiedSubring
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Residue fields of valuations centred at a closed point of a semistable curve

Let `O` be a discrete valuation ring of `K`, and `v` a discrete valuation ring over `O` of a field
`M`. Let `B₀ → v` be a chart of a curve over `O` with function field `M`, such that the centre of
`v` is a closed point of the special fibre, and suppose that the points of the geometric special
fibre are smooth points or nodes. Then the residue field of `v` embeds in a rational function field
over an algebraic extension of the residue field of `O` (`exists_mem_closure_of_chart`).

Extend `v` to a valuation ring `V` of an algebraic closure `Ω` of `M`. Let `R ⊆ V` be an unramified
extension of `O` with algebraically closed residue field (`UnramifiedSubring.exists_subring`). Then
apply `NodeApproximation.exists_forall_div_mem_lift` to `R ⊗ B₀ → V`.
-/

noncomputable section

namespace SectionConjecture.ClosedCentre

open IsLocalRing Polynomial FundamentalInequality LineResidue

/-- A valuation ring extends to every extension field. -/
theorem exists_comap_eq {M Ω : Type*} [Field M] [Field Ω] [Algebra M Ω] (v : ValuationSubring M) :
    ∃ V : ValuationSubring Ω, V.comap (algebraMap M Ω) = v := by
  obtain ⟨V, hV⟩ := (v.toLocalSubring.map (algebraMap M Ω)).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have hmem (x : M) (hx : x ∈ v) : algebraMap M Ω x ∈ V := hle ⟨x, hx, rfl⟩
  refine ⟨V, le_antisymm (fun x hx => ?_) hmem⟩
  by_contra hxv
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxv v.zero_mem
  have hinv := (v.mem_or_inv_mem x).resolve_left hxv
  let y : (v.toLocalSubring.map (algebraMap M Ω)).toSubring :=
    ⟨algebraMap M Ω x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine .of_mul_eq_one ⟨algebraMap M Ω x, hx⟩ (Subtype.ext ?_)
    change algebraMap M Ω x⁻¹ * algebraMap M Ω x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨_, z, hz, rfl⟩, hyz⟩ := (hloc.map_nonunit y hy).exists_right_inv
  have h1 : algebraMap M Ω (x⁻¹ * z) = algebraMap M Ω 1 := by
    rw [map_mul, map_one]
    exact congrArg Subtype.val hyz
  have h2 := (algebraMap M Ω).injective h1
  exact hxv ((inv_mul_eq_one₀ hx0).mp h2 ▸ hz)

/-- The residue field of a valuation ring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (V : ValuationSubring Ω) :
    IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hP, hdeg, hPm⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective (residue V) residue_surjective p) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P
    (degree_ne_of_natDegree_ne (hdeg ▸ hirr.natDegree_pos.ne'))
  have hint : IsIntegral V x := ⟨P, hPm, by rwa [← aeval_def]⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hy : P.eval y = 0 := by
    rw [aeval_algebraMap_apply, ← map_zero (algebraMap V Ω)] at hx
    exact Subtype.val_injective hx
  exact ⟨residue V y, by rw [← hP, eval_map, eval₂_hom, hy, map_zero]⟩

section Base

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {O : ValuationSubring K}
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap K Ω) = O)

/-- An element of `V` algebraic over `K` has a residue algebraic over the residue field of `O`. -/
theorem isAlgebraic_residue {x : Ω} (hx : x ∈ V) (h : IsAlgebraic K x) :
    letI := residueAlgebra hV
    IsAlgebraic (ResidueField O) (residue V ⟨x, hx⟩) := by
  let := residueAlgebra hV
  let : Algebra O Ω := ((algebraMap K Ω).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K Ω := .of_algebraMap_eq' rfl
  by_contra ht
  exact GaussValuation.transcendental_of_transcendental_residue hV hx ht h

/-- A monic polynomial over the residue field of `O` that vanishes at a residue lifts to a monic
polynomial over `O` with a value in the maximal ideal. -/
theorem exists_monic_lift {x : Ω} (hx : x ∈ V)
    (h : letI := residueAlgebra hV; IsAlgebraic (ResidueField O) (residue V ⟨x, hx⟩)) :
    ∃ p : O[X], p.Monic ∧
      V.valuation (p.eval₂ ((algebraMap K Ω).comp (algebraMap O K)) x) < 1 := by
  let := residueAlgebra hV
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective (residue O) residue_surjective (minpoly (ResidueField O) (residue V ⟨x, hx⟩)))
    (minpoly.monic h.isIntegral)
  refine ⟨p, hpm, ?_⟩
  have h1 : residue V (p.eval₂ (toMap hV) ⟨x, hx⟩) = 0 := by
    have h2 := minpoly.aeval (ResidueField O) (residue V ⟨x, hx⟩)
    rw [← hp, aeval_def, eval₂_map] at h2
    rw [hom_eval₂]
    convert h2 using 2
    exact RingHom.ext fun o => (residueAlgebra_algebraMap_residue hV o).symm
  have h3 : (p.eval₂ (toMap hV) ⟨x, hx⟩ : V) =
      p.eval₂ ((algebraMap K Ω).comp (algebraMap O K)) x := by
    change V.subtype _ = _
    rw [hom_eval₂]
    rfl
  rw [← h3]
  exact (V.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp h1)

end Base

/-- An algebraic extension of a discrete valuation ring has rank one. -/
theorem exists_pow_valuation_le {M Ω : Type*} [Field M] [Field Ω] [Algebra M Ω]
    [Algebra.IsAlgebraic M Ω] {v : ValuationSubring M} [IsDiscreteValuationRing v]
    {V : ValuationSubring Ω} (hV : V.comap (algebraMap M Ω) = v) {z g : Ω}
    (hz : V.valuation z < 1) (hg : g ≠ 0) : ∃ n : ℕ, V.valuation z ^ n ≤ V.valuation g := by
  have hle (x : M) : V.valuation (algebraMap M Ω x) ≤ 1 ↔ x ∈ v := by
    rw [V.valuation_le_one_iff, ← hV]
    rfl
  -- values are torsion over those of `M`
  have htor (y : Ω) (hy : y ≠ 0) : ∃ e : ℕ, e ≠ 0 ∧ ∃ c : M, c ≠ 0 ∧
      V.valuation y ^ e = V.valuation (algebraMap M Ω c) := by
    obtain ⟨p, hp, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M) y
    obtain ⟨i, j, hij, hi, hj, h⟩ := exists_valuation_coeff_eq_mul_pow V.valuation
      (q := p.map (algebraMap M Ω)) (by simpa using hp) hy (by rwa [eval_map, ← aeval_def])
    rw [coeff_map] at hi hj h
    rw [coeff_map] at h
    have hi' : p.coeff i ≠ 0 := by simpa using hi
    have hj' : p.coeff j ≠ 0 := by simpa using hj
    refine ⟨j - i, by omega, p.coeff i / p.coeff j, div_ne_zero hi' hj', ?_⟩
    rw [map_div₀, map_div₀, h, mul_div_cancel_left₀]
    exact (Valuation.ne_zero_iff _).mpr hj
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, by simp⟩
  obtain ⟨e, he, c, hc, hzc⟩ := htor z hz0
  obtain ⟨e', he', d, hd, hgd⟩ := htor g hg
  rcases le_total 1 (V.valuation g) with hg1 | hg1
  · exact ⟨0, by simpa using hg1⟩
  have hdv : d ∈ v := (hle d).mp (hgd ▸ pow_le_one₀ zero_le hg1)
  have hc1 : V.valuation (algebraMap M Ω c) < 1 := hzc ▸ pow_lt_one₀ zero_le hz he
  have hcv : c ∈ v := (hle c).mp hc1.le
  have hcm : (⟨c, hcv⟩ : v) ∈ maximalIdeal v := by
    intro hu
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    have h1 : V.valuation (algebraMap M Ω c) * V.valuation (algebraMap M Ω u) = 1 := by
      have h2 : c * (u : M) = 1 := congrArg Subtype.val hu
      rw [← map_mul, ← map_mul, h2, map_one, map_one]
    exact absurd h1 (mul_lt_one_of_lt_of_le hc1 ((hle _).mpr u.2)).ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {(⟨d, hdv⟩ : v)}) (by simpa using fun h => hd (congrArg Subtype.val h)) hϖ
  have hdvd : (⟨d, hdv⟩ : v) ∣ ⟨c, hcv⟩ ^ n := by
    rw [← Ideal.mem_span_singleton, hn, Ideal.mem_span_singleton]
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hcm
    exact pow_dvd_pow_of_dvd hcm n
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨e * n, ?_⟩
  have h1 : c ^ n = d * u := congrArg Subtype.val hu
  rw [pow_mul, hzc, ← map_pow, ← map_pow, h1, map_mul, map_mul, ← hgd]
  calc V.valuation g ^ e' * V.valuation (algebraMap M Ω u) ≤ V.valuation g ^ e' * 1 :=
        mul_le_mul_right ((hle _).mpr u.2) _
    _ ≤ V.valuation g := by
        rw [mul_one]
        exact pow_le_of_le_one zero_le hg1 he'

open TensorProduct in
/-- **The residue field of a valuation centred at a closed point of a semistable curve.** -/
theorem exists_mem_closure_of_chart {K M : Type} [Field K] [Field M] [Algebra K M]
    {O : ValuationSubring K} [IsDiscreteValuationRing O] {v : ValuationSubring M}
    [IsDiscreteValuationRing v] (hv : v.comap (algebraMap K M) = O) {B₀ : Type} [CommRing B₀]
    [Algebra O B₀] [Algebra.FiniteType O B₀] (a : B₀ →+* v)
    (ha : a.comp (algebraMap O B₀) = toMap hv)
    (hfrac : ∀ x : M, ∃ f g, a g ≠ 0 ∧ x = (a f : M) / a g)
    (halg : letI := residueAlgebra hv; ∀ b, IsAlgebraic (ResidueField O) (residue v (a b)))
    (hnode : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra O κ],
      RingHom.ker (algebraMap O κ) = maximalIdeal O → ∀ 𝔫 : Ideal (κ ⊗[O] B₀), 𝔫.IsMaximal →
      (∀ b, ∃ c : κ, b - algebraMap κ (κ ⊗[O] B₀) c ∈ 𝔫) → ∀ N : ℕ,
      ∃ s ∈ 𝔫, ∃ t ∈ 𝔫, 𝔫 ≤ Ideal.span {s, t} ⊔ 𝔫 ^ N ∧ s * t ∈ 𝔫 ^ N)
    {T : Set (ResidueField v)} (hT : T.Finite) {h₀ : ResidueField v} (h₀T : h₀ ∈ T)
    (hh₀ : letI := residueAlgebra hv; Transcendental (ResidueField O) h₀) :
    letI := residueAlgebra hv
    ∃ (Λ : Type) (_ : Field Λ) (j : ResidueField v →+* Λ) (S : Subfield Λ) (ζ : Λ),
      (∀ x ∈ S, ∃ p : (ResidueField O)[X], p ≠ 0 ∧
        p.eval₂ (j.comp (algebraMap (ResidueField O) (ResidueField v))) x = 0) ∧
      ∀ t ∈ T, j t ∈ Subfield.closure (S ∪ {ζ}) := by
  let := residueAlgebra hv
  let Ω := AlgebraicClosure M
  obtain ⟨V, hVv⟩ := exists_comap_eq (Ω := Ω) v
  have hVO : V.comap (algebraMap K Ω) = O := by
    rw [← hv, ← hVv, ValuationSubring.comap_comap, IsScalarTower.algebraMap_eq K M Ω]
  let j : ResidueField v →+* ResidueField V := letI := residueAlgebra hVv; algebraMap _ _
  have hj (x : v) : j (residue v x) = residue V (toMap hVv x) :=
    residueAlgebra_algebraMap_residue hVv x
  let algV := residueAlgebra hVO
  have hjk : j.comp (algebraMap (ResidueField O) (ResidueField v)) =
      algebraMap (ResidueField O) (ResidueField V) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨o, rfl⟩ := residue_surjective x
    rw [RingHom.comp_apply, residueAlgebra_algebraMap_residue hv, hj,
      residueAlgebra_algebraMap_residue hVO]
    exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply K M Ω o).symm)
  have := isAlgClosed_residueField V
  -- the constants
  let κ := algebraicClosure (ResidueField O) (ResidueField V)
  have hκ : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField O)
  let : Algebra O κ := ((algebraMap (ResidueField O) κ).comp (residue O)).toAlgebra
  have hker : RingHom.ker (algebraMap O κ) = maximalIdeal O := by
    rw [← ker_residue]
    ext x
    exact map_eq_zero (algebraMap (ResidueField O) κ)
  let ε : κ →+* ResidueField V := algebraMap κ (ResidueField V)
  have hε (x : ResidueField V) : x ∈ ε.fieldRange ↔ IsAlgebraic (ResidueField O) x := by
    rw [← mem_algebraicClosure_iff]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  let C := algebraicClosure K Ω
  have hC : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  have hCmem (x : Ω) : x ∈ C ↔ IsAlgebraic K x := mem_algebraicClosure_iff
  let g₀ : O →+* Ω := (algebraMap K Ω).comp (algebraMap O K)
  -- the unramified extension
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hg₀V (o : O) : g₀ o ∈ V := (toMap hVO o).2
  have hg₀lt (o : O) (h : V.valuation (g₀ o) < 1) : o ∈ maximalIdeal O := by
    have h1 : toMap hVO o ∈ maximalIdeal V := (V.valuation_lt_one_iff _).mpr h
    have := isLocalHom_toMap hVO
    exact fun hu => h1 (hu.map (toMap hVO))
  obtain ⟨R, hR₀, hRE, hRπ, hRres⟩ := UnramifiedSubring.exists_subring (V := V) g₀.range
    (C.toSubfield.toSubring ⊓ V.toSubring) inf_le_right (by
      rintro _ ⟨o, rfl⟩
      exact ⟨(hCmem _).mpr (isAlgebraic_algebraMap (o : K)), hg₀V o⟩) (by
      rintro x ⟨p, hp, hpx⟩
      constructor
      · have h1 : IsIntegral C x := by
          refine ⟨p.map (Subring.inclusion inf_le_left), hp.map _, ?_⟩
          rwa [eval₂_map]
        exact (hCmem x).mpr (h1.isAlgebraic.restrictScalars K)
      · have h1 : IsIntegral V x := by
          refine ⟨p.map (Subring.inclusion inf_le_right), hp.map _, ?_⟩
          rwa [eval₂_map]
        obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
        exact hy ▸ y.2) (by
      rintro u ⟨h1, h2⟩ hu
      exact ⟨C.inv_mem h1, (V.valuation_le_one_iff _).mp (by simp [hu])⟩) (g₀ ϖ) (by
      rintro _ ⟨o, rfl⟩ ho
      have h1 := hg₀lt o ho
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
      obtain ⟨o', rfl⟩ := h1
      exact ⟨g₀ o', ⟨o', rfl⟩, map_mul _ _ _⟩) (by
      rintro e ⟨h1, h2⟩
      obtain ⟨p, hp, hpe⟩ := exists_monic_lift hVO h2
        (isAlgebraic_residue hVO h2 ((hCmem e).mp h1))
      refine ⟨p.map g₀.rangeRestrict, hp.map _, ?_⟩
      rwa [aeval_def, eval₂_map])
  have hRV (x : R) : (x : Ω) ∈ V := (hRE x.2).2
  let r : R →+* V := Subring.inclusion fun x hx => (hRE hx).2
  let : Algebra O R := (g₀.codRestrict R fun o => hR₀ ⟨o, rfl⟩).toAlgebra
  let ρ : R →ₐ[O] κ :=
    { ((residue V).comp r).codRestrict κ.toSubfield.toSubring fun x =>
        mem_algebraicClosure_iff.mpr
          (isAlgebraic_residue hVO (hRV x) ((hCmem _).mp (hRE x.2).1)) with
      commutes' := fun o => Subtype.ext (residueAlgebra_algebraMap_residue hVO o).symm }
  have hρr (x : R) : residue V (r x) = ε (ρ x) := rfl
  let π : R := algebraMap O R ϖ
  have hϖ0 : g₀ ϖ ≠ 0 := by
    intro h
    exact hϖ.ne_zero (Subtype.ext (by simpa [g₀] using h))
  have hrker (x : R) : ρ x = 0 ↔ V.valuation (x : Ω) < 1 := by
    have h1 : ρ x = 0 ↔ residue V (r x) = 0 := by
      rw [hρr]
      exact (map_eq_zero ε).symm
    rw [h1, residue_eq_zero_iff]
    exact V.valuation_lt_one_iff _
  have hϖlt : V.valuation (g₀ ϖ) < 1 := by
    have := (hrker π).mp (by
      rw [ρ.commutes, ← RingHom.mem_ker, hker]
      exact hϖ.not_isUnit)
    exact this
  have hπ : RingHom.ker ρ = Ideal.span {π} := by
    ext x
    rw [RingHom.mem_ker, hrker, Ideal.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨y, hy, hxy⟩ := hRπ x x.2 h
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
    · rintro ⟨y, rfl⟩
      change V.valuation (g₀ ϖ * y) < 1
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le hϖlt ((V.valuation_le_one_iff _).mpr (hRV y))
  have hρ : Function.Surjective ρ := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨x', hx'⟩, rfl⟩ := residue_surjective x
    obtain ⟨p, hp, hpx⟩ := exists_monic_lift hVO hx' (mem_algebraicClosure_iff.mp hx)
    let : Algebra O Ω := g₀.toAlgebra
    obtain ⟨b, hb, hxb⟩ := UnramifiedSubring.exists_root_sub_lt (V := V) (e := x') hp hpx
    have hbV : b ∈ V := by
      have hbint : IsIntegral V b := by
        refine ⟨p.map (toMap hVO), hp.map _, ?_⟩
        rw [eval₂_map]
        exact hb
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hbint
      exact hy ▸ y.2
    have hbC : b ∈ C := by
      refine (hCmem b).mpr ⟨p.map (algebraMap O K), (hp.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map]
      exact hb
    obtain ⟨y, hyR, hy⟩ := hRres b ⟨hbC, hbV⟩
    refine ⟨⟨y, hyR⟩, Subtype.ext ?_⟩
    change residue V ⟨y, _⟩ = residue V ⟨x', hx'⟩
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine (V.valuation_lt_one_iff _).mpr ?_
    change V.valuation (x' - y) < 1
    rw [← sub_add_sub_cancel _ b]
    exact Valuation.map_add_lt _ hxb hy
  -- write the residues in `T` as quotients
  have := hT.to_subtype
  let ι' := T
  have hex (t : ι') : ∃ f g, a g ≠ 0 ∧ ∃ x : v, residue v x = t ∧ (x : M) = (a f : M) / a g := by
    obtain ⟨x, hx⟩ := residue_surjective (t : ResidueField v)
    obtain ⟨f, g, hg, hfg⟩ := hfrac x
    exact ⟨f, g, hg, x, hx, hfg⟩
  choose f g hg x hx hxfg using hex
  let a' : B₀ →+* V := (toMap hVv).comp a
  have ha' (b : B₀) : (a' b : Ω) = algebraMap M Ω (a b) := rfl
  have hdiv (t : ι') : (a' (f t) : Ω) / a' (g t) = toMap hVv (x t) := by
    rw [ha', ha', ← map_div₀, ← hxfg]
    rfl
  have ha'0 (t : ι') : a' (g t) ≠ 0 := by
    intro h
    have h1 : algebraMap M Ω (a (g t)) = 0 := congrArg Subtype.val h
    exact hg t (Subtype.ext ((map_eq_zero _).mp h1))
  have hmemlift (t : ι') (S : Subfield (ResidueField V)) :
      (a' (f t) : Ω) / a' (g t) ∈ lift V S ↔ j t ∈ S := by
    rw [hdiv, mem_lift, ← hx t, hj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
  obtain ⟨ζ, hζ⟩ := NodeApproximation.exists_forall_div_mem_lift (C := C) (O := O) (κ := κ)
    ε ρ hρ hπ r a' (fun o => by
      refine Subtype.ext ?_
      change g₀ o = algebraMap M Ω (a (algebraMap O B₀ o))
      have h1 : a (algebraMap O B₀ o) = toMap hv o := DFunLike.congr_fun ha o
      rw [h1]
      exact IsScalarTower.algebraMap_apply K M Ω o) hρr
    (fun y => ⟨⟨y, (hRE y.2).1⟩, rfl⟩) (fun h => hϖ0 (congrArg Subtype.val h))
    (fun c hc => mem_lift.mpr ⟨hc, (hε _).mpr (isAlgebraic_residue hVO hc ((hCmem _).mp c.2))⟩)
    (fun b => by
      rw [hε]
      obtain ⟨p, hp, hpb⟩ := halg b
      refine ⟨p, hp, ?_⟩
      have : residue V (a' b) = j (residue v (a b)) := (hj _).symm
      rw [this, aeval_def, ← hjk, ← hom_eval₂, ← aeval_def, hpb, map_zero])
    (fun z g hz hg => exists_pow_valuation_le hVv hz hg)
    (hnode κ hker) f g ha'0 (fun t => by
      have h1 : (a' (g t) : Ω) ≠ 0 := fun h => ha'0 t (Subtype.ext h)
      have h2 : (a' (f t) : Ω) / a' (g t) ∈ V := hdiv t ▸ (toMap hVv (x t)).2
      rw [← V.valuation_le_one_iff, map_div₀] at h2
      exact (div_le_one₀ ((Valuation.pos_iff _).mpr h1)).mp h2) ⟨h₀, h₀T⟩ (by
      rw [hmemlift, hε]
      rintro ⟨p, hp, hpx⟩
      refine hh₀ ⟨p, hp, j.injective ?_⟩
      rwa [aeval_def, hom_eval₂, hjk, map_zero, ← aeval_def])
  refine ⟨ResidueField V, inferInstance, j, ε.fieldRange, ζ, fun y hy => ?_,
    fun t ht => (hmemlift ⟨t, ht⟩ _).mp (hζ ⟨t, ht⟩)⟩
  obtain ⟨p, hp, hpy⟩ := (hε y).mp hy
  exact ⟨p, hp, by rwa [hjk, ← aeval_def]⟩

end SectionConjecture.ClosedCentre
