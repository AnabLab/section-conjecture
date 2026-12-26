import SectionConjecture.PartI.ModelDisks

/-!
# Reduction of divisors on a curve with a good model

Let `F/ℂ_p` be the function field of a curve `X` with a good model `𝒳` over `𝒪_{ℂ_p}`, `O_Y` the
valuation of the generic point of the special fibre and `F_0` its residue field, the function field
of the special fibre `𝒳_s`. A place `Q` of `F` lies in the residue disk `]x[` of a point `x` of
`𝒳_s` (`InDisk`) if its centre on `𝒳` specializes to `x`.

* `ord_residue_eq_sum`: if `u ∈ F` is a unit at `O_Y`, with residue `ū ∈ F_0`, then the order of `ū`
  at the place `P` of a closed point `x` is the sum of the orders of `u` at the places of `]x[`. So
  the divisor of `ū` is the reduction of the divisor of `u`.

This is the specialization of Cartier divisors on a smooth relative curve (S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, §9.1; Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, §10.1.3 for discrete valuation rings). It is proved here from the parts of
`exists_modelDisks`: the equation `π_Q` of the section of `𝒳` through a place `Q` of `]x[`
(`exists_ord_eq_one_of_le_localSubring`) and the regularity of a function without poles in `]x[`
(`mem_localSubring_of_forall_ord_nonneg`). Dividing `u` by a product of powers of the `π_Q` leaves a
unit of `𝒪_{𝒳,x}`, so it remains to see that `π̄_Q` has order `1` at `P`
(`exists_ord_eq_one_ord_residue_eq_one`).
-/

noncomputable section

namespace SectionConjecture.DivisorReduction

open AlgebraicGeometry CategoryTheory IsLocalRing SmoothProjCurve.GoodModel

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F]

/-- **The place `Q` of `F` lies in the residue disk `]x[`**: some valuation subring `W ⊆ 𝒪_Q` over
`𝒪_{ℂ_p}` contains the local ring `𝒪_{𝒳,x}`. (`W` is the composite of `𝒪_Q` with `𝒪_{ℂ_p}` on the
residue field `ℂ_p` of `Q`.) -/
def InDisk {X : SmoothProjCurve ℂ_[p]} {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left) (Q : TauCeti.Place ℂ_[p] F) : Prop :=
  ∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring

variable (OY : OverInt p F)

/-- A unit of `O_Y`, as a unit of `F`. -/
def unitToField : OY.1ˣ →* Fˣ :=
  Units.map (OY.1.subtype : OY.1 →* F)

/-- The order at `Q` of a unit of `O_Y`. -/
def ordUnit (Q : TauCeti.Place ℂ_[p] F) : Additive OY.1ˣ →+ ℤ :=
  Q.ordAddMonoidHom.comp (unitToField OY).toAdditive

/-- The order at `P` of the residue of a unit of `O_Y`. -/
def ordResidue (P : TauCeti.Place (κ p) (ResidueField OY.1)) : Additive OY.1ˣ →+ ℤ :=
  P.ordAddMonoidHom.comp (Units.map (residue OY.1 : OY.1 →* ResidueField OY.1)).toAdditive

theorem ordUnit_ofMul (Q : TauCeti.Place ℂ_[p] F) (u : OY.1ˣ) :
    ordUnit OY Q (.ofMul u) = Q.ord ((u : OY.1) : F) :=
  Q.ordAddMonoidHom_apply _

theorem ordResidue_ofMul (P : TauCeti.Place (κ p) (ResidueField OY.1)) (u : OY.1ˣ) :
    ordResidue OY P (.ofMul u) = P.ord (residue OY.1 (u : OY.1)) :=
  P.ordAddMonoidHom_apply _

/-- An element of `F` of absolute value `1` at `O_Y` is a unit of `O_Y`. -/
theorem exists_unit_of_valuation_eq_one {f : F} (hf : OY.1.valuation f = 1) :
    ∃ u : OY.1ˣ, ((u : OY.1) : F) = f := by
  obtain ⟨u, hu⟩ := (OY.1.valuation_eq_one_iff ⟨f, (OY.1.valuation_le_one_iff f).mp hf.le⟩).mpr hf
  exact ⟨u, congrArg Subtype.val hu⟩

variable (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
  (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
  (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (hφ : 𝒳.IsSpecialFibreMap η OY φ)

include hη hφ

/-- A unit of `O_Y` without zeros and poles in `]x[` is a unit of `𝒪_{𝒳,x}`, so its residue has
order `0` at the place centred at `x`. -/
theorem ordResidue_eq_zero_of_forall (x : 𝒳.sch.left) (hx : φ.base (closedPoint OY.1) ⤳ x)
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P) (u : Additive OY.1ˣ)
    (hu : ∀ Q, InDisk φ x Q → ordUnit OY Q u = 0) : ordResidue OY P u = 0 := by
  have key (v : Additive OY.1ˣ) (hv : ∀ Q, InDisk φ x Q → ordUnit OY Q v = 0) :
      0 ≤ ordResidue OY P v :=
    hP _ (mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _
      (Additive.toMul v : OY.1ˣ).1.2 fun Q hQ ↦ (hv Q hQ).ge)
  have h := key (-u) fun Q hQ ↦ by rw [map_neg, hu Q hQ, neg_zero]
  rw [map_neg] at h
  exact le_antisymm (by omega) (key u hu)

/-- Equations of the places of `]x[`: the function `π_Q` of `exists_ord_eq_one_of_le_localSubring`,
as a unit of `O_Y`, and `1` for the other places. -/
theorem exists_disk_equations (x : 𝒳.sch.left) (hx : φ.base (closedPoint OY.1) ⤳ x) :
    ∃ π : TauCeti.Place ℂ_[p] F → Additive OY.1ˣ, ∀ Q Q', InDisk φ x Q → InDisk φ x Q' →
      (Q' = Q → ordUnit OY Q' (π Q) = 1) ∧ (Q' ≠ Q → ordUnit OY Q' (π Q) = 0) := by
  classical
  have h (Q : TauCeti.Place ℂ_[p] F) : ∃ π : Additive OY.1ˣ, InDisk φ x Q → ∀ Q', InDisk φ x Q' →
      (Q' = Q → ordUnit OY Q' π = 1) ∧ (Q' ≠ Q → ordUnit OY Q' π = 0) := by
    by_cases hQ : InDisk φ x Q
    · obtain ⟨π, hπ, h1, h0⟩ := exists_ord_eq_one_of_le_localSubring p OY X 𝒳 η hη φ hφ x hx Q hQ
      obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one OY hπ
      refine ⟨.ofMul u, fun _ Q' hQ' ↦ ⟨?_, fun hne ↦ ?_⟩⟩
      · rintro rfl
        rw [ordUnit_ofMul, hu, h1]
      · rw [ordUnit_ofMul, hu, h0 Q' hQ' hne]
    · exact ⟨0, fun h ↦ absurd h hQ⟩
  choose π hπ using h
  exact ⟨π, fun Q Q' hQ hQ' ↦ hπ Q hQ Q' hQ'⟩

/-- The order of a residue in terms of the equations of `]x[`: if `S` contains the zeros and poles
of `u` in `]x[`, then `ord_P ū = ∑_{Q ∈ S} ord_Q(u) ord_P(π̄_Q)`. -/
theorem ordResidue_eq_sum_mul (x : 𝒳.sch.left) (hx : φ.base (closedPoint OY.1) ⤳ x)
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (π : TauCeti.Place ℂ_[p] F → Additive OY.1ˣ)
    (hπ : ∀ Q Q', InDisk φ x Q → InDisk φ x Q' →
      (Q' = Q → ordUnit OY Q' (π Q) = 1) ∧ (Q' ≠ Q → ordUnit OY Q' (π Q) = 0))
    (u : Additive OY.1ˣ) (S : Finset (TauCeti.Place ℂ_[p] F)) (hS : ∀ Q ∈ S, InDisk φ x Q)
    (hu : ∀ Q, InDisk φ x Q → Q ∉ S → ordUnit OY Q u = 0) :
    ordResidue OY P u = ∑ Q ∈ S, ordUnit OY Q u * ordResidue OY P (π Q) := by
  classical
  have h := ordResidue_eq_zero_of_forall OY X 𝒳 η hη φ hφ x hx P hP
    (u - ∑ Q ∈ S, ordUnit OY Q u • π Q) fun Q' hQ' ↦ by
      have hsum : ∑ Q ∈ S, ordUnit OY Q u * ordUnit OY Q' (π Q) =
          ∑ Q ∈ S, if Q' = Q then ordUnit OY Q u else 0 := by
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        split_ifs with h
        · rw [(hπ Q Q' (hS Q hQ) hQ').1 h, mul_one]
        · rw [(hπ Q Q' (hS Q hQ) hQ').2 h, mul_zero]
      simp only [map_sub, map_sum, map_zsmul, smul_eq_mul]
      rw [hsum, Finset.sum_ite_eq]
      split_ifs with hS'
      · exact sub_self _
      · rw [hu Q' hQ' hS', sub_zero]
  simpa only [map_sub, map_sum, map_zsmul, smul_eq_mul, sub_eq_zero] using h

omit hη hφ in
/-- A function that is integral at a place with constants `k` algebraically closed is congruent to a
constant there. -/
theorem exists_valuation_sub_lt_one {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : TauCeti.IsFunctionField k K) (P : TauCeti.Place k K) {f : K} (hf : P.valuation f ≤ 1) :
    ∃ d : k, P.valuation (f - algebraMap k K d) < 1 := by
  let E := P.residueFieldEquivOfDegreeEqOne (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK)
  obtain ⟨d, hd⟩ := E.surjective (residue P.integers ⟨f, P.mem_integers_iff.mpr hf⟩)
  refine ⟨d, ?_⟩
  have h : residue P.integers (⟨f, P.mem_integers_iff.mpr hf⟩ - algebraMap k P.integers d) = 0 := by
    rw [map_sub, ← hd, P.residueFieldEquivOfDegreeEqOne_apply,
      IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, sub_self]
  have hu : ¬IsUnit (⟨f, P.mem_integers_iff.mpr hf⟩ - algebraMap k P.integers d) :=
    (residue_eq_zero_iff _).mp h
  rw [P.isUnit_iff_valuation_eq_one] at hu
  refine lt_of_le_of_ne ?_ fun he ↦ hu ?_
  · exact P.mem_integers_iff.mp
      (⟨f, P.mem_integers_iff.mpr hf⟩ - algebraMap k P.integers d : P.integers).2
  · simpa [P.coe_algebraMap_constants] using he

/-- **Values on the residue disk.** Let `x` be a closed point of `𝒳_s`, the centre of `P`, and `Q` a
place in `]x[`. An element `g` of `𝒪_{𝒳,x}` has a value `c ∈ 𝒪_{ℂ_p}` at `Q`, and the residue of `g`
has the value `c̄` at `P`. -/
theorem exists_value (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) (x : 𝒳.sch.left)
    (hx : φ.base (closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (Q : TauCeti.Place ℂ_[p] F) (hQ : InDisk φ x Q) (g : F) (hg : g ∈ localSubring φ x) :
    ∃ c : PadicComplexInt p, Q.valuation (g - algebraMap ℂ_[p] F c) < 1 ∧
      P.valuation (residue OY.1 ⟨g, localSubring_le φ x hg⟩ -
        algebraMap (κ p) (ResidueField OY.1) (residue _ c)) < 1 := by
  obtain ⟨S, _, _, _, _, _, ι, ψ, hι, hι𝒪, hR, hOY⟩ :=
    exists_standardEtaleChart p OY X 𝒳 η hη φ hφ x hx hxc
  have hmem (z : F) : z ∈ localSubring φ x ↔ ∃ a s : S, ψ s ≠ 0 ∧ z * ι s = ι a := by
    rw [← SetLike.mem_coe, hR]; rfl
  have hιA (a : S) : ι a ∈ localSubring φ x := (hmem _).mpr ⟨a, 1, by simp, by simp⟩
  have hι0 {s : S} (hs : ψ s ≠ 0) : ι s ≠ 0 := fun h ↦
    hs (by rw [hι (h.trans (map_zero ι).symm), map_zero])
  have hιinv {s : S} (hs : ψ s ≠ 0) : (ι s)⁻¹ ∈ localSubring φ x :=
    (hmem _).mpr ⟨1, s, hs, by rw [inv_mul_cancel₀ (hι0 hs), map_one]⟩
  obtain ⟨e, he, heQ⟩ := exists_chart_evaluation_of_overInt hF (localSubring φ x) ι ψ hι hι𝒪 hR Q hQ
  have hAQ {z : F} (hz : z ∈ localSubring φ x) : Q.valuation z ≤ 1 := by
    obtain ⟨W, hWQ, hAW⟩ := hQ
    exact Q.mem_integers_iff.mp (hWQ (hAW hz))
  have hAP {z : F} (hz : z ∈ localSubring φ x) :
      P.valuation (residue OY.1 ⟨z, localSubring_le φ x hz⟩) ≤ 1 :=
    P.mem_integers_iff.mp (P.mem_integers_iff_ord_nonneg.mpr (hP z hz))
  -- an element of the chart that vanishes at `x` has a residue that vanishes at `P`
  have hψP (a : S) (ha : ψ a = 0) :
      P.valuation (residue OY.1 ⟨ι a, localSubring_le φ x (hιA a)⟩) < 1 := by
    obtain ⟨d, hd⟩ := exists_valuation_sub_lt_one hF0 P (hAP (hιA a))
    obtain ⟨d', rfl⟩ := residue_surjective d
    by_cases h0 : residue (PadicComplexInt p) d' = 0
    · rwa [h0, map_zero, sub_zero] at hd
    let r := a - algebraMap (PadicComplexInt p) S d'
    have hr : ψ r ≠ 0 := by
      rw [map_sub, ha, zero_sub, neg_ne_zero, ψ.commutes]
      exact h0
    have h1 : residue OY.1 ⟨ι r, localSubring_le φ x (hιA r)⟩ =
        residue OY.1 ⟨ι a, localSubring_le φ x (hιA a)⟩ -
          algebraMap (κ p) (ResidueField OY.1) (residue _ d') := by
      change _ = residue OY.1 _ - residue OY.1 (integralMap OY.2 d')
      rw [← map_sub]
      exact congrArg _ (Subtype.ext (by
        change ι r = ι a - algebraMap ℂ_[p] F d'
        rw [← hι𝒪, ← map_sub]))
    have h2 : residue OY.1 ⟨ι r, localSubring_le φ x (hιA r)⟩ *
        residue OY.1 ⟨(ι r)⁻¹, localSubring_le φ x (hιinv hr)⟩ = 1 := by
      rw [← map_mul, ← map_one (residue OY.1)]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (hι0 hr)))
    have h3 := congrArg P.valuation h2
    rw [map_mul, map_one, h1] at h3
    exact absurd h3 (mul_lt_one_of_lt_of_le hd (hAP (hιinv hr))).ne
  obtain ⟨a, s, hs, hgs⟩ := (hmem g).mp hg
  have hes : IsUnit (e s) := by
    rw [← residue_ne_zero_iff_isUnit, ← he]
    exact hs
  obtain ⟨v, hv⟩ := hes
  let c := e a * (v⁻¹ : (PadicComplexInt p)ˣ)
  have hc : c * e s = e a := by rw [← hv, mul_assoc, Units.inv_mul, mul_one]
  let r := a - algebraMap (PadicComplexInt p) S c * s
  have her : e r = 0 := by
    rw [map_sub, map_mul, e.commutes, Algebra.algebraMap_self, RingHom.id_apply, hc, sub_self]
  have hιr : g - algebraMap ℂ_[p] F c = ι r * (ι s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (hι0 hs), sub_mul, hgs, map_sub, map_mul, hι𝒪]
  refine ⟨c, ?_, ?_⟩
  · rw [hιr, map_mul]
    refine mul_lt_one_of_lt_of_le ?_ (hAQ (hιinv hs))
    by_cases h0 : ι r = 0
    · rw [h0, map_zero]
      exact zero_lt_one
    · exact (Q.valuation_lt_one_iff_ord_pos h0).mpr (heQ r her h0)
  · have h1 : residue OY.1 ⟨g, localSubring_le φ x hg⟩ -
        algebraMap (κ p) (ResidueField OY.1) (residue _ c) =
        residue OY.1 ⟨ι r, localSubring_le φ x (hιA r)⟩ *
          residue OY.1 ⟨(ι s)⁻¹, localSubring_le φ x (hιinv hs)⟩ := by
      change residue OY.1 _ - residue OY.1 (integralMap OY.2 c) = _
      rw [← map_sub, ← map_mul]
      exact congrArg _ (Subtype.ext hιr)
    rw [h1, map_mul]
    exact mul_lt_one_of_lt_of_le (hψP r ((he r).trans (by rw [her, map_zero]))) (hAP (hιinv hs))

omit hη hφ in
/-- If a function takes the values `0` and `d` at a place, then `d = 0`. -/
theorem eq_zero_of_valuation_lt_one {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : TauCeti.Place k K) {f : K} {d : k} (hf : P.valuation f < 1)
    (hd : P.valuation (f - algebraMap k K d) < 1) : d = 0 := by
  by_contra h
  have h1 : P.valuation (algebraMap k K d) = 1 := P.isTrivialOn.eq_one d h
  have h2 : P.valuation (f - (f - algebraMap k K d)) < 1 := P.valuation.map_sub_lt hf hd
  rw [sub_sub_cancel, h1] at h2
  exact h2.false

/-- An element of `𝒪_{𝒳,x}` with a zero at a place of `]x[` has a residue with a zero at the place
centred at `x`. -/
theorem valuation_residue_lt_one (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) (x : 𝒳.sch.left)
    (hx : φ.base (closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (Q : TauCeti.Place ℂ_[p] F) (hQ : InDisk φ x Q) (g : F) (hg : g ∈ localSubring φ x)
    (h : Q.valuation g < 1) :
    P.valuation (residue OY.1 ⟨g, localSubring_le φ x hg⟩) < 1 := by
  obtain ⟨c, h1, h2⟩ := exists_value OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP Q hQ g hg
  have hc : (c : ℂ_[p]) = 0 := eq_zero_of_valuation_lt_one Q h h1
  rwa [show c = 0 from Subtype.ext hc, map_zero, map_zero, sub_zero] at h2

/-- **The equation of a place of `]x[` reduces to a uniformizer at `x`**: `ord_P(π̄_Q) = 1` for the
equations `π` of `exists_disk_equations`. For the coordinate `t` of the residue disk and its value
`c` at `Q`, the residue of `t - c` is the uniformizer `t̄`, while `t - c` is divisible by `π_Q`. -/
theorem ordResidue_equation (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) (x : 𝒳.sch.left)
    (hx : φ.base (closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (π : TauCeti.Place ℂ_[p] F → Additive OY.1ˣ)
    (hπ : ∀ Q Q', InDisk φ x Q → InDisk φ x Q' →
      (Q' = Q → ordUnit OY Q' (π Q) = 1) ∧ (Q' ≠ Q → ordUnit OY Q' (π Q) = 0))
    (Q : TauCeti.Place ℂ_[p] F) (hQ : InDisk φ x Q) : ordResidue OY P (π Q) = 1 := by
  classical
  have hnonneg (u : Additive OY.1ˣ) (hu : ((Additive.toMul u : OY.1ˣ) : OY.1).1 ∈ localSubring φ x)
      (Q' : TauCeti.Place ℂ_[p] F) (hQ' : InDisk φ x Q') : 0 ≤ ordUnit OY Q' u := by
    obtain ⟨W, hWQ, hAW⟩ := hQ'
    exact Q'.mem_integers_iff_ord_nonneg.mp (hWQ (hAW hu))
  -- `ord_P(π̄_{Q'}) ≥ 1` for every place of the disk
  have hpos (Q' : TauCeti.Place ℂ_[p] F) (hQ' : InDisk φ x Q') : 1 ≤ ordResidue OY P (π Q') := by
    have hmem : ((Additive.toMul (π Q') : OY.1ˣ) : OY.1).1 ∈ localSubring φ x :=
      mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _
        (Additive.toMul (π Q') : OY.1ˣ).1.2 fun Q'' hQ'' ↦ by
          change 0 ≤ ordUnit OY Q'' (π Q')
          by_cases h : Q'' = Q'
          · rw [(hπ Q' Q'' hQ' hQ'').1 h]
            exact zero_le_one
          · rw [(hπ Q' Q'' hQ' hQ'').2 h]
    have h1 : Q'.valuation ((Additive.toMul (π Q') : OY.1ˣ) : OY.1).1 < 1 :=
      (Q'.valuation_lt_one_iff_ord_pos (unitToField OY (Additive.toMul (π Q'))).ne_zero).mpr (by
        change 0 < ordUnit OY Q' (π Q')
        rw [(hπ Q' Q' hQ' hQ').1 rfl]
        exact zero_lt_one)
    exact (P.valuation_lt_one_iff_ord_pos (Units.map (residue OY.1 : OY.1 →* ResidueField OY.1)
      (Additive.toMul (π Q'))).ne_zero).mp
        (valuation_residue_lt_one OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP Q' hQ' _ hmem h1)
  -- the coordinate, minus its value at `Q`
  obtain ⟨D, hDR, ht, -⟩ :=
    exists_residueDisk_eq_localSubring p OY X 𝒳 η hη φ hφ x hx hxc P hP
  have htR : (D.t : F) ∈ localSubring φ x := hDR ▸ D.t.2
  have ht0 : residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ≠ 0 := by
    intro h
    rw [h, TauCeti.Place.ord_zero] at ht
    exact zero_ne_one ht
  have htP : P.valuation (residue OY.1 ⟨D.t, D.le_OY D.t.2⟩) < 1 :=
    (P.valuation_lt_one_iff_ord_pos ht0).mpr (ht ▸ zero_lt_one)
  obtain ⟨c, h1, h2⟩ := exists_value OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP Q hQ _ htR
  have hc : residue (PadicComplexInt p) c = 0 := eq_zero_of_valuation_lt_one P htP h2
  have hcA : algebraMap ℂ_[p] F c ∈ localSubring φ x := hDR ▸ D.algebraMap_mem c
  have hvA : (D.t : F) - algebraMap ℂ_[p] F c ∈ localSubring φ x := sub_mem htR hcA
  have hres : residue OY.1 ⟨_, localSubring_le φ x hvA⟩ =
      residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ := by
    have h : residue OY.1 (integralMap OY.2 c) = 0 :=
      (show algebraMap (κ p) (ResidueField OY.1) (residue _ c) = 0 by rw [hc, map_zero])
    rw [← sub_zero (residue OY.1 ⟨D.t, D.le_OY D.t.2⟩), ← h, ← map_sub]
    rfl
  have hvu : IsUnit (⟨_, localSubring_le φ x hvA⟩ : OY.1) := by
    rw [← residue_ne_zero_iff_isUnit, hres]
    exact ht0
  obtain ⟨v, hv⟩ := hvu
  have hvF : ((v : OY.1) : F) = D.t - algebraMap ℂ_[p] F c := congrArg Subtype.val hv
  have hvP : ordResidue OY P (.ofMul v) = 1 := by rw [ordResidue_ofMul, hv, hres, ht]
  have hvQ : 1 ≤ ordUnit OY Q (.ofMul v) := by
    rw [ordUnit_ofMul]
    refine (Q.valuation_lt_one_iff_ord_pos (unitToField OY v).ne_zero).mp ?_
    rwa [show ((unitToField OY v : Fˣ) : F) = D.t - algebraMap ℂ_[p] F c from hvF]
  -- compare the two sides of `1 = ∑ ord_{Q'}(t - c) ord_P(π̄_{Q'})`
  let S := insert Q ((TauCeti.Divisor.principal hF (unitToField OY v)).support.filter (InDisk φ x))
  have hS (Q' : TauCeti.Place ℂ_[p] F) (hQ' : Q' ∈ S) : InDisk φ x Q' := by
    rcases Finset.mem_insert.mp hQ' with rfl | h
    exacts [hQ, (Finset.mem_filter.mp h).2]
  have hsum := ordResidue_eq_sum_mul OY X 𝒳 η hη φ hφ x hx P hP π hπ (.ofMul v) S hS
    fun Q' hQ' hS' ↦ by
      by_contra h
      exact hS' (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(TauCeti.Divisor.mem_support_principal_iff hF).mpr h, hQ'⟩))
  rw [hvP] at hsum
  have hle : ordUnit OY Q (.ofMul v) * ordResidue OY P (π Q) ≤ 1 := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun Q' ↦ ordUnit OY Q' (.ofMul v) * ordResidue OY P (π Q'))
      (fun Q' hQ' ↦ mul_nonneg (hnonneg _ (hvF ▸ hvA) Q' (hS Q' hQ'))
        (zero_le_one.trans (hpos Q' (hS Q' hQ')))) (Finset.mem_insert_self _ _)
  nlinarith [hpos Q hQ]

/-- **Reduction of divisors.** Let `x` be a closed point of the special fibre, the centre of the
place `P` of `F_0`. For a unit `u` of `O_Y`, the order of the residue `ū` at `P` is the sum of the
orders of `u` at the places of the residue disk `]x[`. The sum may run over any finite set of places
of `]x[` that contains the zeros and poles of `u` there. -/
theorem ord_residue_eq_sum (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) (x : 𝒳.sch.left)
    (hx : φ.base (closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P) (u : OY.1ˣ)
    (S : Finset (TauCeti.Place ℂ_[p] F)) (hS : ∀ Q ∈ S, InDisk φ x Q)
    (hu : ∀ Q, InDisk φ x Q → Q ∉ S → Q.ord ((u : OY.1) : F) = 0) :
    P.ord (residue OY.1 (u : OY.1)) = ∑ Q ∈ S, Q.ord ((u : OY.1) : F) := by
  obtain ⟨π, hπ⟩ := exists_disk_equations OY X 𝒳 η hη φ hφ x hx
  rw [← ordResidue_ofMul, ordResidue_eq_sum_mul OY X 𝒳 η hη φ hφ x hx P hP π hπ (.ofMul u) S hS
    fun Q hQ hQS ↦ (ordUnit_ofMul OY Q u).trans (hu Q hQ hQS)]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [ordResidue_equation OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP π hπ Q (hS Q hQ), mul_one,
    ordUnit_ofMul]

end SectionConjecture.DivisorReduction
