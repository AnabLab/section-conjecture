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

namespace SectionConjecture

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

end SectionConjecture
