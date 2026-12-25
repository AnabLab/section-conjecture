import SectionConjecture.Curves.LineInertia
import SectionConjecture.PartI.CompletionProper
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.LocalConstants

/-!
# Lifting local Galois elements to the place of a local point

For `exists_mem_inertiaSubgroup_res_eq` (draft §5, splitglobal.tex l.106–107). Let `F/K` be a
function field over a number field, `ι : F → K_w` a `K`-embedding into the completion at a
finite place, and `v` a valuation subring of `Ω` over `ι⁻¹(O_w)`. Rather than comparing
completions of `F K'` for finite `K'/K`, we realize `v` by an embedding of `Ω` into `ℚ̄_p`.

* `exists_padic_integral_embedding`: the completion `K_w` has a continuous embedding `κ` into
  `ℚ̄_p` with `κ⁻¹(O_{ℚ̄_p}) = O_w`.
* `exists_mem_inertiaSubgroup_res_eq_of_padic`: if `v` is the pullback of the integers of `ℚ̄_p`
  along `J : Ω → ℚ̄_p`, and every element of `G_{ℚ_p}` fixing `J(K)` fixes `J(F)`, then the
  inertia group of `v` in `Gal(Ω/F)` maps onto that of `W = v ∩ K̄` in `G_K`. An element `τ` of
  the inertia group of `W` is induced by some `t ∈ G_{ℚ_p}`
  (`exists_gqp_of_mem_decompositionSubgroup`); then `t` fixes `J(F)`, so it preserves the
  algebraically closed field `J(Ω)`, and `J⁻¹ t J` is the required lift. It acts trivially on
  the residue field of `v`, since `J(K̄)` is dense in `ℚ̄_p`.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain NumberField
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers mem_integers norm_gqp_apply
  denseRange_qbar)
open OAI.NumberTheory.Transcendence (qbar)
open scoped Pointwise

section Completion

variable {K : Type} [Field K] [NumberField K]

/-- A continuous ring map between normed fields sends the open unit ball into itself. -/
private theorem norm_lt_one_of_continuous_ringHom {A B : Type*} [NormedField A] [NormedField B]
    (κ : A →+* B) (hκ : Continuous κ) {a : A} (ha : ‖a‖ < 1) : ‖κ a‖ < 1 := by
  have h0 := ((hκ.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)).norm
  simp only [Function.comp_def, map_pow, map_zero, norm_zero, norm_pow] at h0
  by_contra hge
  rw [not_lt] at hge
  have := ge_of_tendsto' h0 fun n : ℕ => one_le_pow₀ hge
  exact absurd this (by norm_num)

/-- **An integral `p`-adic embedding of a completion.** For a finite place `w` of a number
field `K`, the completion `K_w` has a continuous ring embedding `κ : K_w → ℚ̄_p`, for its
residue characteristic `p`, with `κ⁻¹(O_{ℚ̄_p}) = O_w`.

`K_w` is a finite extension of `ℚ_p` (`PartI.exists_padic_finiteDimensional`), so it has a
`ℚ_p`-embedding into the algebraic closure, continuous as a linear map of a finite-dimensional
space. A continuous ring map sends `‖a‖ < 1` to `‖κ a‖ < 1`, as `a ^ n → 0`. Applied to `a⁻¹`
and to `p a ^ n` this shows that `κ` detects the closed unit ball. -/
theorem exists_padic_integral_embedding (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (κ : w.adicCompletion K →+* Qpbar p), Continuous κ ∧
      ∀ a, ‖κ a‖ ≤ 1 ↔ a ∈ w.adicCompletionIntegers K := by
  obtain ⟨p, hp, ι, hι, hfin⟩ := PartI.exists_padic_finiteDimensional w
  let V := (SAV.Place.finite w).Completion
  let : Algebra ℚ_[p] V := ι.toAlgebra
  have : FiniteDimensional ℚ_[p] V := hfin
  have : ContinuousSMul ℚ_[p] V := continuousSMul_of_algebraMap _ _ hι
  have : Algebra.IsAlgebraic ℚ_[p] V := Algebra.IsAlgebraic.of_finite ℚ_[p] V
  let κ : V →ₐ[ℚ_[p]] Qpbar p := IsAlgClosed.lift
  have hκ : Continuous κ := κ.toLinearMap.continuous_of_finiteDimensional
  have hlt (a : V) (ha : ‖a‖ < 1) : ‖κ a‖ < 1 :=
    norm_lt_one_of_continuous_ringHom κ.toRingHom hκ ha
  have hpV : ‖(p : V)‖ < 1 := PartI.norm_natCast_lt_one_of_continuous w ι hι
  have hpQ : 0 < ‖(p : Qpbar p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have key (a : V) : ‖κ a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
    constructor
    · intro h
      by_contra h'
      rw [not_le] at h'
      have ha0 : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h')
      have hinv := hlt a⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h')
      rw [map_inv₀, norm_inv] at hinv
      have hκa : 0 < ‖κ a‖ := norm_pos_iff.mpr ((map_ne_zero κ).mpr ha0)
      exact absurd h (not_le.mpr ((inv_lt_one₀ hκa).mp hinv))
    · intro h
      by_contra h'
      rw [not_le] at h'
      have hr : ‖κ a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h'
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpQ hr
      have hb : ‖(p : V) * a ^ n‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) h)).trans_lt hpV
      have hκb := hlt _ hb
      rw [map_mul, map_natCast, map_pow, norm_mul, norm_pow] at hκb
      have hpos : 0 < ‖κ a‖ ^ n := pow_pos (zero_lt_one.trans h') n
      rw [inv_pow] at hn
      have h1 := (inv_lt_iff_one_lt_mul₀ hpos).mp hn
      exact absurd hκb (not_lt.mpr h1.le)
  refine ⟨p, hp, κ.toRingHom, hκ, fun a => ?_⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff]
  exact key a

end Completion

section Lift

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- For the pullback `V` of the integers of `ℚ̄_p` along `J`, the nonunits of `V` are the
elements that `J` maps into the open unit ball. -/
theorem mem_nonunits_comap_integers_iff {A : Type*} [Field A] {p : ℕ} [Fact p.Prime]
    (J : A →+* Qpbar p) (y : A) :
    y ∈ ((integers (Qpbar p)).comap J).nonunits ↔ ‖J y‖ < 1 := by
  rw [ValuationSubring.mem_nonunits_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).mpr hy), ← map_inv₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, mem_integers, map_inv₀,
      norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero J).mpr hy)), not_le]

/-- **Inertia of a place of `Ω` pulled back from `ℚ̄_p` maps onto inertia of the constants.**
Let `J : Ω → ℚ̄_p` be a ring map and `v = J⁻¹(O_{ℚ̄_p})`, and suppose that every element of
`G_{ℚ_p}` fixing `J(K)` pointwise fixes `J(F)` pointwise. Then every `τ` in the inertia group of
`W = v ∩ K̄` over `K` is the restriction of an element of the inertia group of `v` over `F`.

`τ` is induced by some `t ∈ G_{ℚ_p}` (`exists_gqp_of_mem_decompositionSubgroup`), which fixes
`J(K)`, hence `J(F)`. As `Ω/F` is normal, `t` restricts along `J` to `σ ∈ Gal(Ω/F)` with
`J σ = t J` (`AlgEquiv.restrictNormal`). It preserves `v` since `t` is an
isometry, and restricts to `τ` on `K̄`. For `x ∈ v` choose `k ∈ K̄` with `‖J x - J k‖ < 1`
(`denseRange_qbar`); then `k ∈ W`, and `t (J x) - J x` is the sum of `t (J x - J k)`,
`J (τ k) - J k` and `J k - J x`, all in the open unit ball. -/
theorem exists_mem_inertiaSubgroup_res_eq_of_padic [NumberField K] {p : ℕ} [Fact p.Prime]
    (J : Ω F →+* Qpbar p) (v : ValuationSubring (Ω F))
    (hv : v = (integers (Qpbar p)).comap J)
    (hfix : ∀ t : GQp p, (∀ k : K, t (J (algebraMap K (Ω F) k)) = J (algebraMap K (Ω F) k)) →
      ∀ x : F, t (J (algebraMap F (Ω F) x)) = J (algebraMap F (Ω F) x))
    (W : ValuationSubring (Kbar K F)) (hvW : v.comap (algebraMap (Kbar K F) (Ω F)) = W)
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) :
    ∃ σ : v.decompositionSubgroup F, σ ∈ ValuationSubring.inertiaSubgroup F v ∧
      res K F σ = τ := by
  classical
  subst hv
  let j : Kbar K F →+* Qpbar p := J.comp (algebraMap (Kbar K F) (Ω F))
  have hWj : W = (integers (Qpbar p)).comap j := by
    rw [← hvW]
    rfl
  subst hWj
  obtain ⟨t, ht⟩ := exists_gqp_of_mem_decompositionSubgroup j (τ : GK K F) τ.2
  have hK (k : K) : t (J (algebraMap K (Ω F) k)) = J (algebraMap K (Ω F) k) := by
    have h := ht (algebraMap K (Kbar K F) k)
    rw [AlgEquiv.commutes] at h
    exact h.symm
  have hF := hfix t hK
  -- `t` as an `F`-automorphism of `ℚ̄_p`, for the `F`-algebra structure given by `J`
  let : Algebra (Ω F) (Qpbar p) := J.toAlgebra
  let : Algebra F (Qpbar p) := (J.comp (algebraMap F (Ω F))).toAlgebra
  have : IsScalarTower F (Ω F) (Qpbar p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal F (Ω F) := IsAlgClosure.normal F (Ω F)
  let tF : Qpbar p ≃ₐ[F] Qpbar p := AlgEquiv.ofRingEquiv (f := t.toRingEquiv) fun x => hF x
  let σ : Gal(Ω F / F) := tF.restrictNormal (Ω F)
  have hσ (x : Ω F) : J (σ x) = t (J x) := tF.restrictNormal_commutes (Ω F) x
  have hpres (x : Ω F) : σ x ∈ (integers (Qpbar p)).comap J ↔
      x ∈ (integers (Qpbar p)).comap J := by
    simp only [ValuationSubring.mem_comap, mem_integers, hσ, norm_gqp_apply]
  have hD : σ ∈ ((integers (Qpbar p)).comap J).decompositionSubgroup F := by
    rw [MulAction.mem_stabilizer_iff]
    ext x
    have h := hpres (σ⁻¹ x)
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      AlgEquiv.aut_inv]
    exact h.symm
  refine ⟨⟨σ, hD⟩, ?_, ?_⟩
  · rw [mem_inertiaSubgroup_iff_sub_mem_nonunits]
    intro x
    change σ (x : Ω F) - x ∈ _
    rw [mem_nonunits_comap_integers_iff, map_sub, hσ]
    have hx : ‖J x‖ ≤ 1 := x.2
    have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    have : CharZero (Kbar K F) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (Kbar K F)).injective
    let i : qbar →ₐ[ℚ] Kbar K F := IsAlgClosed.lift
    obtain ⟨q, hq⟩ := (denseRange_qbar (ι := j.comp i.toRingHom)).exists_dist_lt (J x) one_pos
    set k := i q
    rw [dist_eq_norm] at hq
    change ‖J x - j k‖ < 1 at hq
    have hkW : ‖j k‖ ≤ 1 := by
      have h := IsUltrametricDist.norm_add_le_max (J x) (-(J x - j k))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
      exact h.trans (max_le hx hq.le)
    have hτk := (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨k, hkW⟩
    rw [mem_nonunits_comap_integers_iff, map_sub] at hτk
    change ‖j (τ.1 k) - j k‖ < 1 at hτk
    rw [ht] at hτk
    have hsplit : t (J x) - J x = t (J x - j k) + (t (j k) - j k) + (j k - J x) := by
      rw [map_sub]
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hτk)
      rwa [norm_gqp_apply]
    · rwa [norm_sub_rev]
  · refine AlgEquiv.ext fun c => Subtype.ext (J.injective ?_)
    change J (res K F σ c : Ω F) = J (τ.1 c : Ω F)
    rw [res_apply_coe, hσ]
    exact (ht c).symm

/-- **Inertia at the place of a `K_w`-point maps onto inertia of the constants.** Let
`ι : F → K_w` be a `K`-embedding and `v` a valuation subring of `Ω` with `v ∩ F = ι⁻¹(O_w)`
and `v ∩ K̄ = W`. Every `τ` in the inertia group of `W` over `K` is the restriction of an
element of the inertia group of `v` over `F`.

Take `κ : K_w → ℚ̄_p` from `exists_padic_integral_embedding` and extend `κ ι` to
`J : Ω → ℚ̄_p`. The pullback of the integers of `ℚ̄_p` along `J` lies over `v ∩ F`, so it is
`ρ⁻¹ v` for some `ρ ∈ Gal(Ω/F)` (`exists_smul_eq_of_eq_comap`), and `J ρ⁻¹` realizes `v`. An
element of `G_{ℚ_p}` fixing `κ(K)` fixes `κ(K_w)`, as it is continuous and `K` is dense in `K_w`;
so `exists_mem_inertiaSubgroup_res_eq_of_padic` applies. -/
theorem exists_mem_inertiaSubgroup_res_eq_of_algHom [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (ι : F →ₐ[K] w.adicCompletion K) (v : ValuationSubring (Ω F))
    (hvF : v.comap (algebraMap F (Ω F)) =
      (w.adicCompletionIntegers K).comap (ι : F →+* w.adicCompletion K))
    (W : ValuationSubring (Kbar K F)) (hvW : v.comap (algebraMap (Kbar K F) (Ω F)) = W)
    (τ : W.decompositionSubgroup K) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) :
    ∃ σ : v.decompositionSubgroup F, σ ∈ ValuationSubring.inertiaSubgroup F v ∧
      res K F σ = τ := by
  obtain ⟨p, _, κ, hκ, hint⟩ := exists_padic_integral_embedding w
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra F (Qpbar p) := (κ.comp (ι : F →+* w.adicCompletion K)).toAlgebra
  let J : Ω F →ₐ[F] Qpbar p := IsAlgClosed.lift
  have hJ (x : F) : J (algebraMap F (Ω F) x) = κ (ι x) := J.commutes x
  -- move the pullback of the integers of `ℚ̄_p` to `v` by an element of `Gal(Ω/F)`
  have h₀ : ((integers (Qpbar p)).comap J.toRingHom).comap (algebraMap F (Ω F)) =
      v.comap (algebraMap F (Ω F)) := by
    rw [hvF]
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      mem_integers, ← hint]
    exact iff_of_eq (congrArg (‖·‖ ≤ 1) (hJ x))
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_eq_comap _ v h₀
  have hρF (y : F) : ρ.symm (algebraMap F (Ω F) y) = algebraMap F (Ω F) y := ρ.symm.commutes y
  refine exists_mem_inertiaSubgroup_res_eq_of_padic (J.toRingHom.comp ρ.symm.toRingHom) v ?_ ?_
    W hvW τ hτ
  · rw [← hρ]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      AlgEquiv.aut_inv]
    rfl
  · intro t ht x
    change t (J (ρ.symm (algebraMap F (Ω F) x))) = J (ρ.symm (algebraMap F (Ω F) x))
    rw [hρF, hJ]
    have hK (k : K) : t (κ (algebraMap K (w.adicCompletion K) k)) =
        κ (algebraMap K (w.adicCompletion K) k) := by
      have h := ht k
      change t (J (ρ.symm (algebraMap K (Ω F) k))) = J (ρ.symm (algebraMap K (Ω F) k)) at h
      rw [IsScalarTower.algebraMap_apply K F (Ω F), hρF, hJ, AlgHom.commutes] at h
      exact h
    have htc : Continuous t :=
      (AddMonoidHomClass.isometry_of_norm t (norm_gqp_apply t)).continuous
    exact (HeightOneSpectrum.denseRange_algebraMap (K := K) (v := w)).induction_on (ι x)
      (isClosed_eq (htc.comp hκ) hκ) hK

end Lift

end SectionConjecture
