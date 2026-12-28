import SectionConjecture.Phase2.Patching.Collar
import SectionConjecture.Phase2.Patching.Cover
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import SectionConjecture.Phase2.Patching.System

/-!
# The patched cover of the geometric curve

The gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026),
together with the descent in §4 (`prop:first-stage`), for covers of the geometric curve inside the
algebraic closure `Ω` of the function field.
-/

namespace SectionConjecture.Phase2

open Standard
open _root_.ValuationSubring
open scoped TensorProduct Pointwise

section Abstract

variable {K C X : Type} [Field K] [NontriviallyNormedField C] [Algebra K C] [Field X] [Algebra K X]
  {U Γ : Type} [Field U] [Algebra X U] [LinearOrderedCommGroupWithZero Γ]

/-- A point with `|τ Q| > |π Q|` for all `Q` lies outside the disks (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem IsDiskSystem.valuation_sum_le_one {β : Type} [Fintype β]
    {P : β → WeilCurves.FunctionField.Place K X} {τ υ : β → X} {ϖ : K} {π : β → K} {x : β → X}
    (hx : IsDiskSystem K C P τ υ ϖ π x) (v : Valuation U Γ)
    (hv : ∀ (c : K) (n : ℤ), v (algebraMap X U (algebraMap K X c)) ≤
      v (algebraMap X U (algebraMap K X ϖ)) ^ n ↔ ‖algebraMap K C c‖ ≤ ‖algebraMap K C ϖ‖ ^ n)
    (N : β → ℕ) (hπ : ∀ Q, ‖algebraMap K C (π Q)‖ ≤ ‖algebraMap K C ϖ‖ ^ N Q)
    (hτ : ∀ Q, v (algebraMap X U (algebraMap K X ϖ)) ^ N Q < v (algebraMap X U (τ Q))) :
    v (algebraMap X U (∑ Q, x Q)) ≤ 1 := by
  let V : ValuationSubring X := v.valuationSubring.comap (algebraMap X U)
  have hVv (y z : X) : V.valuation y ≤ V.valuation z ↔
      v (algebraMap X U y) ≤ v (algebraMap X U z) := by
    exact (Valuation.isEquiv_valuation_valuationSubring
      (Valuation.comap (algebraMap X U) v)).symm y z
  have hV : ExtendsNorm K C V := fun c ↦ by
    have h1 := hv c 0
    rw [zpow_zero, zpow_zero] at h1
    exact h1
  have hxV (Q : β) : x Q ∈ V := by
    by_contra hlt
    have h1 : 1 ≤ V.valuation (x Q) :=
      (not_le.mp fun h ↦ hlt ((V.valuation_le_one_iff _).mp h)).le
    have h2 := (hVv _ _).mp (hx.exterior V hV Q h1)
    have h3 := (hv (π Q) (N Q)).mpr (by rw [zpow_natCast]; exact hπ Q)
    rw [zpow_natCast] at h3
    exact ((hτ Q).trans_le h2).not_ge h3
  exact sum_mem (S := V) fun Q _ ↦ hxV Q

/-- Evaluate the functions on the cover `E` at the point of `U` given by a valuation (see *The
p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem hasAffineEvaluation_completion {D E B : Type} [Field D] [Algebra K D] [Algebra X D]
    [IsScalarTower K X D] [Field E] [Algebra X E] [CommRing B] [Algebra D B] {ϖ : K} {h : X}
    [MulArchimedean Γ]
    (heval : ∀ (H Γ : Type) [Field H] [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
      [Valued H Γ] [CompleteSpace H] (j : B →+* H),
        (∀ (c : K) (n : ℤ), (Valued.v (j (algebraMap D B (algebraMap K D c))) : Γ) ≤
          Valued.v (j (algebraMap D B (algebraMap K D ϖ))) ^ n ↔
            ‖algebraMap K C c‖ ≤ ‖algebraMap K C ϖ‖ ^ n) →
        (Valued.v (j (algebraMap D B (algebraMap X D h))) : Γ) ≤ 1 →
        letI := (j.comp ((algebraMap D B).comp (algebraMap X D))).toAlgebra
        HasAffineEvaluation X E H)
    (j : B →+* U) (hj : ∀ y, j (algebraMap D B (algebraMap X D y)) = algebraMap X U y)
    (v : Valuation U Γ)
    (hv : ∀ (c : K) (n : ℤ), v (algebraMap X U (algebraMap K X c)) ≤
      v (algebraMap X U (algebraMap K X ϖ)) ^ n ↔ ‖algebraMap K C c‖ ≤ ‖algebraMap K C ϖ‖ ^ n)
    (hh : v (algebraMap X U h) ≤ 1) :
    letI := Valued.mk' v
    letI : Algebra X (UniformSpace.Completion U) :=
      ((algebraMap U (UniformSpace.Completion U)).comp (algebraMap X U)).toAlgebra
    HasAffineEvaluation X E (UniformSpace.Completion U) := by
  let := Valued.mk' v
  let i : U →+* UniformSpace.Completion U := algebraMap U (UniformSpace.Completion U)
  have hi (b : U) : Valued.v (i b) = v b := Valued.valuedCompletion_apply b
  have hmain := heval (UniformSpace.Completion U) Γ (i.comp j) (fun c n ↦ by
    rw [IsScalarTower.algebraMap_apply K X D, IsScalarTower.algebraMap_apply K X D,
      RingHom.comp_apply, RingHom.comp_apply, hj, hj, hi, hi]
    exact hv c n) (by
      rw [RingHom.comp_apply, hj, hi]
      exact hh)
  have hcomp : (i.comp j).comp ((algebraMap D B).comp (algebraMap X D)) =
      i.comp (algebraMap X U) := RingHom.ext fun y ↦ congrArg i (hj y)
  rw [hcomp] at hmain
  exact hmain

end Abstract

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants

/-- The image of a finite algebra in `Ω` is a finite intermediate field containing `D`. -/
theorem exists_intermediateField_range (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D]
    {N : Type} [CommRing N] [Algebra D N] [Module.Finite D N] (j : N →ₐ[D] Ω F) :
    ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
      ∀ x, x ∈ U ↔ ∃ n, j n = x := by
  have hi : ∀ x ∈ j.range, x⁻¹ ∈ j.range := by
    rintro _ ⟨n, rfl⟩
    exact Subalgebra.inv_mem_of_algebraic j.range (x := ⟨_, n, rfl⟩)
      (((Algebra.IsIntegral.isIntegral (R := D) n).map j).isAlgebraic)
  let U' : IntermediateField D (Ω F) := j.range.toIntermediateField hi
  have : Module.Finite D j.range := Module.Finite.range j.toLinearMap
  have : FiniteDimensional D U' := this
  refine ⟨U'.restrictScalars K₀, ?_, fun x hx ↦ U'.algebraMap_mem ⟨x, hx⟩, fun x ↦ Iff.rfl⟩
  exact Module.Finite.trans (R := K₀) D U'

/-- **The patched cover.** Suppose that the cover `E` of the geometric curve is split over the
closed collars `|p|^b ≤ |t|^r ≤ |p|^a`, after pullback to the auxiliary curve of `D`, at all
ramified geometric places. If the collars are deep enough, there is a finite étale cover of the
curve of `D` with field `U` whose points outside the disks have an evaluation of the functions
on the cover `E` (see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_patched_field (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x)
    (S : Set (Place k F)) [Finite S] (hS : S = {P | RamifiesOver E P})
    (t : S → F) (ht : ∀ i : S, i.val.ord (t i) = 1)
    (u : ∀ (i : S) (V : ValuationSubring (Ω F)), LiesOver k F V i.val →
      collarRing (⊥ : IntermediateField K₀ (Ω F)) (algebraMap F K₀ (t i)))
    (hu : ∀ (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val),
      V.valuation (u i V hV : Ω F) < 1)
    (hle : ∀ (D : IntermediateField K₀ (Ω F)) (t : K₀),
      collarRing (⊥ : IntermediateField K₀ (Ω F)) t ≤ collarRing D t) :
    ∃ L : S → ℕ, ∀ N : S → ℕ, L ≤ N →
      ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
        (∀ (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val),
          ∃ ht : algebraMap F K₀ (t i) ≠ 0, ∃ r a b : ℕ, 0 < r ∧ r * N i ≤ a ∧ a < b ∧
            ∀ (A : Type) [NormedCommRing A] [CompleteSpace A]
              (f : collarRing D (algebraMap F K₀ (t i)) →+* A),
              (∀ (x : collarRing D (algebraMap F K₀ (t i))) (n : ℕ),
                (∀ φ : MulRingSeminorm (collarRing D (algebraMap F K₀ (t i))),
                  IsCollarPoint p W D (algebraMap F K₀ (t i)) ht r a b φ →
                    φ (Subring.inclusion (hle D _) (u i V hV)) ≤ 1 / (p : ℝ) →
                      φ x ≤ (1 / (p : ℝ)) ^ n) → ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
              ∃ ι : Type, Finite ι ∧
                letI := (f.comp (Subring.inclusion (hle D _))).toAlgebra
                letI := (Subring.inclusion (hle E (algebraMap F K₀ (t i)))).toAlgebra
                Nonempty ((A ⊗[collarRing (⊥ : IntermediateField K₀ (Ω F))
                  (algebraMap F K₀ (t i))] (collarRing E (algebraMap F K₀ (t i)))) ≃ₐ[A]
                    (ι → A))) →
        ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
          (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
            ∀ x ∈ U, ∀ σ : Gal(Ω F / D), σ • V = V → σ x = x) ∧
          ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
            (v : Valuation U Γ),
            (∀ (x : U) (c : Kbar k F), (x : Ω F) = c → ∀ n : ℤ,
              (v x ≤ v (p : U) ^ n ↔ W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ n)) →
            (∀ i : S, v (p : U) ^ N i < v (algebraMap K₀ U (algebraMap F K₀ (t i)))) →
            letI := Valued.mk' v
            letI : Algebra K₀ (UniformSpace.Completion U) :=
              ((algebraMap U (UniformSpace.Completion U)).comp (algebraMap K₀ U)).toAlgebra
            HasAffineEvaluation K₀ E (UniformSpace.Completion U) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  have := (isCurveFunctionField_of_finite_adjoin hF E).isFunctionField
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (p : Kbar k F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  -- The constants.
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := exists_constants_norm (k := k) p W hW hp
  let : Algebra (Kbar k F) ℂ_[p] := κ.toAlgebra
  have hκp : ‖algebraMap (Kbar k F) ℂ_[p] p‖ = 1 / (p : ℝ) := hκ2
  have hκlt : ‖algebraMap (Kbar k F) ℂ_[p] p‖ < 1 := by
    rw [hκp, div_lt_one (by positivity)]
    exact_mod_cast hp1
  -- The ramified geometric places.
  let β : Type := {Q : WeilCurves.FunctionField.Place (Kbar k F) K₀ // ∃ (i : S)
    (V : ValuationSubring (Ω F)), LiesOver k F V i.val ∧ V.comap (algebraMap K₀ (Ω F)) = Q.1}
  choose i V hV hQ using fun Q : β ↦ Q.2
  let P (Q : β) : WeilCurves.FunctionField.Place (Kbar k F) K₀ := Q.1
  have hP : Function.Injective P := Subtype.val_injective
  let τ (Q : β) : K₀ := algebraMap F K₀ (t (i Q))
  have hmem (Q : β) (x : K₀) : x ∈ (P Q).1 ↔ (x : Ω F) ∈ V Q := by rw [← hQ Q]; rfl
  have ht0 (i : S) : t i ≠ 0 := by
    intro h
    have h1 := ht i
    rw [h, i.val.ord_zero] at h1
    exact zero_ne_one h1
  have hτ0 (Q : β) : τ Q ≠ 0 := by simpa [τ] using ht0 (i Q)
  have htinv (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val) :
      (algebraMap F (Ω F) (t i))⁻¹ ∉ V := by
    rw [← map_inv₀, hV, i.val.ord_inv (ht0 i), ht i]
    simp [ht0 i]
  have hτinv (Q : β) : (τ Q)⁻¹ ∉ (P Q).1 := fun h ↦
    htinv (i Q) (V Q) (hV Q) ((hmem Q _).mp h)
  have hτ (Q : β) : τ Q ∈ (P Q).1.nonunits := ((P Q).1.mem_nonunits_iff_or).mpr (.inr (hτinv Q))
  have : Finite β := by
    have hfin : (⋃ i : S, {Q : WeilCurves.FunctionField.Place (Kbar k F) K₀ |
        Q.ord (algebraMap F K₀ (t i)) ≠ 0}).Finite :=
      Set.finite_iUnion fun i ↦ WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero _
    refine (hfin.subset fun Q hQ ↦ ?_).to_subtype
    let Q' : β := ⟨Q, hQ⟩
    exact Set.mem_iUnion.mpr ⟨i Q', ((P Q').ord_pos_iff.mpr ⟨hτ0 Q', hτ Q'⟩).ne'⟩
  have hβ (R : Place k F) (hR : RamifiesOver E R) (V' : ValuationSubring (Ω F))
      (hV' : LiesOver k F V' R) :
      ∃ Q : β, V'.comap (algebraMap K₀ (Ω F)) = (P Q).1 := by
    obtain ⟨Q, hQ⟩ := exists_place_of_liesOver (L := K₀) hV'
    exact ⟨⟨Q, ⟨R, hS ▸ hR⟩, V', hV', hQ⟩, hQ⟩
  have : Nonempty β := by
    obtain ⟨σ, ⟨V', R, hV', σ', hσ', rfl⟩, x, hx, hne⟩ := hbranch
    obtain ⟨Q, -⟩ := hβ R ⟨V', hV', σ', hσ', x, hx, hne⟩ V' hV'
    exact ⟨Q⟩
  let := Fintype.ofFinite β
  -- The functions that select the disks.
  choose e₀ he₀ using fun Q : β ↦ exists_collarRing_bot_equiv hF (hτ0 Q)
  let υ (Q : β) : K₀ := e₀ Q (u (i Q) (V Q) (hV Q))
  have hυΩ (Q : β) : (υ Q : Ω F) = u (i Q) (V Q) (hV Q) := he₀ Q _
  have hυ (Q : β) : υ Q ∈ (P Q).1.nonunits := by
    rw [(P Q).1.mem_nonunits_iff_or, hmem, or_iff_not_imp_left]
    intro h0 h
    have h1 : (υ Q : Ω F) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
    have h2 := (V Q).valuation_le_one_iff _ |>.mpr h
    have h3 := hu (i Q) (V Q) (hV Q)
    rw [← hυΩ] at h3
    rw [IntermediateField.coe_inv, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).mpr h1)] at h2
    exact h3.not_ge h2
  obtain ⟨L, hL⟩ := exists_isDiskSystem (C := ℂ_[p]) P hP τ υ hτ0 hτ hυ hp0 hκlt
  refine ⟨fun _ ↦ ∑ Q, L Q, fun N hN D _ hsplit ↦ ?_⟩
  have hD := isCurveFunctionField_of_finite_adjoin hF D
  -- The radii.
  choose ht' r a b hr hra hab hcol using fun Q : β ↦ hsplit (i Q) (V Q) (hV Q)
  choose π hπ using fun Q : β ↦ IsAlgClosed.exists_pow_nat_eq ((p : Kbar k F) ^ a Q) (hr Q)
  have hπ0 (Q : β) : π Q ≠ 0 := by
    intro h
    have h1 := hπ Q
    rw [h, zero_pow (hr Q).ne'] at h1
    exact pow_ne_zero _ hp0 h1.symm
  have hπr (Q : β) : ‖algebraMap (Kbar k F) ℂ_[p] (π Q)‖ ^ r Q = (1 / (p : ℝ)) ^ a Q := by
    rw [← norm_pow, ← map_pow, hπ, map_pow, norm_pow, hκp]
  have hπN (Q : β) : ‖algebraMap (Kbar k F) ℂ_[p] (π Q)‖ ≤
      ‖algebraMap (Kbar k F) ℂ_[p] p‖ ^ N (i Q) := by
    refine le_of_pow_le_pow_left₀ (hr Q).ne' (pow_nonneg (norm_nonneg _) _) ?_
    rw [hπr, ← pow_mul, mul_comm, ← hκp]
    exact pow_le_pow_of_le_one (norm_nonneg _) hκlt.le (hra Q)
  obtain ⟨x, hx⟩ := hL π hπ0 fun Q ↦ (hπN Q).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hκlt.le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Q)).trans (hN (i Q))))
  have hcirc (Q : β) : SplitsOnCircle (Kbar k F) ℂ_[p] D E
      (regularRing.of (Set.mem_insert (τ Q) {(τ Q)⁻¹})) (e₀ Q (u (i Q) (V Q) (hV Q))) (π Q)
        (p : Kbar k F) := by
    refine splitsOnCircle_of_collar hF (ht' Q) hκp (fun c n ↦ ?_) D E _ (hυΩ Q) (hab Q) (hπr Q)
      hp1 (fun D ↦ hle D _) (hcol Q)
    have h1 := hκ3 c (-n)
    rw [hκ2, one_div, inv_zpow, zpow_neg, inv_inv] at h1
    exact h1
  let h : K₀ := ∑ Q, x Q
  -- The exterior cover is unramified.
  have hfix (V' : ValuationSubring E)
      (hc : ∀ c : Kbar k F, algebraMap K₀ E (algebraMap (Kbar k F) K₀ c) ∈ V')
      (hh : algebraMap K₀ E h ∈ V') (hne : V' ≠ ⊤) (σ : Gal(E / K₀))
      (h1 : ∀ x : E, σ x ∈ V' ↔ x ∈ V')
      (h2 : ∀ x : V', V'.valuation (σ x.val - x.val) < 1) : σ = 1 := by
    refine eq_one_of_not_ramifiesOver hF E V' hc hne σ h1 h2 fun W' R hW' hWV hR ↦ ?_
    obtain ⟨Q, hQ'⟩ := hβ R hR W' hW'
    refine (hx.sum_mem_iff hP (P Q)).mp ?_ ⟨Q, rfl⟩
    have h3 : algebraMap K₀ E h ∈ W'.comap (algebraMap E (Ω F)) := hWV ▸ hh
    rw [← hQ']
    exact h3
  -- Glue, algebraize and descend.
  obtain ⟨B, _, _, hB, _, heval⟩ := exists_patched_cover (C := ℂ_[p]) (E := E) hD hκ1 hP hx hp0
    hκlt hτinv (fun Q ↦ (e₀ Q (u (i Q) (V Q) (hV Q))).2) hcirc (h := h) rfl hfix
  have := hB.finite
  obtain ⟨j⟩ := OAI.NumberTheory.Transcendence.RZ.Place.nonempty_algHom
    (K := D) (L := Ω F) (A := B)
  obtain ⟨U, hU1, hDU, hU⟩ := exists_intermediateField_range D j
  refine ⟨U, hU1, hDU, fun R V' hV' x hxU σ hσ ↦ ?_, fun Γ _ _ v hv hvt ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := (hU x).mp hxU
    refine apply_eq_of_isEtaleCurveCover hB j V' (fun c ↦ coe_mem_of_liesOver hV' c)
      (fun x hx ↦ exists_sub_mem_nonunits_of_liesOver hF hV' hx) σ (fun x ↦ ?_) n
    have h1 := smul_mem_pointwise_smul_iff (g := σ) (S := V') (x := x)
    rwa [hσ] at h1
  · let jU : B →+* U := j.toRingHom.codRestrict U fun n ↦ (hU _).mpr ⟨n, rfl⟩
    have hvK (c : Kbar k F) (n : ℤ) : v (algebraMap K₀ U (algebraMap (Kbar k F) K₀ c)) ≤
        v (algebraMap K₀ U (algebraMap (Kbar k F) K₀ p)) ^ n ↔
          ‖algebraMap (Kbar k F) ℂ_[p] c‖ ≤ ‖algebraMap (Kbar k F) ℂ_[p] p‖ ^ n := by
      rw [map_natCast, map_natCast]
      exact (hv _ c rfl n).trans (hκ3 c n).symm
    refine hasAffineEvaluation_completion (K := Kbar k F) (C := ℂ_[p]) heval jU
      (fun y ↦ Subtype.ext (j.commutes _)) v hvK
      (hx.valuation_sum_le_one v hvK (fun Q ↦ N (i Q)) hπN fun Q ↦ ?_)
    rw [map_natCast, map_natCast]
    exact hvt (i Q)

end SectionConjecture.Phase2
