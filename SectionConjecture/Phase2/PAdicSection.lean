import SectionConjecture.Inputs.OpenAI
import SectionConjecture.PartI.PointSection
import SectionConjecture.PartI.PointKummer
import SectionConjecture.AbelianVarieties.Local.Recurrence
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Standard.PopStix
import SectionConjecture.Standard.Koenigsmann
import SectionConjecture.Phase2.Coarsening
import SectionConjecture.Phase2.HorizontalSection
import SectionConjecture.Phase2.LocalSection
import SectionConjecture.Phase2.Patching.Main
import SectionConjecture.Phase2.CoverTransfer
import SectionConjecture.Phase2.CollarTransfer
import SectionConjecture.Phase2.CollarSplit
import SectionConjecture.Phase2.BranchPlaces
import SectionConjecture.Phase2.BranchDisks
import SectionConjecture.Phase2.BranchShrinking
import SectionConjecture.Phase2.PointedCollar
import SectionConjecture.Phase2.Patching.SupCompletion
import SectionConjecture.Phase2.ExteriorSheets
import SectionConjecture.Phase2.RationalCollar
import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Phase2.CollarLevel
import SectionConjecture.Phase2.NodeParts
import SectionConjecture.Phase2.StableNodes
import SectionConjecture.Phase2.ExteriorPoint
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Phase2.HorizontalValues
import SectionConjecture.Phase2.RootOfSplit
import SectionConjecture.Phase2.ArbitraryRoots
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Phase 2: the p-adic section conjecture

Proves the input `OpenAIInputs.pAdicSection`. See `blueprint/Phase2.md`.

Every rational place has a point section over any field of characteristic zero
(`exists_pointSection_of_charZero`). The rest of Theorem `thm:section` is its injectivity
(`eq_of_isPointSection_of_pAdic`) and its surjectivity (`exists_isPointSection_of_pAdic`),
which Section 7 of the preprint proves separately.

openai/math has no Lean statement of this theorem at the pinned commit (`Inputs/OpenAI.lean`).
Search it and the other dependencies for the ingredients before proving them.
-/

namespace SectionConjecture.Phase2

open scoped Classical in
/-- Phase 2. **A function with divisor `P - Q` forces `P = Q` in positive genus**, over a
perfect field of constants. Let `Q` be a rational place and `u ∈ F` with `div u = P - Q`. If
the genus of `F/k` is not `0`, then `P = Q`. openai/math, *The p-adic section conjecture*
(6 October 2026), Section 7 (`sec:sections`), last step of the injectivity in Theorem
`thm:section` (`build/sections/07-sections.tex`, lines 185–218).

If `P ≠ Q`, then `u` has a single simple pole, at `Q`: the preprint's degree-one morphism
`X → ℙ¹`. Its powers `1, u, …, u^m` give `ℓ(m Q) ≥ m + 1`, which Riemann–Roch (through
`Curves/Hurwitz.lean`) allows only in genus `0`. `Place.eq_of_ord_eq_single_sub_single` is the
number-field case. -/
theorem eq_of_ord_eq_single_sub_single {k F : Type} [Field k] [PerfectField k] [Field F]
    [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : genus k F ≠ 0) {P Q : Place k F}
    (hQ : Q.IsRational) {u : F}
    (hu : ∀ R : Place k F, R.ord u = (if R = P then 1 else 0) - (if R = Q then 1 else 0)) :
    P = Q := by
  by_contra hPQ
  have huQ : Q.ord u = -1 := by rw [hu, ite_eq_right (Ne.symm hPQ), ite_eq_left rfl]; rfl
  have hu' : ∀ R : Place k F, R ≠ Q → 0 ≤ R.ord u := fun R hR => by
    rw [hu, ite_eq_right hR]; split_ifs <;> omega
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Q.ord_zero] at huQ
    omega
  have htK : Transcendental k u := fun h => by
    obtain ⟨a, rfl⟩ := hF.algClosed u h
    rw [Q.ord_algebraMap] at huQ
    omega
  have hpow : ∀ (R : Place k F) (n : ℕ), R.ord (u ^ n) = n * R.ord u := by
    intro R n
    induction n with
    | zero =>
      have h1 := R.ord_mul (one_ne_zero (α := F)) (one_ne_zero (α := F))
      rw [mul_one] at h1
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ n ih =>
      rw [pow_succ, R.ord_mul (pow_ne_zero n hu0) hu0, ih]
      push_cast
      ring
  -- `ℓ(m Q) ≥ m + 1`.
  have hli : LinearIndependent k (fun n : ℕ => u ^ n) := by
    have := (Polynomial.basisMonomials k).linearIndependent.map'
      (Polynomial.aeval u).toLinearMap
      (LinearMap.ker_eq_bot.mpr ((transcendental_iff_injective).mp htK))
    convert this using 1
    ext n
    simp [Polynomial.coe_basisMonomials]
  have hell : ∀ m : ℕ, m + 1 ≤ Divisor.ell (Finsupp.single Q (m : ℤ) : Divisor k F) := by
    intro m
    have hmemL : ∀ i : Fin (m + 1),
        u ^ (i : ℕ) ∈ Divisor.space (Finsupp.single Q (m : ℤ) : Divisor k F) := by
      intro i
      refine .inr fun R => ?_
      rw [hpow, Finsupp.single_apply]
      by_cases hR : Q = R
      · subst hR
        rw [ite_eq_left rfl, huQ]
        have := i.isLt
        omega
      · rw [ite_eq_right hR, neg_zero]
        exact mul_nonneg (Int.natCast_nonneg _) (hu' R (Ne.symm hR))
    let v : Fin (m + 1) → Divisor.space (Finsupp.single Q (m : ℤ) : Divisor k F) :=
      fun i => ⟨_, hmemL i⟩
    have hv : LinearIndependent k v := by
      apply LinearIndependent.of_comp
        (Divisor.space (Finsupp.single Q (m : ℤ) : Divisor k F)).subtype
      exact hli.comp (fun i : Fin (m + 1) => (i : ℕ)) Fin.val_injective
    have : FiniteDimensional k (Divisor.space (Finsupp.single Q (m : ℤ) : Divisor k F)) := by
      have := hF.isFunctionField
      rw [← Divisor.L_toWC]
      infer_instance
    simpa [Divisor.ell] using hv.fintype_card_le_finrank
  -- Riemann–Roch for a large multiple of `Q` gives genus `0`.
  have := hF.isFunctionField
  have hgen := genus_eq hF
  let m : ℕ := 2 * genus k F
  have hdeg : (Divisor.toWC (Finsupp.single Q (m : ℤ) : Divisor k F)).deg = m := by
    rw [Divisor.deg_toWC, Divisor.deg, Finsupp.sum_single_index (by simp)]
    rw [show Q.degree = 1 from hQ]
    simp
  have hRR := WeilCurves.FunctionField.ell_eq_of_deg_gt
    (A := (Divisor.toWC (Finsupp.single Q (m : ℤ) : Divisor k F))) (by rw [hdeg, ← hgen]; omega)
  rw [Divisor.ell_toWC, hdeg, ← hgen] at hRR
  have := hell m
  omega

/-- Phase 2. Injectivity in the p-adic section conjecture: a Galois section is a point
section for at most one rational place. openai/math, *The p-adic section conjecture*
(6 October 2026), Section 7 (`sec:sections`), proof of the injectivity in Theorem
`thm:section` (`build/sections/07-sections.tex`, lines 185–218).

If `s` is a point section for `a` and `b`, the Abel–Jacobi image of `b` with base point `a`
is divisible in `J(k)`: conjugate sections act alike on the fibres of `[n] : J → J`
(`PointKummer.principal_of_sections_mod_commutator` with `D = ⊥`). Only zero is divisible in
`J(k)` (`AV.Local.eq_zero_of_forall_nsmul`; the preprint uses the open subgroup
`ℤ_p^{g [k : ℚ_p]}` given by the local logarithm).
So `b - a` is principal, and in positive genus `a = b` (`eq_of_ord_eq_single_sub_single`). -/
theorem eq_of_isPointSection_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    {P Q : Place k F} (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection k F P s) (hsQ : IsPointSection k F Q s) : P = Q := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hD (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 k F) ∈ (⊥ : Subgroup (Pi1 k F))) :
      res k F σ = 1 := by
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hσ
    exact MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσ)
  obtain ⟨u, -, hu⟩ := PointKummer.principal_of_sections_mod_commutator hF hP hQ hsP hsQ ⊥ hD
    (fun g => by
      rw [mul_inv_cancel]
      exact one_mem _)
    (fun J x hx => AV.Local.eq_zero_of_forall_nsmul p J x hx)
  refine eq_of_ord_eq_single_sub_single hF (by omega) hQ (u := u) fun R => ?_
  rw [← hu, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

open _root_.ValuationSubring

section CoverTransfer

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **Stable node annuli above a common range of levels**, *The p-adic
section conjecture* (6 October 2026), §4, `lem:etale-collars`,
`lem:stable-edge-root` and `lem:annular-unit`. Near each zero of `t`,
use its order and the valuation of the leading unit to translate a common
deep interval to the local parameter. Choose node annuli by blowups and
apply model domination. The part outside the source node annuli over a
closed interval is compact. Its levels are rational, by the vertex and
smooth tube cases of `lem:etale-collars`.

Over a closed subinterval avoiding these levels, use the common étale
cover extracting roots of the stable edge coordinates. Restrict the
annular factorizations to the disjoint pieces. On the full inverse annulus
use base change from the Laurent polynomials and continuity of evaluation
at each rank-one point. This needs further decomposition. -/
theorem exists_stable_node_data
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (N : ℕ) :
    ∃ (u v : ℝ) (S : Set ℝ), (N : ℝ) ≤ u ∧ u < v ∧
      IsCompact S ∧ (∀ x ∈ S, ∃ q : ℚ, (q : ℝ) = x) ∧
      ∀ r a b : ℕ, 0 < r → a < b →
        Set.Icc ((a : ℝ) / r) ((b : ℝ) / r) ⊆ Set.Ioo u v \ S →
          ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
            (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
              ∀ x ∈ Y, ∃ a : K₀, V.valuation x = V.valuation (a : Ω F)) ∧
            HasNodeData p ℓ W Y t r a b := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨u, v, S, hu, huv, hc, hq, h⟩ :=
    exists_stable_annular_factors p k F hF hg W hW hp hr ℓ hℓ ho hne t ht N
  refine ⟨u, v, S, hu, huv, hc, hq, fun r a b hr0 hab hI ↦ ?_⟩
  obtain ⟨Y, hfin, het, hY⟩ := h r a b hr0 hab hI
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (by simp)
  exact ⟨Y, hfin, het, HasNodeData.of_forall_ringNorm hF hp hr hr0 ht0 hY⟩

/-- **Étale collar roots**, *The p-adic section conjecture* (6 October 2026),
§4, `lem:etale-collars`, `lem:stable-edge-root` and `lem:annular-unit`.
Choose a common sufficiently deep irrational level of the valuation of `t`.
At a zero of multiplicity `d`, subtract the constant unit valuation and
divide by `d` to get an irrational level of the local parameter. After
blowups and model domination, stable node annuli contain the full inverse
image of an interval about this level of `t`. Extract roots there on one
finite étale cover. Choose `r = ℓ * j + 1` so the interval contains a closed
collar with endpoints `a / r` and `b / r` above `N`. Multiply the root by
`t ^ j` and approximate it uniformly by functions regular over the punctured
line for `t ^ r`. This needs further decomposition. -/
theorem exists_etale_collar_root
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (N : ℕ) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ Y, ∃ a : K₀, V.valuation x = V.valuation (a : Ω F)) ∧
      ∃ j : ℕ, HasCollarRoot p W Y (t ^ (ℓ * j + 1)) ℓ ((ℓ * j + 1) * N) := by
  obtain ⟨u, v, S, hu, huv, hc, hq, hnode⟩ :=
    exists_stable_node_data p k F hF hg W hW hp hr ℓ hℓ ho hne t ht N
  obtain ⟨j, a, b, ha, hab, hI⟩ := exists_collar_levels ℓ N hℓ.pos hc hq hu huv
  obtain ⟨Y, hfin, het, hy⟩ := hnode (ℓ * j + 1) a b (Nat.succ_pos _) hab hI
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact ⟨Y, hfin, het, j, hy.hasCollarRoot hℓ.pos ha hab⟩

variable {k F} in
/-- A horizontal ramification index above `P` in *The p-adic section conjecture*,
§3 (`lem:horizontal-closure`). For a finite cover the quotient of the value
groups of `E` and `K₀` is cyclic of order `e`. Precisely the multiples of `e`,
including zero, send every value to a base value by taking powers. -/
def HorizontalIndexAt (E : IntermediateField K₀ (Ω F)) (P : Place k F) (e : ℕ) : Prop :=
  0 < e ∧ ∃ V : ValuationSubring (Ω F), LiesOver k F V P ∧
    ∀ n : ℕ, (∀ x ∈ E, ∃ a : K₀, V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n

section BranchPatching

section ExteriorTransfer

open UniformSpace MonoidWithZeroHom

/-- For the completed residue field in §3, `lem:point-transfer`, an embedding into
a rank-one valued field is continuous for the pulled-back valuation. -/
private theorem continuous_comap_valued {L H Γ : Type} [Field L] [Field H]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] [Valued H Γ] (j : L →+* H) :
    letI := Valued.mk' (Valued.v.comap j)
    Continuous j := by
  let v := Valued.v.comap j
  let := Valued.mk' v
  apply continuous_of_continuousAt_zero j
  intro s hs
  rw [map_zero] at hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  let r : Γ := ValueGroup₀.embedding γ.val
  by_cases h : ∃ y : L, v y ≠ 0 ∧ v y ≤ r
  · obtain ⟨y, hy, hyr⟩ := h
    rw [Filter.mem_map, Valued.mem_nhds_zero]
    refine ⟨Units.mk0 (v.restrict y) (by simpa using hy), fun z hz ↦ hγ ?_⟩
    exact Valued.v.restrict_lt_iff_lt_embedding.mpr ((v.restrict_lt_iff.mp hz).trans_le hyr)
  · have hr : r ≠ 0 := by
      intro hr
      apply γ.ne_zero
      apply ValueGroup₀.embedding_injective
      rw [map_zero]
      exact hr
    have := Valued.discreteTopology_of_forall_lt (K := L) hr
      (fun y hy ↦ lt_of_not_ge fun hle ↦ h ⟨y, hy, hle⟩)
    exact (continuous_of_discreteTopology (f := j)).continuousAt (by rwa [map_zero])

/-- Point transfer in §3, `lem:point-transfer` of *The p-adic section conjecture*.
An affine evaluation over the generic point gives a field embedding in the
completed residue field. Extend the specified embedding of the upper field to
this completion. Its image lies in the closure of that very embedding. -/
theorem exists_embedding_of_exterior_completion {K E L H Γ : Type}
    [Field K] [Field E] [Field L] [Field H] [Algebra K E] [Algebra K L]
    [Algebra.IsAlgebraic K E] [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    [Valued H Γ] [CompleteSpace H] (j : L →+* H)
    (h : letI := Valued.mk' (Valued.v.comap j)
         letI : Algebra K (Completion L) :=
           ((algebraMap L (Completion L)).comp (algebraMap K L)).toAlgebra
         HasAffineEvaluation K E (Completion L)) :
    ∃ g : E →+* H, (∀ a : K, g (algebraMap K E a) = j (algebraMap K L a)) ∧
      ∀ x : E, g x ∈ closure (Set.range j) := by
  let := Valued.mk' (Valued.v.comap j)
  let : Algebra K (Completion L) :=
    ((algebraMap L (Completion L)).comp (algebraMap K L)).toAlgebra
  obtain ⟨f⟩ := HasAffineEvaluation.exists_embedding h
  let J := Completion.extensionHom j (continuous_comap_valued j)
  have hJ (x : L) : J x = j x := Completion.extensionHom_coe j _ x
  have hc : Continuous J := Completion.continuous_extension
  refine ⟨J.comp f.toRingHom, fun a ↦ ?_, fun x ↦ ?_⟩
  · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes]
    exact hJ _
  · change J (f x) ∈ closure (Set.range j)
    refine Completion.induction_on (f x) (isClosed_closure.preimage hc) fun y ↦ ?_
    exact subset_closure ⟨y, (hJ y).symm⟩

end ExteriorTransfer

local notation "B₀" => (⊥ : IntermediateField K₀ (Ω F))

section BranchCollar

variable {p k F}

omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

open scoped TensorProduct
open Polynomial

/-- Pull back functions on the punctured base to the auxiliary cover. -/
noncomputable def collarBaseMap (D : IntermediateField K₀ (Ω F)) (t : K₀) :
    collarRing B₀ t →+* collarRing D t :=
  Subring.inclusion (fun _ hx ↦ ⟨(bot_le : (⊥ : IntermediateField K₀ (Ω F)) ≤ D) hx.1,
    hx.2⟩)

/-- A bound on the part of the closed collar cut out by `|u| ≤ |p|` in
§3, `prop:patching`. The restriction map to the corresponding affinoid
algebra with the supremum norm satisfies this bound. -/
def IsBranchCollarBounded (p : ℕ) (W : ValuationSubring (Ω F))
    (D : IntermediateField K₀ (Ω F)) (t : K₀) (ht : t ≠ 0) (u : collarRing B₀ t)
    (r a b : ℕ) {A : Type} [NormedCommRing A] (f : collarRing D t →+* A) : Prop :=
  ∀ (x : collarRing D t) (n : ℕ),
    (∀ φ : MulRingSeminorm (collarRing D t), IsCollarPoint p W D t ht r a b φ →
      φ (collarBaseMap D t u) ≤ 1 / (p : ℝ) → φ x ≤ (1 / (p : ℝ)) ^ n) →
      ‖f x‖ ≤ (1 / (p : ℝ)) ^ n

/-- A point of the inverse image of a branch collar restricts to a point
of the base collar. Thus its norm test also applies to base functions. -/
theorem IsBranchCollarBounded.restrict {W : ValuationSubring (Ω F)}
    {D : IntermediateField K₀ (Ω F)} {t : K₀} {ht : t ≠ 0} {u : collarRing B₀ t}
    {r a b : ℕ} {A : Type} [NormedCommRing A] {f : collarRing D t →+* A}
    (h : IsBranchCollarBounded p W D t ht u r a b f) :
    IsBranchCollarBounded p W B₀ t ht u r a b (f.comp (collarBaseMap D t)) := by
  intro x n hx
  let i := collarBaseMap D t
  refine h (i x) n fun φ hφ hu ↦ ?_
  let ψ : MulRingSeminorm (collarRing B₀ t) :=
    { toFun := fun z ↦ φ (i z)
      map_zero' := φ.map_zero'
      map_one' := φ.map_one'
      map_mul' := fun y z ↦ φ.map_mul' (i y) (i z)
      add_le' := fun y z ↦ φ.add_le' (i y) (i z)
      neg' := fun y ↦ φ.neg' (i y) }
  exact hx ψ ⟨fun y z ↦ hφ.1 (i y) (i z), fun z ↦ hφ.2.1 (i z), hφ.2.2⟩ hu

/-- The selected branch collar in §3 (`prop:patching`) of *The p-adic section
conjecture* admits a supremum completion. The full collar already bounds every
regular function, including at the seminorms with a kernel. -/
theorem exists_branch_supCompletion {p : ℕ} [Fact p.Prime] [CharZero k]
    (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    {t : K₀} (ht : t ≠ 0) (htK : (t : Ω F) ∉ Kbar k F)
    (u : collarRing B₀ t) (r a b : ℕ) (hr0 : 0 < r) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (f : collarRing B₀ t →+* A),
      Standard.IsSupCompletion
        {φ | IsCollarPoint p W B₀ t ht r a b φ ∧ φ (collarBaseMap B₀ t u) ≤ 1 / (p : ℝ)} f := by
  apply exists_isSupCompletion
  intro x
  obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem_of_constants_bounded hF
    (a := a) (b := b) hr0 W hp (fun c => exists_mul_pow_mem_of_isCoatom hr hp c) x
  refine ⟨(p : ℝ) ^ n, ?_⟩
  rintro _ ⟨φ, ⟨hφ, -⟩, rfl⟩
  let z : collarRing B₀ t := (p : collarRing B₀ t) ^ n * x
  have hz : φ z ≤ 1 := by
    simpa only [pow_zero] using
      collarPoint_le_of_valuation_bounds hF hp hr ht htK hr0 z 0
        (fun V hV hc hl hu => by
          change V.valuation ((p : Ω F) ^ n * (x : Ω F)) ≤ _
          simpa only [pow_zero] using (V.valuation_le_one_iff _).mpr (hn V hV hc hl hu)) φ hφ
  let c : Kbar k F := (p : Kbar k F)⁻¹
  let q : collarRing B₀ t := ⟨(c : Ω F),
    laurent_mem_collarRing B₀ ht (Subalgebra.algebraMap_mem _ c)⟩
  have hq : φ q ≤ (p : ℝ) := by
    have hc : W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ (-(1 : ℤ)) := by
      change W.valuation ((p : Ω F)⁻¹) ≤ W.valuation (p : Ω F) ^ (-(1 : ℤ))
      rw [map_inv₀, zpow_neg, zpow_one]
    simpa only [zpow_one] using (hφ.2.1 q c rfl 1).mpr hc
  have hp0 : (p : Ω F) ≠ 0 := by
    intro h
    apply hp
    rw [h, inv_zero]
    exact W.zero_mem
  have hqp : q * (p : collarRing B₀ t) = 1 := by
    apply Subtype.ext
    exact inv_mul_cancel₀ hp0
  have hqz : q ^ n * z = x := by
    rw [show z = (p : collarRing B₀ t) ^ n * x from rfl, ← mul_assoc, ← mul_pow,
      hqp, one_pow, one_mul]
  calc
    φ x = φ q ^ n * φ z := by rw [← hqz, map_mul, map_pow]
    _ ≤ φ q ^ n * 1 := mul_le_mul_of_nonneg_left hz (pow_nonneg (apply_nonneg φ q) n)
    _ ≤ (p : ℝ) ^ n := by
      rw [mul_one]
      exact pow_le_pow_left₀ (apply_nonneg φ q) hq n

/-- A map bounded on the part of the collar selected by `u` factors through its
supremum completion (§3, `lem:local-normal-form`). Bounds at the integer powers
of `1 / p` suffice for continuity at zero. -/
theorem IsBranchCollarBounded.factor {p : ℕ} [Fact p.Prime] {W : ValuationSubring (Ω F)}
    {t : K₀} {ht : t ≠ 0} {u : collarRing B₀ t} {r a b : ℕ}
    {A B : Type} [NormedCommRing A] [NormedCommRing B] [CompleteSpace B]
    {f : collarRing B₀ t →+* A} {g : collarRing B₀ t →+* B}
    (hg : IsBranchCollarBounded p W B₀ t ht u r a b g)
    (hf : Standard.IsSupCompletion {φ | IsCollarPoint p W B₀ t ht r a b φ ∧
        φ (collarBaseMap B₀ t u) ≤ 1 / (p : ℝ)} f) :
    ∃ G : A →+* B, G.comp f = g := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < 1 / (p : ℝ) := by positivity
  obtain ⟨G, -, hG⟩ := exists_extend_of_denseRange hf.denseRange g fun s hs ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show 1 / (p : ℝ) < 1 by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ hp)
    refine ⟨(1 / (p : ℝ)) ^ n, pow_pos hpos _, fun x hx ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hg x n fun φ hφ hu ↦
      (hf.le_norm (φ := φ) ⟨hφ, hu⟩ x).trans hx.le) hn
  exact ⟨G, RingHom.ext hG⟩

/-- The pullback of the cover of `E` to an algebra `A` over the punctured base
has model `T`. This is the finite algebra to be trivialized in §3, `prop:patching`. -/
def IsCollarPullback (E : IntermediateField K₀ (Ω F)) (t : K₀)
    {A : Type} [CommRing A] (f : collarRing B₀ t →+* A)
    (T : Type) [CommRing T] [Algebra A T] : Prop :=
  letI := f.toAlgebra
  letI := (collarBaseMap E t).toAlgebra
  Nonempty ((A ⊗[collarRing B₀ t] (collarRing E t)) ≃ₐ[A] T)

private noncomputable def adjoinRootBaseChange {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (p : A[X]) :
    B ⊗[A] AdjoinRoot p ≃ₐ[B] AdjoinRoot (p.map (algebraMap A B)) := by
  let q : (B ⊗[A] A)[X] := p.map Algebra.TensorProduct.includeRight.toRingHom
  refine (AdjoinRoot.tensorAlgEquiv p q rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid A B B) q
      (p.map (algebraMap A B)) ?_)
  apply Associated.of_eq
  dsimp [q]
  rw [Polynomial.map_map]
  congr 1
  ext a
  simp [Algebra.smul_def]

/-- The power equations for a finite product of collar factors persist under
extension of scalars. This is the base-change step for the local normal form
in §3, `lem:local-normal-form` of *The p-adic section conjecture*. -/
theorem IsCollarPullback.map_pow {E : IntermediateField K₀ (Ω F)} {t : K₀}
    {A B : Type} [CommRing A] [CommRing B]
    (f : collarRing B₀ t →+* A) (g : A →+* B) (x : collarRing B₀ t)
    {s : ℕ} (e : Fin s → ℕ)
    (h : IsCollarPullback E t f (∀ j, AdjoinRoot ((X : A[X]) ^ e j - C (f x)))) :
    IsCollarPullback E t (g.comp f) (∀ j, AdjoinRoot ((X : B[X]) ^ e j - C (g.comp f x))) := by
  let R := collarRing B₀ t
  let S := collarRing E t
  let : Algebra R A := f.toAlgebra
  let : Algebra R B := (g.comp f).toAlgebra
  let : Algebra R S := (collarBaseMap E t).toAlgebra
  let : Algebra A B := g.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let P (j : Fin s) : A[X] := (X : A[X]) ^ e j - C (f x)
  obtain ⟨d⟩ := h
  refine ⟨(Algebra.TensorProduct.cancelBaseChange R A B B S).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) d).trans
    ((Algebra.TensorProduct.piRight A B B (fun j ↦ AdjoinRoot (P j))).trans
      (AlgEquiv.piCongrRight fun j ↦ ?_)))⟩
  have hp : (P j).map (algebraMap A B) = (X : B[X]) ^ e j - C (g.comp f x) := by
    change (P j).map g = _
    simp [P]
  exact (adjoinRootBaseChange (P j)).trans (AdjoinRoot.algEquivOfEq B _ _ hp)

/-- On each sufficiently deep closed collar in the indicated branch disk
the full pullback has the local equations of §3, `lem:local-normal-form`.
The profile `e` is fixed before choosing the auxiliary field or the collar. -/
def HasBranchNormalForm (p : ℕ) (W : ValuationSubring (Ω F))
    (E : IntermediateField K₀ (Ω F)) (t : K₀) (u : collarRing B₀ t) (N : ℕ)
    {s : ℕ} (e : Fin s → ℕ) : Prop :=
  ∀ (ht : t ≠ 0) (r a b : ℕ), 0 < r → r * N ≤ a → a < b →
    ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing B₀ t →+* A),
      IsBranchCollarBounded p W B₀ t ht u r a b f →
        IsCollarPullback E t f (∀ j, AdjoinRoot ((X : A[X]) ^ e j -
          Polynomial.C (f (collarUnit B₀ t ht : collarRing B₀ t))))

/-- Triviality on the whole inverse image of one closed collar, as used
to glue finite covers in §3, `prop:patching`. -/
def HasTrivialBranchCollar (p : ℕ) (W : ValuationSubring (Ω F))
    (E D : IntermediateField K₀ (Ω F)) (t : K₀) (u : collarRing B₀ t) (N : ℕ) : Prop :=
  ∃ ht : t ≠ 0, ∃ r a b : ℕ, 0 < r ∧ r * N ≤ a ∧ a < b ∧
    ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing D t →+* A),
      IsBranchCollarBounded p W D t ht u r a b f →
        ∃ ι : Type, Finite ι ∧ IsCollarPullback E t (f.comp (collarBaseMap D t)) (ι → A)

/-- In §3, `prop:patching`, restrict the splitting to one branch disk and
compose it with the local normal form. All local factors are trivialized
on the same collar, including when some index is divisible by `p`. -/
theorem HasBranchNormalForm.trivialize [CharZero k] {W : ValuationSubring (Ω F)}
    {E D : IntermediateField K₀ (Ω F)} {t : K₀} {u : collarRing B₀ t}
    {M N s : ℕ} {e : Fin s → ℕ} (h : HasBranchNormalForm p W E t u M e)
    (hMN : M ≤ N) (he : ∀ i, 0 < e i)
    (hs : SplitsOnSpectralCollar p W D t N e) :
    HasTrivialBranchCollar p W E D t u N := by
  obtain ⟨ht, r, hr, a, b, ha, hab, hs⟩ := hs
  refine ⟨ht, r, a, b, hr, ha, hab, ?_⟩
  intro A _ _ f hf
  let i : Kbar k F →+* collarRing D t :=
    (algebraMap (Kbar k F) (Ω F)).codRestrict (collarRing D t) fun c ↦
      ⟨D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.property⟩,
        fun _ _ hv _ ↦ coe_mem_of_liesOver hv c⟩
  let : Algebra (Kbar k F) A := (f.comp i).toAlgebra
  let : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  obtain ⟨split⟩ := hs (Kbar k F) A f fun x n hx ↦
    hf x n fun φ hφ _ ↦ hx φ hφ
  let : ∀ j, NeZero (e j) := fun j ↦ ⟨(he j).ne'⟩
  refine ⟨Σ j, rootsOfUnity (e j) (Kbar k F), inferInstance, ?_⟩
  obtain ⟨normal⟩ := h ht r a b hr ((Nat.mul_le_mul_left r hMN).trans ha) hab A _ hf.restrict
  exact ⟨normal.trans split⟩

end BranchCollar

open scoped Pointwise in
variable {k F} in
/-- At a horizontal place an étale upper cover has the same values as the
auxiliary curve (§3, `lem:horizontal-closure`). The residue field is already
algebraically closed, so the whole relative decomposition group fixes the
upper field. Approximate each nonzero element on its open constant-value set. -/
theorem exists_same_value_of_relative_decomposition_fixed [CharZero k]
    (hF : IsCurveFunctionField k F) {D : IntermediateField K₀ (Ω F)}
    {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P)
    {x : Ω F} (hfix : ∀ σ : Gal(Ω F / D), σ • V = V → σ x = x) :
    ∃ y ∈ D, V.valuation x = V.valuation y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, D.zero_mem, rfl⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let : IsAlgClosure D (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K₀) D⟩
  let : IsScalarTower F D (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hn : ∃ z : D, algebraMap D (Ω F) z ∉ V := by
    obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
    refine ⟨algebraMap F D u⁻¹, ?_⟩
    rw [← IsScalarTower.algebraMap_apply F D (Ω F), hV, P.ord_inv hu0, hu]
    simp [hu0]
  let := Valued.mk' V.valuation
  have hcl := mem_closure_of_decomposition_fixed V (isCoatom_of_liesOver hF hV) hn x hfix
  have hopen := Valued.locally_const ((Valuation.ne_zero_iff V.valuation).mpr hx)
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hopen
  exact ⟨y, y.property, Eq.symm hy⟩

open Polynomial in
variable {k F} in
/-- **Pointed algebraic neighbourhood of a branch**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`. On the punctured chart, use coefficients
regular at the chosen point. The residue conditions specify the simple root zero of
`G` and an open neighbourhood `D ≠ 0` of that root. After adjoining the root and
inverting `D`, the cover is a product of the indicated power maps.

In the preprint, the cover has this form over a small analytic disk about the point.
Here a finite extension of the function field of the chart replaces the disk: over it,
the cover is generated by an `e`-th root of the parameter (`exists_pointed_root`).
The polynomial `D` is a constant. `exists_pointed_collar_presentation` states the
residue conditions with the valuation of `V`. -/
theorem exists_pointed_power_presentation [CharZero k] (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (P : Place k F) (t : F) (ht : P.ord t = 1)
    (V : ValuationSubring (Ω F)) (hV : LiesOver k F V P)
    (e : ℕ) (he : 0 < e)
    (hindex : ∀ n : ℕ, (∀ x ∈ E, ∃ a : K₀,
      V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n) :
    let T := algebraMap F K₀ t
    let R := collarRing B₀ T
    let S := V.toSubring.comap R.subtype
    let i : S →+* V := (R.subtype.comp S.subtype).codRestrict V.toSubring fun x ↦ x.property
    let g := (IsLocalRing.residue V).comp i
    ∃ (s : ℕ) (G D : S[X]), g (G.coeff 0) = 0 ∧ g (G.coeff 1) = 1 ∧ g (D.coeff 0) = 1 ∧
      let H := G.map S.subtype
      let d := AdjoinRoot.mk H (D.map S.subtype)
      let j := (algebraMap (AdjoinRoot H) (Localization.Away d)).comp (AdjoinRoot.of H)
      ∀ hT : T ≠ 0, IsCollarPullback E T j (Fin s →
        AdjoinRoot ((X : (Localization.Away d)[X]) ^ e - C (j (collarUnit B₀ T hT : R)))) := by
  intro T R S i g
  obtain ⟨s, G, d, h0, h1, hd, h⟩ :=
    exists_pointed_collar_presentation hF E ht hV he hindex (collarBaseMap E T) fun _ ↦ rfl
  have hg0 (x : S) : g x = 0 ↔ V.valuation ((x : R) : Ω F) < 1 :=
    (IsLocalRing.residue_eq_zero_iff (i x)).trans (V.valuation_lt_one_iff (i x))
  have hg1 (x : S) : g x = 1 ↔ V.valuation (((x : R) : Ω F) - 1) < 1 := by
    rw [← sub_eq_zero, ← map_one g, ← map_sub, hg0]
    rfl
  refine ⟨s, G, C d, (hg0 _).mpr h0, (hg1 _).mpr h1, by rwa [coeff_C_zero, hg1], ?_⟩
  intro H D j hT
  let : Algebra R (Localization.Away D) := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := R) (S := AdjoinRoot H) (A := Localization.Away D)
    fun _ ↦ rfl
  exact h hT H D rfl (by simp [D]) (Localization.Away D)

open Polynomial in
/-- **Power equations on a single branch disk**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`. Here `u` already separates the chosen
geometric zero from all other zeros of `t`, and `e` is the index of the value groups
at this prolongation. Only the supremum completion of the selected collar is needed.

Lift the simple residue root in `exists_pointed_power_presentation` to the supremum
completion on every sufficiently deep collar. The resulting map from the localized
algebra specializes the power equations by base change. -/
theorem exists_power_equations_on_branch_disk
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (P : Place k F) (t : F) (ht : P.ord t = 1)
    (V : ValuationSubring (Ω F)) (hV : LiesOver k F V P)
    (u : collarRing B₀ (algebraMap F K₀ t)) (hu : V.valuation (u : Ω F) < 1)
    (hsep : ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
      V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
      V'.comap (algebraMap K₀ (Ω F)) ≠ V.comap (algebraMap K₀ (Ω F)) →
      V'.valuation ((u : Ω F) - 1) < 1)
    (e : ℕ) (he : 0 < e)
    (hindex : ∀ n : ℕ, (∀ x ∈ E, ∃ a : K₀,
      V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n) :
    let T := algebraMap F K₀ t
    ∃ M s : ℕ, ∀ (hT : T ≠ 0) (r a b : ℕ), 0 < r → r * M ≤ a → a < b →
        ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing B₀ T →+* A),
          Standard.IsSupCompletion {φ | IsCollarPoint p W B₀ T hT r a b φ ∧
            φ (collarBaseMap B₀ T u) ≤ 1 / (p : ℝ)} f →
          IsCollarPullback E T f (Fin s → AdjoinRoot ((X : A[X]) ^ e -
            C (f (collarUnit B₀ T hT : collarRing B₀ T)))) := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let T := algebraMap F K₀ t
  let R := collarRing B₀ T
  let S := V.toSubring.comap R.subtype
  let i : S →+* V := (R.subtype.comp S.subtype).codRestrict V.toSubring fun x ↦ x.property
  let g := (IsLocalRing.residue V).comp i
  have hg (x : S) (hx : g x = 0) : V.valuation (S.subtype x : Ω F) < 1 :=
    (V.valuation_lt_one_iff (i x)).mp ((IsLocalRing.residue_eq_zero_iff _).mp hx)
  obtain ⟨s, G, D, h₀, h₁, hD, hsplit⟩ :=
    exists_pointed_power_presentation hF E P t ht V hV e he hindex
  obtain ⟨M, hM⟩ := exists_simple_root_on_branch hF hp hr ht u hu hsep
    S.subtype g hg G D h₀ h₁ hD
  refine ⟨M, s, fun hT r a b hr0 ha _ A _ _ f hf ↦ ?_⟩
  obtain ⟨w, hw, hDw⟩ := hM hT r a b hr0 ha A f hf
  let H := G.map S.subtype
  let d := AdjoinRoot.mk H (D.map S.subtype)
  let j := (algebraMap (AdjoinRoot H) (Localization.Away d)).comp (AdjoinRoot.of H)
  have heval : H.eval₂ f w = 0 := by
    unfold H
    rw [eval₂_map]
    exact hw
  let q := AdjoinRoot.lift f w heval
  have hd : IsUnit (q d) := by
    unfold q d
    rw [AdjoinRoot.lift_mk, eval₂_map]
    exact hDw
  let l : Localization.Away d →+* A := IsLocalization.Away.lift d hd
  have hl : l.comp j = f := by
    unfold l j
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp,
      AdjoinRoot.lift_comp_of]
  have h := IsCollarPullback.map_pow j l (collarUnit B₀ T hT) (fun _ : Fin s ↦ e) (hsplit hT)
  rw [hl] at h
  exact h

/-- **Local equations on branch collars**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`. For each geometric point
above `P`, use a function `u` regular away from the poles of `t`, zero at
that point and one at the other zeros of `t`. For sufficiently deep levels
the test `|u| ≤ |p|` selects just that disk. Take a common depth over the
finitely many geometric points above `P`.

Constant extension preserves the parameter. After extracting the unit
roots in the disk coordinates, the local equations are `Z ^ e = t`.
The indices are the orders of the cyclic quotients of horizontal value
groups. On each closed collar the equations persist after scalar extension
along any map continuous for its supremum norm. The single-disk calculation is
`exists_power_equations_on_branch_disk`. -/
theorem exists_branch_normal_form
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (P : Place k F) (t : F) (ht : P.ord t = 1) :
    ∃ M : ℕ, ∀ V : ValuationSubring (Ω F), LiesOver k F V P →
      ∃ u : collarRing B₀ (algebraMap F K₀ t), V.valuation (u : Ω F) < 1 ∧
        ∃ (s : ℕ) (e : Fin s → ℕ), (∀ j, HorizontalIndexAt E P (e j)) ∧
          HasBranchNormalForm p W E (algebraMap F K₀ t) u M e := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let T := algebraMap F K₀ t
  let R (u : collarRing B₀ T) (M : ℕ) :=
    ∃ (s : ℕ) (e : Fin s → ℕ), (∀ j, HorizontalIndexAt E P (e j)) ∧
      HasBranchNormalForm p W E T u M e
  have hm (u : collarRing B₀ T) : Monotone (R u) := by
    rintro M N hMN ⟨s, e, he, h⟩
    exact ⟨s, e, he, fun hT r a b hr0 ha hab ↦
      h hT r a b hr0 ((Nat.mul_le_mul_left r hMN).trans ha) hab⟩
  apply exists_uniform_branch_depth P (fun u : collarRing B₀ T ↦ (u : Ω F)) R hm
  intro V hV
  obtain ⟨u, hu, hsep⟩ := exists_branch_selector hF ht hV
  obtain ⟨e, he, hindex⟩ := exists_horizontal_index_at hF E hV
  obtain ⟨M, s, hpow⟩ :=
    exists_power_equations_on_branch_disk p k F hF W hW hp hr E P t ht V hV u hu hsep e he hindex
  refine ⟨u, M, hu, s, fun _ ↦ e, fun _ ↦ ⟨he, V, hV, hindex⟩, ?_⟩
  intro hT r a b hr0 ha hab B _ _ g hg
  have htK : (T : Ω F) ∉ Kbar k F := algebraMap_notMem_Kbar_of_ord_eq_one hF ht
  obtain ⟨A, _, _, f, hf⟩ := exists_branch_supCompletion hF hp hr hT htK u r a b hr0
  obtain ⟨G, rfl⟩ := hg.factor hf
  exact IsCollarPullback.map_pow f G (collarUnit B₀ T hT) (fun _ : Fin s ↦ e)
    (hpow hT r a b hr0 ha hab A f hf)

open scoped Pointwise in
/-- **Glue over trivialized overlaps and descend the upper cover**, *The p-adic
section conjecture* (6 October 2026), §3, `prop:patching`, §4, `prop:first-stage`
and §6, `sec:realization`. Choose a prolongation for each geometric point over
the finite branch locus. Shrink disjoint disks there until `|u| ≤ |p|` holds.
The trivialization on the closed collar restricts to the open overlap.

Glue the exterior pullback to the trivial inner covers, algebraize by proper
analytic GAGA and descend a connected finite étale component over the curve
of `D` (SGA 1, Exposé X, Corollary 1.8). At every horizontal valuation the
relative decomposition group acts trivially. Evaluate the exterior projection
on an affine chart in the completed residue field of each exterior point.
Only the upper cover is descended.

The proof is in `Phase2/Patching`. It uses the two theorems quoted here: rigid gluing
with GAGA (`Standard.exists_etaleCurveCover_of_gluing`) and the descent of covers
(`Standard.exists_descent_etaleCurveCover`). -/
theorem exists_patched_cover_of_trivial_branch_collars
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x)
    (S : Set (Place k F)) [Finite S] (hS : S = {P | RamifiesOver E P})
    (t : S → F) (ht : ∀ i : S, i.val.ord (t i) = 1)
    (u : ∀ (i : S) (V : ValuationSubring (Ω F)), LiesOver k F V i.val →
      collarRing B₀ (algebraMap F K₀ (t i)))
    (hu : ∀ (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val),
      V.valuation (u i V hV : Ω F) < 1) :
    ∃ L : S → ℕ, ∀ N : S → ℕ, L ≤ N →
      ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
        (∀ (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val),
          HasTrivialBranchCollar p W E D (algebraMap F K₀ (t i)) (u i V hV) (N i)) →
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
            HasAffineEvaluation K₀ E (UniformSpace.Completion U) :=
  exists_patched_field p hF W hW hp E hbranch S hS t ht u hu
    fun _ _ _ hx ↦ ⟨bot_le (α := IntermediateField K₀ (Ω F)) hx.1, hx.2⟩

end BranchPatching

/-- **The exterior of the branch disks after patching, tested at all points**, *The p-adic
section conjecture* (6 October 2026), §3, `lem:local-normal-form`, `prop:patching`,
`lem:point-transfer` and §4, `prop:first-stage`. For every `N ≥ N₀`, the disks `|t| < |p|^N`
about the geometric points above each place in `S` are disjoint disks of
`lem:local-normal-form`. The depth `N₀` depends only on `E`, `t` and the absolute value on the
algebraic constants, not on a point of the curve.

Glue the pullback of the cover of `E` over the exterior to trivial covers of the inner disks
along the split collars (`prop:patching`). Algebraize, take a connected component, and descend
it over the auxiliary curve of `D` (SGA 1, Exposé X, Corollary 1.8, as in `prop:first-stage`).
Its horizontal value groups are those of `D`. An `H`-valued point of the upper curve outside
the disks `|t| ≤ |p|^N` maps by the exterior analytic map to an `H`-valued point of the cover
of `E` over the same point of the base, landing in the completed residue field, that is in the
closure of the image (`lem:point-transfer`). The coefficient field `H` is any complete field
of rank one whose absolute value restricts to the chosen one on the algebraic constants.
Use the common depth for the local equations and the disjoint disks. Restrict the
spectral splitting to each chosen collar and compose it with the local equations by
`HasBranchNormalForm.trivialize`. Apply the gluing result, then transfer the evaluation
to `H` by `exists_embedding_of_exterior_completion`. -/
theorem exists_exterior_points_of_spectral_splits
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x)
    (S : Set (Place k F)) [Finite S] (hS : S = {P | RamifiesOver E P})
    (t : S → F) (ht : ∀ i : S, i.val.ord (t i) = 1) :
    ∃ N₀ : S → ℕ, ∀ N : S → ℕ, N₀ ≤ N →
      ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
        (∀ (i : S) (s : ℕ) (e : Fin s → ℕ), (∀ j, HorizontalIndexAt E i.val (e j)) →
          SplitsOnSpectralCollar p W D (algebraMap F K₀ (t i)) (N i) e) →
        ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
          (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
            ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
          ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
            (H : Type) [Field H] [Valued H Γ] [CompleteSpace H] (j : U →+* H),
            (∀ (x : U) (c : Kbar k F), (x : Ω F) = c → ∀ n : ℤ,
              (Valued.v (j x) ≤ Valued.v (p : H) ^ n ↔
                W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ n)) →
            (∀ i : S, Valued.v (p : H) ^ N i <
              Valued.v (j (algebraMap K₀ U (algebraMap F K₀ (t i))))) →
            ∃ g : E →+* H, (∀ a : K₀, g (algebraMap K₀ E a) = j (algebraMap K₀ U a)) ∧
              ∀ x : E, g x ∈ closure (Set.range j) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  choose M u hu s e he hnormal using fun i : S ↦
    exists_branch_normal_form p k F hF W hW hp hr E i.val (t i) (ht i)
  obtain ⟨L, hglue⟩ :=
    exists_patched_cover_of_trivial_branch_collars p k F hF W hW hp hr E hbranch S hS t ht u hu
  refine ⟨M ⊔ L, fun N hN D hD hsplit ↦ ?_⟩
  obtain ⟨hM, hL⟩ := sup_le_iff.mp hN
  have htriv (i : S) (V : ValuationSubring (Ω F)) (hV : LiesOver k F V i.val) :=
    (hnormal i V hV).trivialize (hM i) (fun j ↦ (he i V hV j).1)
      (hsplit i (s i V hV) (e i V hV) (he i V hV))
  obtain ⟨U, hfin, hDU, hfix, hpt⟩ := hglue N hL D hD htriv
  refine ⟨U, hfin, hDU, fun P V hV x hx ↦
    exists_same_value_of_relative_decomposition_fixed hF hV (hfix P V hV x hx), ?_⟩
  intro Γ _ _ H _ _ _ j hc ht'
  apply exists_embedding_of_exterior_completion (K := K₀) j
  apply hpt Γ (Valued.v.comap j)
  · intro x c hxc n
    simp only [Valuation.comap_apply, map_natCast]
    exact hc x c hxc n
  · intro i
    simp only [Valuation.comap_apply, map_natCast]
    exact ht' i

/-- **Exterior evaluations from split collars, tested at all points**, *The p-adic section
conjecture* (6 October 2026), §3, `lem:local-normal-form`, `prop:patching`,
`lem:point-transfer` and §4, `prop:first-stage`. This is
`exists_exterior_evaluations_of_rational_splits` after its norm test. The splitting is
assumed only for complete algebras bounded by the supremum over all points of the full
preimage of the closed collar (`IsCollarPoint`). The affinoid algebra of that preimage
with its supremum norm is such an algebra; it carries the overlap in `prop:patching`.

Geometric inertia lifts to a prolongation above a place in `S`. Extending constants
preserves its parameter, so choose one depth for all branch disks above that place,
disjoint from each other and the fixed point. Restrict the product splitting to the open
interior in each branch disk and glue the exterior pullback to trivial inner covers.
Algebraize and descend a connected finite étale component over the auxiliary curve as in
§6 (`sec:realization`). This preserves horizontal value groups. For each embedding of the
upper field, evaluate the exterior map on affine charts in the completion of its image.
This needs further decomposition. -/
theorem exists_exterior_evaluations_of_spectral_splits
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x)
    (S : Set (Place k F)) [Finite S] (hS : S = {P | RamifiesOver E P})
    (t : S → F) (ht : ∀ i : S, i.val.ord (t i) = 1) :
    ∃ N : S → ℕ,
      ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
        (∀ (i : S) (s : ℕ) (e : Fin s → ℕ), (∀ j, HorizontalIndexAt E i.val (e j)) →
          SplitsOnSpectralCollar p W D (algebraMap F K₀ (t i)) (N i) e) →
        ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
          (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
            ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
          (letI := Valued.mk' W.valuation
           letI : Algebra K₀ (UniformSpace.Completion (Ω F)) :=
             ((algebraMap (Ω F) (UniformSpace.Completion (Ω F))).comp
               (algebraMap K₀ (Ω F))).toAlgebra
           ∀ i : U →ₐ[K₀] Ω F, HasAffineEvaluation K₀ E (completionClosure i.fieldRange)) := by
  obtain ⟨N₀, hcore⟩ :=
    exists_exterior_points_of_spectral_splits p k F hF W hW hp hr E hbranch S hS t ht
  have hp1 : W.valuation (p : Ω F) < 1 := by
    have hpW : (p : Ω F) ∈ W := natCast_mem W p
    refine lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr hpW) fun h ↦ hp ?_
    rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]
  have ht0 (i : S) : ((algebraMap F K₀ (t i) : K₀) : Ω F) ≠ 0 := fun h ↦
    algebraMap_notMem_Kbar_of_ord_eq_one hF (ht i) <| by
      rw [show algebraMap F (Ω F) (t i) = 0 from h]
      exact zero_mem _
  choose M hM using fun i ↦ exists_pow_lt_valuation_of_isCoatom hr hp1 (ht0 i)
  refine ⟨N₀ ⊔ M, fun D hD hsplit ↦ ?_⟩
  obtain ⟨U, hfin, hDU, hunr, hpt⟩ := hcore (N₀ ⊔ M) le_sup_left D hD hsplit
  refine ⟨U, hfin, hDU, hunr, ?_⟩
  let := Valued.mk' W.valuation
  let : Algebra K₀ (UniformSpace.Completion (Ω F)) :=
    ((algebraMap (Ω F) (UniformSpace.Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  have := mulArchimedean_valueGroup_of_isCoatom W hr
  intro i
  let j : U →+* UniformSpace.Completion (Ω F) :=
    (algebraMap (Ω F) (UniformSpace.Completion (Ω F))).comp (i : U →+* Ω F)
  have hv (x : U) : Valued.v (j x) = W.valuation (i x) := Valued.valuedCompletion_apply _
  have hvp : Valued.v (p : UniformSpace.Completion (Ω F)) = W.valuation (p : Ω F) := by
    rw [← map_natCast (algebraMap (Ω F) (UniformSpace.Completion (Ω F)))]
    exact Valued.valuedCompletion_apply _
  have hfix (x : U) (y : K₀) (hxy : (x : Ω F) = y) : i x = y := by
    have : x = algebraMap K₀ U y := Subtype.ext hxy
    rw [this, AlgHom.commutes]
    rfl
  obtain ⟨g, hg, hcl⟩ := hpt W.ValueGroup (UniformSpace.Completion (Ω F)) j
    (fun x c hxc n ↦ by
      rw [hv, hvp, hfix x ⟨c, IntermediateField.subset_adjoin F _ c.2⟩ hxc])
    (fun s ↦ by
      rw [hv, hvp, AlgHom.commutes]
      exact (pow_le_pow_right_of_le_one' hp1.le le_sup_right).trans_lt (hM s))
  have hmem (x : E) : g x ∈ completionClosure i.fieldRange := by
    rw [mem_completionClosure_iff, AlgHom.coe_fieldRange]
    have := hcl x
    rwa [show Set.range j = (↑) '' Set.range i by rw [← Set.range_comp]; rfl] at this
  let f : E →ₐ[K₀] completionClosure i.fieldRange :=
    { g.codRestrict (completionClosure i.fieldRange) hmem with
      commutes' := fun a ↦ Subtype.ext <| by
        change g (algebraMap K₀ E a) = _
        rw [hg, RingHom.comp_apply]
        exact congrArg _ (i.commutes a) }
  exact ⟨K₀, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f.toRingHom, fun a ↦ f.commutes a⟩

/-- **Exterior evaluations from split rational collars**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`, `prop:patching`, `lem:point-transfer`
and §4, `prop:first-stage`. Geometric inertia lifts to a prolongation above a place
in `S`. Extending constants preserves its parameter, so choose one depth for all
branch disks above that place, disjoint from each other and the fixed point.

Test the splitting for the local indices on the full preimage of the closed
annulus under the parameter on the auxiliary curve. The characteristic polynomial
of a regular function over the punctured line has Laurent polynomial coefficients.
Bounds on all conjugates at the two boundary Gauss norms bound these coefficients
throughout the annulus. The monic equation then gives the required uniform norm
bound even at points where evaluation has a kernel.

Restrict the product splitting to the open interior in each branch disk and glue
the exterior pullback to trivial inner covers. Algebraize and descend a connected
finite étale component over the auxiliary curve as in §6 (`sec:realization`).
This preserves horizontal value groups. For each embedding of the upper field,
evaluate the exterior map on affine charts in the completion of its image.
This needs further decomposition. -/
theorem exists_exterior_evaluations_of_rational_splits
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x)
    (S : Set (Place k F)) [Finite S] (hS : S = {P | RamifiesOver E P})
    (t : S → F) (ht : ∀ i : S, i.val.ord (t i) = 1) :
    ∃ N : S → ℕ,
      ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
        (∀ (i : S) (s : ℕ) (e : Fin s → ℕ), (∀ j, HorizontalIndexAt E i.val (e j)) →
          SplitsOnRationalCollar p W D (algebraMap F K₀ (t i)) (N i) e) →
        ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
          (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
            ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
          (letI := Valued.mk' W.valuation
           letI : Algebra K₀ (UniformSpace.Completion (Ω F)) :=
             ((algebraMap (Ω F) (UniformSpace.Completion (Ω F))).comp
               (algebraMap K₀ (Ω F))).toAlgebra
           ∀ i : U →ₐ[K₀] Ω F, HasAffineEvaluation K₀ E (completionClosure i.fieldRange)) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨N, hN⟩ :=
    exists_exterior_evaluations_of_spectral_splits p k F hF W hW hp hr E hbranch S hS t ht
  exact ⟨N, fun D hD hsplit ↦ hN D hD fun i s e he ↦ (hsplit i s e he).toSpectral hF hp hr
    (algebraMap_notMem_Kbar_of_ord_eq_one hF (ht i))⟩

/-- **Patching a tame cover and mapping its sheets**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`, `prop:patching`, `lem:point-transfer`
and §4, `prop:first-stage`. Choose a parameter at each of the finitely many places
below the branch locus. The inertia bound makes each local index divide `ℓ`,
so the root estimates for `t ^ (ℓ * j + 1)` split all local factors on a rational
collar for `t`. Patching gives an exterior evaluation for every upper sheet.
Normality of `E` and transport along orbits give the equivariant map of sheets. -/
theorem exists_tame_patching_sheets
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hpos : 0 < ℓ)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (htame : ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ ℓ) x = x)
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x) :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → K₀) (N : ι → ℕ),
      (∀ i, (t i : Ω F) ∉ Kbar k F) ∧
        ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
          (∀ i, ∃ j : ℕ, HasCollarRoot p W D (t i ^ (ℓ * j + 1)) ℓ ((ℓ * j + 1) * N i)) →
          ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
            (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
              ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
            ∃ φ : (U →ₐ[K₀] Ω F) → (E →ₐ[K₀] Ω F),
              ∀ σ ∈ decompositionSubgroup K₀ W, ∀ i : U →ₐ[K₀] Ω F,
                φ (σ.toAlgHom.comp i) = σ.toAlgHom.comp (φ i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let S := {P : Place k F | RamifiesOver E P}
  have : Finite S := (finite_ramifiesOver hF E).to_subtype
  choose t ht₀ ht using fun i : S ↦ i.val.exists_ord_one_ne_zero
  obtain ⟨N, hpatch⟩ :=
    exists_exterior_evaluations_of_rational_splits p k F hF W hW hp hr E hbranch S rfl t ht
  refine ⟨S, inferInstance, fun i ↦ algebraMap F K₀ (t i), N,
    fun i ↦ algebraMap_notMem_Kbar_of_ord_eq_one hF (ht i), fun D hD hroot ↦ ?_⟩
  obtain ⟨U, hfin, hDU, hunr, heval⟩ := hpatch D hD fun i s e he ↦ by
    obtain ⟨j, hj⟩ := hroot i
    refine hj.exists_rational_split ((map_ne_zero _).mpr (ht₀ i)) hpos e
      (fun a ↦ (he a).1) fun a ↦ ?_
    obtain ⟨V, hV, hindex⟩ := (he a).2
    exact (hindex ℓ).mp (horizontal_index_of_inertia_pow_fixes hF htame i.val V hV)
  exact ⟨U, hfin, hDU, hunr, exists_sheet_map_of_exterior_evaluations W E U heval⟩

/-- **First stage** of Theorem `thm:completion`, *The p-adic section conjecture*
(6 October 2026), §4, Proposition `prop:first-stage` and Lemma `lem:etale-collars`.
Take the compositum of the étale covers supplying the branch collar roots.
Horizontal inertia remains trivial on the compositum and on the étale upper
cover from §3 patching. Its equivariant map of sheets gives point transfer. -/
theorem exists_unramified_transfer_of_tame_cover
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (E : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (htame : ∀ σ ∈ inertiaSet k F, ∀ x ∈ E, (σ ^ ℓ) x = x)
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x) :
    HasCoverTransfer W E 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨ι, _, t, N, ht, hpatch⟩ :=
    exists_tame_patching_sheets p k F hF W hW hp hr ℓ hℓ.pos E htame hbranch
  choose Y hfin hval hroot using fun i ↦
    exists_etale_collar_root p k F hF hg W hW hp hr ℓ hℓ ho hne (t i) (ht i) (N i)
  have hY (i : ι) : ∀ σ ∈ inertiaSet k F, ∀ x ∈ Y i, (σ ^ 1) x = x := by
    have := hfin i
    apply inertia_pow_fixes_of_index hF
    simpa only [pow_one] using hval i
  obtain ⟨hD, hpow⟩ := finite_compositum_fixed_by_inertia_powers Y 1 hfin hY
  obtain ⟨U, _, hDU, hunr, φ, hφ⟩ := hpatch _ hD fun i ↦ by
    obtain ⟨j, hj⟩ := hroot i
    exact ⟨j, hj.mono (le_iSup Y i)⟩
  exact HasCoverTransfer.of_sheet_map W hr ⟨(p : K₀)⁻¹, by rwa [map_inv₀, map_natCast]⟩
    E U 1 (inertia_pow_fixes_of_unramified hF hDU hpow hunr) φ hφ

/-- **Pullback from the line keeps horizontal indices dividing `n`**, *The p-adic
section conjecture* (6 October 2026), §3, Lemma `lem:horizontal-closure`: the bound
"is also preserved by normalized pullback along a finite morphism of smooth proper
curves". Here the morphism is the map to the line given by `t`. A cover of the line
has function field `k̄(t)(y)`, and its normalized pullback has function field `K₀(y)`.
As in the proof of that lemma, the completed base is `k̄((s))` with `s = u π^r` for a
uniformizer `π` of `K₀` and a unit `u`. A local factor of index `e` of the cover is
`k̄((s^(1/e)))`, and the pullback has index `e / gcd(e, r)`. -/
theorem horizontal_index_dvd_of_line_pullback [CharZero k] (hF : IsCurveFunctionField k F)
    {t : K₀} (ht : (t : Ω F) ∉ Kbar k F) (y : Ω F) (n : ℕ)
    (hram : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
        ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
          V.valuation x ^ n = V.valuation (a : Ω F)) :
    ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ IntermediateField.adjoin K₀ {y}, ∃ a : K₀,
        V.valuation x ^ n = V.valuation (a : Ω F) := by
  have hy : IsIntegral K₀ y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {y}) :=
    IntermediateField.adjoin.finiteDimensional hy
  refine horizontal_index_of_inertia_pow_fixes hF fun σ hσ x hx ↦ ?_
  have hres : res k F (σ ^ n) = 1 := by
    obtain ⟨W, P, hW, τ, hτ, rfl⟩ := hσ
    rw [map_pow, res_eq_one_of_mem_inertiaSubgroup hW τ hτ, one_pow]
  let D : IntermediateField K₀ (Ω F) :=
    ((σ ^ n).toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      fun a ↦ apply_eq_of_mem_geometricBase hres a.property
  have hle : IntermediateField.adjoin K₀ {y} ≤ D :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (inertia_pow_apply_eq_of_line_index hF ht y n hram σ hσ))
  exact hle hx

/-- **Collar roots on the line**, *The p-adic section conjecture* (6 October 2026),
§5, Proposition `prop:arbitrary-roots`, for the line with coordinate `t`. A cover of
this line has function field `k̄(t)(y)`. Choose the integer `D > v_p(m) + 1/(p-1)` of
the proposition with `D ≥ N`, and `α` with `v(α) > 2D + 2`. Then the closed annulus
`|p|^(D+2) ≤ |t| ≤ |p|^(D+1)` lies strictly inside the open annulus
`D < v(t) < v(α) - D`. The proposition gives a cover whose ramification indices divide
`ℓ`, and an analytic `m`-th root of `t` on the entire inverse image of that open
annulus. On the affinoid inverse image of the closed annulus, approximate the root
uniformly by functions regular over the punctured line, as in `HasCollarRoot`. Indeed
the coordinate ring over the punctured line is finite over the Laurent polynomials,
whose scalar extensions to the annulus are dense. This needs further decomposition. -/
theorem exists_line_cover_with_collar_root
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∃ a b : ℕ, N ≤ a ∧ a < b ∧ ∃ q : ℕ → Ω F,
        (∀ n, q n ∈
          IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}) ∧
        (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
          V.valuation (t : Ω F) = 1 → ∀ n, q n ∈ V) ∧
        ∀ V : ValuationSubring (Ω F), IsCoatom V →
          (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
          V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
          V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
          ∀ n, V.valuation (q n ^ m - (t : Ω F)) ≤ V.valuation (p : Ω F) ^ n ∧
            V.valuation (q (n + 1) - q n) ≤ V.valuation (p : Ω F) ^ n := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp0 : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv0 : 0 < W.valuation (p : Ω F) := zero_lt_iff.mpr ((map_ne_zero _).mpr hp0)
  have hv1 : W.valuation (p : Ω F) < 1 := by
    by_contra h
    refine hp ((W.valuation_le_one_iff _).mp ?_)
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.mp h)
  have hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < (N + m + 1 : ℕ) := by
    have hlt : padicValNat p m < m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le
      (Nat.le_of_dvd hm pow_padicValNat_dvd)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h2 : (padicValNat p m : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    push_cast
    linarith
  let α : Kbar k F := (p : Kbar k F) ^ (2 * (N + m + 1) + 3)
  have hα : W.valuation (α : Ω F) = W.valuation (p : Ω F) ^ (2 * (N + m + 1) + 3) := by
    simp [α]
  have hα0 : α ≠ 0 := fun h ↦ (pow_ne_zero _ hv0.ne') (by
    rw [← hα, h, IntermediateField.coe_zero, map_zero])
  obtain ⟨y, hram, hroot⟩ := exists_line_cover_with_annulus_root p k F hF W hW hp hr ℓ hℓ ho
    hne t ht m hm (N + m + 1) hD α hα0
    (by rw [hα]; exact pow_lt_pow_right_of_lt_one₀ hv0 hv1 (by omega))
  obtain ⟨q, hq, hreg, hbd⟩ := (hroot (N + m + 2) (N + m + 3) (by omega) (by omega)
    (by rw [hα]; exact pow_lt_pow_right_of_lt_one₀ hv0 hv1 (by omega))).exists_collarBounds
  exact ⟨y, hram, N + m + 2, N + m + 3, by omega, by omega, q, hq, hreg, hbd⟩

/-- **Collar roots of arbitrary order**, *The p-adic section conjecture*
(6 October 2026), §5, Proposition `prop:arbitrary-roots`, pulled back as in
§6, `sec:realization`. Use the nonconstant function `t` as the map to the
line, and take the cover `k̄(t)(y)` of `exists_line_cover_with_collar_root`.
Its normalized pullback has function field `K₀(y)`, whose horizontal indices
divide `ℓ` by `lem:horizontal-closure`. The approximating functions on the
line are regular on the pullback over the punctured line. -/
theorem exists_auxiliary_cover_with_collar_root
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ B : IntermediateField K₀ (Ω F), FiniteDimensional K₀ B ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ B, ∃ a : K₀, V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      HasCollarRoot p W B t m N := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨y, hram, a, b, ha, hab, q, hq, hreg, hbd⟩ :=
    exists_line_cover_with_collar_root p k F hF W hW hp hr ℓ hℓ ho hne t ht m hm N
  have hline : (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}).toSubfield ≤
      (K₀).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin F _ c.property
    · rintro _ rfl
      exact t.property
  have hcover : (IntermediateField.adjoin
      (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield ≤
      (IntermediateField.adjoin K₀ {y}).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin K₀ {y}).algebraMap_mem ⟨c, hline c.property⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self K₀ y
  have hy : IsIntegral K₀ y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  exact ⟨IntermediateField.adjoin K₀ {y}, IntermediateField.adjoin.finiteDimensional hy,
    horizontal_index_dvd_of_line_pullback k F hF ht y ℓ hram,
    a, b, ha, hab, q, fun n ↦ hcover (hq n), hreg, hbd⟩

/-- **Gluing along split collars**, *The p-adic section conjecture* (6 October
2026), §3, `prop:patching`, `lem:point-transfer` and §6. For a branched Galois
cover the degree is a common multiple of the inertia orders. Use one factor
of that degree on each collar. Recover a uniform root and apply the sheet
map construction with denominator one. For an étale cover take the
compositum and restrict the sheets. -/
theorem exists_patch_of_split_collars
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (E : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ E] [IsGalois K₀ E] :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → K₀) (N s : ι → ℕ) (e : ∀ i, Fin (s i) → ℕ),
      (∀ i, (t i : Ω F) ∉ Kbar k F) ∧ (∀ i j, 0 < e i j) ∧
        ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
          (∀ i, SplitsOnCollar p W D (t i) (N i) (e i)) → HasExteriorPoint W E D := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hn : ∃ u : K₀, algebraMap K₀ (Ω F) u ∉ W :=
    ⟨(p : K₀)⁻¹, by rwa [map_inv₀, map_natCast]⟩
  by_cases h : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x
  · let m := Module.finrank K₀ E
    have hm : 0 < m := Module.finrank_pos
    obtain ⟨ι, _, t, N, ht, hpatch⟩ :=
      exists_tame_patching_sheets p k F hF W hW hp hr m hm E (inertia_pow_finrank E) h
    refine ⟨ι, inferInstance, t, N, fun _ ↦ 1, fun _ _ ↦ m, ht, fun _ _ ↦ hm, ?_⟩
    intro D hD hsplit
    obtain ⟨U, _, hDU, hunr, φ, hφ⟩ := hpatch D hD fun i ↦ by
      refine ⟨0, ?_⟩
      rw [mul_zero, zero_add, pow_one, one_mul]
      exact (hsplit i).hasCollarRoot hF hp hr
    exact HasExteriorPoint.of_sheet_map W hr hn E D U hDU hunr φ hφ
  · push Not at h
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun i ↦ i.elim,
      fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
    intro D hD _
    exact HasExteriorPoint.of_sheet_map W hr hn E D (D ⊔ E) le_sup_left
      (exists_same_value_of_inertia_trivial hF h D)
      (fun i ↦ i.comp (IntermediateField.inclusion le_sup_right)) (fun _ _ _ ↦ rfl)

/-- **Exterior patching with collar roots**, *The p-adic section conjecture*
(6 October 2026), §3, `lem:local-normal-form`, `prop:patching`,
`lem:point-transfer` and §6, `sec:realization`. Choose one local
parameter per branch point, the product of the indices there and a depth
inside disjoint disks avoiding the specified point. The uniform limits
in `HasCollarRoot` give analytic roots on the inverse images of the
collars. Restrict to the open annuli in those disks to patch the
exterior pullback to trivial covers. Descend the resulting finite
étale cover and evaluate the exterior map above the chosen valued
point. -/
theorem exists_exterior_patching_data
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (E : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ E] [IsGalois K₀ E] :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → K₀) (m N : ι → ℕ),
      (∀ i, (t i : Ω F) ∉ Kbar k F) ∧ (∀ i, 0 < m i) ∧
        ∀ D : IntermediateField K₀ (Ω F), FiniteDimensional K₀ D →
          (∀ i, HasCollarRoot p W D (t i) (m i) (N i)) → HasPatchedEvaluation W E D := by
  obtain ⟨ι, _, t, N, s, e, ht, he, h⟩ :=
    exists_patch_of_split_collars p k F hF W hW hp hr E
  let m (i : ι) := ∏ j, e i j
  have hm (i : ι) : 0 < m i := Finset.prod_pos fun j _ ↦ he i j
  refine ⟨ι, inferInstance, t, m, N, ht, hm, fun D hD hrts ↦ ?_⟩
  apply HasExteriorPoint.toPatchedEvaluation
  refine h D hD fun i ↦ ?_
  have hti : t i ≠ 0 := by
    intro hz
    exact ht i (by rw [hz]; exact zero_mem _)
  exact (hrts i).exists_split hti (hm i) (e i) (he i)
    fun j ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- **Second stage** of Theorem `thm:completion`, *The p-adic section conjecture*
(6 October 2026), §§5–6, Proposition `prop:arbitrary-roots` and `sec:realization`.
For each branch point take an auxiliary cover giving all required collar roots,
with horizontal indices dividing `ℓ`. Pull back and take their compositum. The
upper cover from patching is étale, so the composite still has this inertia
bound. Transfer the exterior point into the completion of that composite cover. -/
theorem exists_tame_transfer_of_branched_cover
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (E : IntermediateField K₀ (Ω F))
    [FiniteDimensional K₀ E] [IsGalois K₀ E]
    (hbranch : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, (σ ^ ℓ) x ≠ x) :
    HasCoverTransfer W E ℓ := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨ι, _, t, m, N, ht, hm, hpatch⟩ :=
    exists_exterior_patching_data p k F hF W hW hp hr E
  choose B hfin hram hroot using fun i ↦
    exists_auxiliary_cover_with_collar_root p k F hF W hW hp hr ℓ hℓ ho hne (t i) (ht i)
      (m i) (hm i) (N i)
  have hB (i : ι) : ∀ σ ∈ inertiaSet k F, ∀ x ∈ B i, (σ ^ ℓ) x = x := by
    have := hfin i
    exact inertia_pow_fixes_of_index hF (hram i)
  obtain ⟨hD, hpow⟩ := finite_compositum_fixed_by_inertia_powers B ℓ hfin hB
  exact (hpatch _ hD fun i ↦ (hroot i).mono (le_iSup B i)).transfer hF hpow

end CoverTransfer

/-- The completion theorem of openai/math,
*The p-adic section conjecture* (6 October 2026), Theorem `thm:completion`
(`build/sections/01-introduction.tex`, lines 109–124), in the valuation topology.
For a rank-one prolongation of the p-adic valuation, every element of the chosen
algebraic closure belongs to the closure of the maximal unramified extension.
Here `IsCoatom` means that the valuation is nontrivial and its only strict
coarsening is the trivial valuation. The nonzero radii in the value group give
the neighborhood basis used in this density statement. -/
theorem dense_unramified_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) :
    ∀ x b : Ω F, b ≠ 0 → ∃ y ∈ IntermediateField.fixedField (inertiaKernel k F),
      W.valuation (x - y) < W.valuation b := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 3)
  have ho : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hne : ℓ ≠ p := by omega
  apply dense_unramified_of_cover_transfers W ℓ
  · intro E _ _ htame
    by_cases h : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, σ x ≠ x
    · exact exists_unramified_transfer_of_tame_cover p k F hF hg W hW hp hr ℓ hℓ ho hne E htame h
    · refine HasCoverTransfer.of_inertia_powers W E 1 fun σ hσ x hx ↦ ?_
      rw [pow_one]
      exact not_not.mp fun he ↦ h ⟨σ, hσ, x, hx, he⟩
  · intro E _ _
    by_cases h : ∃ σ ∈ inertiaSet k F, ∃ x ∈ E, (σ ^ ℓ) x ≠ x
    · exact exists_tame_transfer_of_branched_cover p k F hF hg W hW hp hr ℓ hℓ ho hne E h
    · exact HasCoverTransfer.of_inertia_powers W E ℓ fun σ hσ x hx ↦
        not_not.mp fun he ↦ h ⟨σ, hσ, x, hx, he⟩

/-- **Surjectivity in the p-adic section conjecture.** Section 7 of openai/math,
*The p-adic section conjecture* (6 October 2026), proof of Theorem `thm:section`.
Starting with the Pop–Stix valuation, take the largest coarsening where `p`
remains a nonunit. If this has rank one, the completion theorem gives a
birational lift and Koenigsmann's theorem gives the desired point directly.
Otherwise inverting `p` yields a nontrivial horizontal valuation, and the
section forces the corresponding place to be rational. -/
theorem exists_isPointSection_of_pAdic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F) :
    ∃ P : Place k F, P.IsRational ∧ IsPointSection k F P s := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨W, hw, hp, hs⟩ := Standard.pop_stix_localization p k F hF hg s
  obtain ⟨V, hWV, hD, hV⟩ := exists_stable_coarsening p W hp
  have hint (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) :
      algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ V := hWV (hw a ha)
  have hl (g : GK k F) : ∃ σ ∈ decompositionSubgroup F V, (σ : Pi1 k F) = s.toHom g := by
    obtain ⟨σ, hσ, he⟩ := exists_decomposition_lift_of_fixedField_invariant s W hs g
    exact ⟨σ, hD hσ, he⟩
  rcases hV with ⟨hpV, hne⟩ | ⟨hpV, hr⟩
  · exact exists_isPointSection_of_horizontal_valuation hF s V hne
      (algebraMap_mem_of_inv_p_mem p V hint hpV) hl
  · have hd := dense_unramified_of_pAdic p k F hF hg V hint hpV hr
    obtain ⟨t, ht, he⟩ := exists_birational_lift s V hl (eq_one_of_dense_fixedField V hd)
    obtain ⟨P, hP, U, hu, htU⟩ := Standard.koenigsmann_birational_section p k F hF t ht
    exact ⟨P, hP, U, hu, fun g => ⟨t g, htU g, he g⟩⟩

/-- Phase 2. The p-adic section conjecture: openai/math, *The p-adic section conjecture*
(6 October 2026), Theorem `thm:section` (`build/sections/01-introduction.tex`, l. 31). For
every finite extension `k/ℚ_p` and every smooth proper geometrically connected curve `X/k` of
genus at least two, the point map `X(k) → {sections}/π₁(X_k̄)` is bijective. The preprint is
in the openai/math package:
`.lake/packages/OAI/preprints/The-p-adic-section-conjecture-October-6-2026/`.

Rational places have point sections in characteristic zero
(`exists_pointSection_of_charZero`). Uniqueness is `eq_of_isPointSection_of_pAdic` and
existence is `exists_isPointSection_of_pAdic`. -/
theorem pAdicSectionConjecture : PAdicSectionConjecture := by
  intro p _ k _ _ _ F _ _ hF hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_charZero k F hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isPointSection_of_pAdic p k F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    eq_of_isPointSection_of_pAdic p k F hF hg s hQ hP hsQ hsP⟩

end SectionConjecture.Phase2
