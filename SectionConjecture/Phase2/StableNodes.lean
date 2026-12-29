import Mathlib.Topology.Instances.AddCircle.Defs
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Phase2.CollarCompletion
import SectionConjecture.Phase2.NodeParts
import SectionConjecture.Phase2.Patching.Geometric
import SectionConjecture.Phase2.CircuitLevels
import SectionConjecture.Phase2.DeepLevels
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Phase2.StableEdgeKummer
import SectionConjecture.Phase2.TameLocalDegree
import SectionConjecture.Phase2.TypeTwoPoints
import SectionConjecture.Standard.CyclicNorm
import SectionConjecture.Standard.ResidueGenus
import SectionConjecture.Standard.ResolutionNonsingularities
import SectionConjecture.Phase2.RootOfSplit

/-!
# Node data from the collar norm

Fix a finite extension `D` of `K₀`, a function `t` and integers `r, a, b`. The regular
functions over the punctured line are uniformly bounded on the rank-one points of the
closed collar `a / r ≤ v(t) ≤ b / r`, so their valuation bounds there define a ring norm.
A completion in this norm models the algebra of the inverse image of the collar in §4
of *The p-adic section conjecture* (6 October 2026). The regular functions are dense in
it, every rank-one point of the collar evaluates continuously, and `p` has norm less
than one. Thus `HasNodeData` reduces to annular factors of `t` in every such completion.
-/

namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

section DenseBaseChange

/-- The Laurent polynomials in `t` are regular over the punctured line. -/
theorem laurent_mem_collarRing (D : IntermediateField K₀ (Ω F)) {t : K₀} (ht : t ≠ 0)
    {x : Ω F} (hx : x ∈ Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) :
    x ∈ collarRing D t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact (collarUnit D t ht : collarRing D t).2
    · exact ((collarUnit D t ht)⁻¹ : (collarRing D t)ˣ).val.2
  | algebraMap c =>
    exact ⟨D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.2⟩,
      fun _ V hV _ ↦ coe_mem_of_liesOver hV c⟩
  | add x y _ _ hx hy => exact (collarRing D t).add_mem hx hy
  | mul x y _ _ hx hy => exact (collarRing D t).mul_mem hx hy

/-- Density of the regular functions gives the base change data of `IsDenseBaseChange`,
with `B` the closure of the Laurent polynomials. When the target is the algebra of the
inverse annulus, this closure is the image of the completed annulus algebra. -/
theorem IsDenseBaseChange.of_denseRange {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0) {A : Type} [NormedCommRing A] {f : collarRing D t →+* A}
    (hf : DenseRange f) : IsDenseBaseChange D t f := by
  unfold IsDenseBaseChange
  intro S
  let φ : S →+* collarRing D t :=
    { toFun := fun s ↦ ⟨s, laurent_mem_collarRing D ht s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ : S →+* A := f.comp φ
  let B : Subring A := ψ.range.topologicalClosure
  let ι : S →+* B :=
    { toFun := fun s ↦ ⟨ψ s, ψ.range.le_topologicalClosure (ψ.mem_range_self s)⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
  let : Algebra S (collarRing D t) := φ.toAlgebra
  let : Algebra S A := ψ.toAlgebra
  let : Algebra S B := ι.toAlgebra
  let : Algebra B A := B.subtype.toAlgebra
  have : IsScalarTower S B A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : collarRing D t →ₐ[S] A := { f with commutes' := fun _ ↦ rfl }
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, g, fun _ ↦ rfl, rfl, ?_, continuous_subtype_val, ?_⟩
  · refine Subtype.dense_iff.mpr fun y hy ↦ closure_mono ?_ hy
    rintro _ ⟨s, rfl⟩
    exact ⟨ι s, ⟨s, rfl⟩, rfl⟩
  · refine hf.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [g]⟩

end DenseBaseChange

section NodeData

variable {p ℓ : ℕ} {W : ValuationSubring (Ω F)} {r a b : ℕ}

/-- The closed collar `a / r ≤ v(t) ≤ b / r` is the closed collar of `t ^ r`
with endpoints `a` and `b`. -/
theorem mem_collarValuations_pow {t : K₀} {V : ValuationSubring (Ω F)} :
    V ∈ collarValuations p W (t ^ r) a b ↔ IsCoatom V ∧
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r ∧
          V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a := by
  simp only [collarValuations, Set.mem_ofPred_eq, IntermediateField.coe_pow, map_pow]

/-- Annular factors of `t` in a completion of the regular functions, for a norm given
by the valuation bounds on the closed collar, give the data of `HasNodeData`. -/
theorem HasNodeData.of_ringNorm [Fact p.Prime] {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (ht : t ≠ 0) {L : RingNorm (collarRing D t)}
    (hL : ∀ (x : collarRing D t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W (t ^ r) a b,
        V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    {A : Type} [NormedCommRing A] {f : collarRing D t →+* A} (hd : DenseRange f)
    (hn : ∀ x, ‖f x‖ = L x)
    (hfac : HasAnnularFactors ℓ (f (collarUnit D t ht : collarRing D t))) :
    HasNodeData p ℓ W D t r a b := by
  refine ⟨ht, A, inferInstance, f, IsDenseBaseChange.of_denseRange ht hd, ?_, hfac, ?_⟩
  · rw [← map_natCast f, hn]
    refine ((hL _ (-1)).mpr fun V _ ↦ ?_).trans_lt ?_
    · simp
    · rw [zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  · intro V hV hcV hb ht'
    refine ⟨1, one_pos, fun x hx ↦ (V.valuation_le_one_iff _).mp ?_⟩
    have h := (hL x 0).mp (by rw [zpow_zero, ← hn]; exact hx.le) V
      (mem_collarValuations_pow.mpr ⟨hV, hcV, hb, ht'⟩)
    rwa [neg_zero, zpow_zero] at h

/-- Over a closed collar without rank-one points, the zero ring, the algebra of the
empty inverse image, gives the data of `HasNodeData`. -/
theorem HasNodeData.of_not_nonempty {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (h : ¬ (collarValuations p W (t ^ r) a b).Nonempty) : HasNodeData p ℓ W D t r a b := by
  let f : collarRing D t →+* PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨ht, PUnit, inferInstance, f,
    IsDenseBaseChange.of_denseRange ht (Function.Surjective.denseRange fun _ ↦ ⟨0, rfl⟩),
    by simp, ⟨Empty, inferInstance, fun _ ↦ PUnit, fun i ↦ i.elim, fun i ↦ i.elim,
      fun i ↦ i.elim, fun i ↦ i.elim, RingEquiv.ofUnique, fun i ↦ i.elim⟩,
    fun V hV hcV hb ht' ↦ (h ⟨V, mem_collarValuations_pow.mpr ⟨hV, hcV, hb, ht'⟩⟩).elim⟩

/-- **Node data from the collar norm.** The regular functions are bounded on the
rank-one points of the closed collar, so their valuation bounds there define a ring norm,
and they have a completion in it. Annular factors of `t` in every such completion give
the data of `HasNodeData`. A collar without rank-one points needs no norm. -/
theorem HasNodeData.of_forall_ringNorm [CharZero k] [Fact p.Prime] (hF : IsCurveFunctionField k F)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (hr0 : 0 < r) {D : IntermediateField K₀ (Ω F)}
    {t : K₀} (ht : t ≠ 0)
    (h : ∀ L : RingNorm (collarRing D t),
      (∀ (x : collarRing D t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
        ∀ V ∈ collarValuations p W (t ^ r) a b,
          V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing D t →+* A),
        DenseRange f → (∀ x, ‖f x‖ = L x) →
          ∃ s : collarRing D t, (s : Ω F) = t ∧ HasAnnularFactors ℓ (f s)) :
    HasNodeData p ℓ W D t r a b := by
  by_cases hS : (collarValuations p W (t ^ r) a b).Nonempty
  · let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    let S := collarValuations p W (t ^ r) a b
    have hpS (V) (hV : V ∈ S) : (p : Ω F)⁻¹ ∉ V :=
      fun h ↦ hp ((hV.2.1 (p : Kbar k F)⁻¹).mp h)
    have hbnd (x : collarRing D t) :
        ∃ n : ℕ, ∀ V ∈ S, (p : Ω F) ^ n * (x : Ω F) ∈ V := by
      obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem_of_constants_bounded hF
        (a := a) (b := b) hr0 W hp (fun c ↦ exists_mul_pow_mem_of_isCoatom hr hp c) x
      refine ⟨n, fun V hV ↦ ?_⟩
      obtain ⟨hv, hcV, hb, ht'⟩ := mem_collarValuations_pow.mp hV
      exact hn V hv hcV hb ht'
    obtain ⟨L, hL⟩ := exists_ringNorm_iff_valuation_bounds (collarRing D t) S hS p hpS hbnd
      (fun V hV ↦ exists_mul_pow_mem_of_isCoatom hV.1 (hpS V hV))
    obtain ⟨A, _, _, f, hd, hn⟩ := exists_dense_completion L
    obtain ⟨s, hs, hfac⟩ := h L hL A f hd hn
    refine HasNodeData.of_ringNorm ht hL hd hn ?_
    rwa [show (collarUnit D t ht : collarRing D t) = s from Subtype.ext hs.symm]
  · exact HasNodeData.of_not_nonempty ht hS

end NodeData

section AnnularApproximants

variable [CharZero k]

/-- Regular functions over the punctured line that approximate the annular structure of the
inverse image of the closed collar `a / r ≤ v(t) ≤ b / r` in the cover `Y`, as in §4 of
*The p-adic section conjecture* (6 October 2026), `lem:etale-collars`. The inverse image is a
disjoint union of finitely many closed annuli, indexed by `ι`. On the `i`-th one, `e i` is
within `|p|` of `1` and every other `e j` is within `|p|` of `0`. There `T i` is an analytic
unit with approximate inverse `T' i`, and `t` is `c i * (T i) ^ (ℓ * m i)` times a principal
unit `u` with `|u - 1| ≤ |p| ^ (1 / q)`: `T i` approximates an `ℓ`-th root of the edge
coordinate (`lem:stable-edge-root`, `lem:annular-unit`). -/
def HasAnnularApproximants (p ℓ : ℕ) (W : ValuationSubring (Ω F))
    (Y : IntermediateField K₀ (Ω F)) (t : K₀) (r a b : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (e T T' : ι → collarRing Y t) (c : ι → Kbar k F) (m : ι → ℤ)
    (q : ℕ), 0 < q ∧
    (∀ V ∈ collarValuations p W (t ^ r) a b, ∃ i,
      V.valuation ((e i : Ω F) - 1) ≤ V.valuation (p : Ω F) ∧
        ∀ j, j ≠ i → V.valuation (e j : Ω F) ≤ V.valuation (p : Ω F)) ∧
    ∀ i, ∀ V ∈ collarValuations p W (t ^ r) a b,
      V.valuation ((e i : Ω F) - 1) ≤ V.valuation (p : Ω F) →
        V.valuation ((T i : Ω F) * T' i - 1) ≤ V.valuation (p : Ω F) ∧
          V.valuation ((t : Ω F) * ((c i : Ω F) * (T i : Ω F) ^ ((ℓ : ℤ) * m i))⁻¹ - 1) ^ q ≤
            V.valuation (p : Ω F)

end AnnularApproximants

section CollarLevel

open Filter

/-- The level `v(t) = x` of §4, `lem:etale-collars`, with `v(p) = 1` in additive notation.
For positive irrational `x`, comparison with rational levels specifies the valuation on
`Kbar(t)`. We impose no rank condition, so these inequalities pass to ultrafilter limits. -/
def AtCollarLevel (p : ℕ) (W : ValuationSubring (Ω F)) (t : K₀) (x : ℝ)
    (V : ValuationSubring (Ω F)) : Prop :=
  (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
    ∀ i n : ℕ, 0 < n →
      ((i : ℝ) / n < x → V.valuation (t : Ω F) ^ n ≤ V.valuation (p : Ω F) ^ i) ∧
      (x < (i : ℝ) / n → V.valuation (p : Ω F) ^ i ≤ V.valuation (t : Ω F) ^ n)

/-- A limit of valuation rings for the topology of pointwise membership. As in
`Standard.exists_valuationSubring_of_finite_membership_constraints`, a comparison holds
in the limit precisely when it holds on a member of the ultrafilter. -/
private theorem exists_valuation_limit {M : Type} [Field M] (U : Ultrafilter ℕ)
    (Z : ℕ → ValuationSubring M) :
    ∃ V : ValuationSubring M, ∀ a b : M, V.valuation a ≤ V.valuation b ↔
      ∀ᶠ n in (U : Filter ℕ), (Z n).valuation a ≤ (Z n).valuation b := by
  let V : ValuationSubring M :=
    { carrier := {a | ∀ᶠ n in (U : Filter ℕ), a ∈ Z n}
      zero_mem' := Eventually.of_forall fun n ↦ (Z n).zero_mem
      one_mem' := Eventually.of_forall fun n ↦ (Z n).one_mem
      add_mem' := fun ha hb ↦ (Eventually.and ha hb).mono fun _ h ↦ add_mem h.1 h.2
      mul_mem' := fun ha hb ↦ (Eventually.and ha hb).mono fun _ h ↦ mul_mem h.1 h.2
      neg_mem' := fun ha ↦ Eventually.mono ha fun _ h ↦ neg_mem h
      mem_or_inv_mem' := fun a ↦ Ultrafilter.eventually_or.mp
        (Eventually.of_forall fun n ↦ (Z n).mem_or_inv_mem a) }
  refine ⟨V, fun a b ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nonpos_iff_eq_zero]
  have he (R : ValuationSubring M) : R.valuation a ≤ R.valuation b ↔ a / b ∈ R := by
    rw [← R.valuation_le_one_iff, map_div₀, div_le_one₀ (R.valuation.pos_iff.mpr hb)]
  simp only [he]
  rfl

/-- Compactness step of §4, `lem:etale-collars`, in valuation language. If at each point
over a level some power of `z` is bounded by `p`, one power works uniformly on a whole
interval about that level. -/
theorem exists_collar_pow_bound {p : ℕ} {W : ValuationSubring (Ω F)} {t : K₀}
    {x : ℝ} {z : Ω F}
    (h : ∀ V, AtCollarLevel p W t x V → ∃ q : ℕ, 0 < q ∧
      V.valuation z ^ q ≤ V.valuation (p : Ω F)) :
    ∃ (u v : ℝ) (q : ℕ), u < x ∧ x < v ∧ 0 < q ∧
      ∀ r a b : ℕ, 0 < r → a < b →
        Set.Icc ((a : ℝ) / r) ((b : ℝ) / r) ⊆ Set.Ioo u v →
        ∀ V ∈ collarValuations p W (t ^ r) a b, V.valuation z ^ q ≤ V.valuation (p : Ω F) := by
  by_contra! hbad
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < d n := by unfold d; positivity
  choose r a b hr hab hsub Z hZ hz using fun n ↦
    hbad (x - d n) (x + d n) (n + 1) (sub_lt_self _ (hd n)) (lt_add_of_pos_right _ (hd n))
      n.succ_pos
  have hZ' (n : ℕ) := mem_collarValuations_pow.mp (hZ n)
  have hp (V : ValuationSubring (Ω F)) : V.valuation (p : Ω F) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (natCast_mem V.toSubring p)
  have hr' (n) : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hI (n) : x - d n < (a n : ℝ) / r n ∧ (b n : ℝ) / r n < x + d n := by
    have hab' : (a n : ℝ) / r n ≤ (b n : ℝ) / r n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hab n).le) (hr' n).le
    exact ⟨(hsub n (Set.left_mem_Icc.mpr hab')).1, (hsub n (Set.right_mem_Icc.mpr hab')).2⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in (U : Filter ℕ), d n < ε :=
    hU (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
  obtain ⟨V, hV⟩ := exists_valuation_limit U Z
  have hx : AtCollarLevel p W t x V := by
    constructor
    · intro c
      rw [← V.valuation_le_one_iff, ← V.valuation.map_one, hV]
      simp only [map_one, ValuationSubring.valuation_le_one_iff, (hZ' _).2.1, eventually_const]
    intro i m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    constructor
    · intro hi
      rw [← map_pow, ← map_pow, hV]
      filter_upwards [hsmall (sub_pos.mpr hi)] with n hn
      have hle : i * r n ≤ a n * m := by
        have hi' : (i : ℝ) / m ≤ (a n : ℝ) / r n :=
          (lt_sub_comm.mp hn).le.trans (hI n).1.le
        exact_mod_cast (div_le_div_iff₀ hm' (hr' n)).mp hi'
      rw [map_pow, map_pow]
      apply le_of_pow_le_pow_left₀ (hr n).ne' zero_le
      rw [← pow_mul, Nat.mul_comm m, pow_mul, ← pow_mul _ i]
      exact (pow_le_pow_left₀ zero_le (hZ' n).2.2.2 m).trans
        (by rw [← pow_mul]; exact pow_le_pow_of_le_one zero_le (hp _) hle)
    · intro hi
      rw [← map_pow, ← map_pow, hV]
      filter_upwards [hsmall (sub_pos.mpr hi)] with n hn
      have hle : b n * m ≤ i * r n := by
        have hi' : (b n : ℝ) / r n ≤ (i : ℝ) / m :=
          (hI n).2.le.trans ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hn)).le
        exact_mod_cast (div_le_div_iff₀ (hr' n) hm').mp hi'
      rw [map_pow, map_pow]
      apply le_of_pow_le_pow_left₀ (hr n).ne' zero_le
      rw [← pow_mul, ← pow_mul, Nat.mul_comm m, pow_mul _ (r n)]
      exact (le_trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one zero_le (hp _) hle)
        (pow_le_pow_left₀ zero_le (hZ' n).2.2.1 m))
  obtain ⟨q, hq, hpow⟩ := h V hx
  have hle : V.valuation z ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hq.ne' zero_le
    rw [one_pow]
    exact hpow.trans (hp V)
  rw [← map_pow, hV] at hpow
  rw [← V.valuation.map_one, hV] at hle
  obtain ⟨n, hn, hn', hnq⟩ := (hpow.and (hle.and (show ∀ᶠ n in (U : Filter ℕ), q ≤ n from
    hU (eventually_ge_atTop q)))).exists
  rw [map_one] at hn'
  rw [map_pow] at hn
  exact (hz n).not_ge ((pow_le_pow_of_le_one zero_le hn' (hnq.trans n.le_succ)).trans hn)

end CollarLevel

section IrrationalLevel

/-- Weak approximation for the open condition `|b * y ^ ℓ - 1| < 1` on a finite
set of restrictions to a field. We distinguish the points by their valuation rings,
allowing many prolongations of each point to `M`. -/
private theorem exists_simultaneous_pow_approx {L M : Type} [Field L] [Field M]
    (f : L →+* M) (S : Set (ValuationSubring M))
    (hS : ((fun V : ValuationSubring M ↦ V.comap f) '' S).Finite)
    (hr : ∀ V ∈ S, IsCoatom V) (hn : ∀ V ∈ S, ∃ a, f a ∉ V)
    (b : L) (ℓ : ℕ)
    (h : ∀ V ∈ S, ∃ y : L, V.valuation (f (b * y ^ ℓ - 1)) < 1) :
    ∃ y : L, ∀ V ∈ S, V.valuation (f (b * y ^ ℓ - 1)) < 1 := by
  let I := (fun V : ValuationSubring M ↦ V.comap f) '' S
  have : Finite I := hS
  have hex (i : I) : ∃ V ∈ S, V.comap f = i.val := i.property
  choose Z hZ hZi using hex
  have hav (i : I) : ∃ v : AbsoluteValue L ℝ, v.IsNontrivial ∧
      (∀ a, v a ≤ 1 ↔ a ∈ i.val) ∧ (∀ a, v a < 1 ↔ (Z i).valuation (f a) < 1) := by
    let := Valued.mk' (Z i).valuation
    obtain ⟨hrank⟩ := rankOne_of_isCoatom _ (hr _ (hZ i))
    let := Valued.toNormedField M (Z i).ValueGroup
    let v := (NormedField.toAbsoluteValue M).comp f.injective
    have hv (a) : v a ≤ 1 ↔ a ∈ i.val := by
      rw [← hZi]
      exact Valued.toNormedField.norm_le_one_iff.trans ((Z i).valuation_le_one_iff (f a))
    refine ⟨v, ?_, hv, fun a ↦ Valued.toNormedField.norm_lt_one_iff⟩
    obtain ⟨a, ha⟩ := hn _ (hZ i)
    have ha' : 1 < v a := not_le.mp fun hle ↦ ha
      (show a ∈ (Z i).comap f from (hZi i).symm ▸ (hv a).mp hle)
    exact ⟨a, v.pos_iff.mp (zero_lt_one.trans ha'), ha'.ne'⟩
  choose v hnon hle hlt using hav
  have hsep : Pairwise fun i j ↦ ¬(v i).IsEquiv (v j) := by
    intro i j hij he
    apply hij
    apply Subtype.ext
    ext a
    exact (hle i a).symm.trans (he.le_one_iff.trans (hle j a))
  let B (i : I) := {z : WithAbs (v i) | ‖WithAbs.toAbs (v i) b * z ^ ℓ - 1‖ < 1}
  have hopen : IsOpen (Set.univ.pi B) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_lt (by fun_prop) continuous_const
  choose y hy using fun i ↦ h _ (hZ i)
  have hB : (Set.univ.pi B).Nonempty :=
    ⟨fun i ↦ WithAbs.toAbs (v i) (y i), fun i _ ↦ (hlt i _).mpr (hy i)⟩
  obtain ⟨z, hz⟩ := (AbsoluteValue.denseRange_algebraMap_pi hnon hsep).exists_mem_open hopen hB
  refine ⟨z, fun V hV ↦ ?_⟩
  let i : I := ⟨V.comap f, V, hV, rfl⟩
  have hh : (Z i).valuation (f (b * z ^ ℓ - 1)) < 1 := (hlt i _).mp (hz i (Set.mem_univ _))
  have he : (Z i).comap f = V.comap f := hZi i
  have hmem (a : L) : f a ∈ Z i ↔ f a ∈ V := by
    change a ∈ (Z i).comap f ↔ a ∈ V.comap f
    rw [he]
  generalize b * z ^ ℓ - 1 = a at hh ⊢
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hpos (W : ValuationSubring M) : 0 < W.valuation (f a) :=
    W.valuation.pos_iff.mpr ((map_ne_zero f).mpr ha)
  have hiff := hmem a⁻¹
  rw [map_inv₀, ← (Z i).valuation_le_one_iff, ← V.valuation_le_one_iff,
    map_inv₀, map_inv₀, inv_le_one₀ (hpos _), inv_le_one₀ (hpos _)] at hiff
  exact not_le.mp fun hge ↦ hh.not_ge (hiff.mpr hge)

/-- An element of `Ω` outside `k̄` is a transcendence basis of `Ω` over `k̄`. -/
private theorem isTranscendenceBasis_of_notMem (hF : IsCurveFunctionField k F) {t : Ω F}
    (ht : t ∉ Kbar k F) : IsTranscendenceBasis (Kbar k F) (fun _ : Unit ↦ t) := by
  have htr : Transcendental (Kbar k F) t :=
    fun h ↦ ht (mem_algebraicClosure_iff.mpr (h.restrictScalars k))
  have hd : Algebra.trdeg (Kbar k F) (Ω F) = 1 := by
    have h1 := trdeg_add_eq (A := Ω F) k (Kbar k F)
    have h2 := trdeg_add_eq (A := Ω F) k F
    rw [trdeg_eq_zero (R := k) (A := Kbar k F), zero_add] at h1
    rw [trdeg_eq_zero (R := F) (A := Ω F), add_zero, hF.trdeg_eq_one] at h2
    rw [h1, ← h2]
  exact (algebraicIndependent_unique_type_iff.mpr htr
    ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hd]; simp)

/-- A polynomial denominator clears all horizontal poles away from zero and infinity. -/
private theorem exists_collar_denominator (hF : IsCurveFunctionField k F)
    (Y : IntermediateField K₀ (Ω F)) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (y : Ω F) (hy : y ∈ Y) :
    ∃ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 ∧ d * y ∈ collarRing Y t := by
  let R := Algebra.adjoin (Kbar k F) {(t : Ω F)}
  have : Algebra.IsAlgebraic R (Ω F) := by
    have ha := (isTranscendenceBasis_of_notMem hF ht).isAlgebraic
    rwa [Set.range_const] at ha
  obtain ⟨d, hd0, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) y).exists_integral_multiple
  have ht0 : t ≠ 0 := fun he ↦ ht (he ▸ (Kbar k F).zero_mem)
  have hR (d : R) : (d : Ω F) ∈ collarRing Y t :=
    laurent_mem_collarRing Y ht0 (Algebra.adjoin_mono (by simp) d.property)
  refine ⟨d, d.property, fun he ↦ hd0 (Subtype.ext he), Y.mul_mem (hR d).1 hy, ?_⟩
  intro P V hV hunit
  let j := (algebraMap R (Ω F)).codRestrict V.toSubring (fun a ↦ (hR a).2 P V hV hunit)
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
    (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl) hint)

/-- Match the leading residue of `t` by rescaling an element of the prescribed value. -/
private theorem exists_rescaled_pow [CharZero k] {V : ValuationSubring (Ω F)}
    (hres : ∀ z : Ω F, V.valuation z = 1 → ∃ c : Kbar k F, V.valuation ((c : Ω F) - z) < 1)
    {Y : IntermediateField K₀ (Ω F)} {t : K₀} (ht : (t : Ω F) ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hdiv : ∃ y ∈ Y, V.valuation y ^ ℓ = V.valuation (t : Ω F)) :
    ∃ z : Y, V.valuation ((t : Ω F)⁻¹ * (z : Ω F) ^ ℓ - 1) < 1 := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  obtain ⟨y, hy, hval⟩ := hdiv
  let w := (t : Ω F)⁻¹ * y ^ ℓ
  have hw : V.valuation w = 1 := by
    rw [show w = _ from rfl, map_mul, map_pow, map_inv₀, hval,
      inv_mul_cancel₀ (V.valuation.ne_zero_iff.mpr ht)]
  obtain ⟨c, hc⟩ := hres w⁻¹ (by rw [map_inv₀, hw, inv_one])
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hℓ
  have hγY : (γ : Ω F) ∈ Y :=
    Y.algebraMap_mem ⟨γ, IntermediateField.subset_adjoin F _ γ.2⟩
  refine ⟨⟨y * γ, Y.mul_mem hy hγY⟩, ?_⟩
  change V.valuation ((t : Ω F)⁻¹ * (y * (γ : Ω F)) ^ ℓ - 1) < 1
  have hw0 : w ≠ 0 := fun e ↦ by simp [e] at hw
  rw [mul_pow, ← mul_assoc, show (γ : Ω F) ^ ℓ = c by rw [← hγ]; rfl]
  change V.valuation (w * (c : Ω F) - 1) < 1
  rw [show w * (c : Ω F) - 1 = w * (c - w⁻¹) by rw [mul_sub, mul_inv_cancel₀ hw0],
    map_mul, hw, one_mul]
  exact hc

end IrrationalLevel

section IrrationalFibre

open Polynomial

section LevelOrder

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- A natural power of an integer power. -/
private theorem zpow_pow {G : Type*} [DivisionMonoid G] (y : G) (m : ℤ) (c : ℕ) :
    (y ^ m) ^ c = y ^ (m * c) := by
  rw [← zpow_natCast, ← zpow_mul]

/-- **Order at an irrational level.** If `u ^ n = π ^ a * τ ^ b` and `w ^ n' = π ^ a' * τ ^ b'`,
then `(a + b x) / n < (a' + b' x) / n'` gives `w < u`. -/
private theorem lt_of_level {π τ u w : Γ₀} (hπ0 : π ≠ 0) (hπ1 : π < 1) (hτ0 : τ ≠ 0)
    {x : ℝ} (hx : 0 < x)
    (hlev : ∀ i n : ℕ, 0 < n → ((i : ℝ) / n < x → τ ^ n ≤ π ^ i) ∧
      (x < (i : ℝ) / n → π ^ i ≤ τ ^ n))
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') {a b a' b' : ℤ} (hu : u ^ n = π ^ a * τ ^ b)
    (hw : w ^ n' = π ^ a' * τ ^ b') (h : (a + b * x) / n < (a' + b' * x) / n') : w < u := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hA : 0 < ((a' * n - a * n' : ℤ) : ℝ) + ((b' * n - b * n' : ℤ) : ℝ) * x := by
    rw [div_lt_div_iff₀ hnr hnr'] at h
    push_cast
    linarith
  have hcore := DeepLevels.IsLevel.zpow_mul_zpow_lt_one hlev (zero_lt_iff.mpr hπ0) hπ1 hx hA
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hu
    exact mul_ne_zero (zpow_ne_zero _ hπ0) (zpow_ne_zero _ hτ0) hu.symm
  have hun : u ^ (n * n') = π ^ (a * n') * τ ^ (b * n') := by
    rw [pow_mul, hu, mul_pow, zpow_pow, zpow_pow]
  have hwn : w ^ (n * n') =
      π ^ (a' * n - a * n') * τ ^ (b' * n - b * n') * u ^ (n * n') := by
    rw [hun, mul_comm n n', pow_mul, hw, mul_pow, zpow_pow, zpow_pow, mul_mul_mul_comm,
      ← zpow_add₀ hπ0, ← zpow_add₀ hτ0, sub_add_cancel, sub_add_cancel]
  refine lt_of_pow_lt_pow_left₀ (n * n') zero_le ?_
  rw [hwn]
  exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hu0) _) hcore

/-- At an irrational level, equal values have equal exponents: if `u ^ n = π ^ a * τ ^ b` and
`u ^ n' = π ^ a' * τ ^ b'`, then `a n' = a' n` and `b n' = b' n`. -/
private theorem eq_of_level {π τ u : Γ₀} (hπ0 : π ≠ 0) (hπ1 : π < 1) (hτ0 : τ ≠ 0)
    {x : ℝ} (hx : 0 < x) (hxi : Irrational x)
    (hlev : ∀ i n : ℕ, 0 < n → ((i : ℝ) / n < x → τ ^ n ≤ π ^ i) ∧
      (x < (i : ℝ) / n → π ^ i ≤ τ ^ n))
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') {a b a' b' : ℤ} (hu : u ^ n = π ^ a * τ ^ b)
    (hu' : u ^ n' = π ^ a' * τ ^ b') : a * n' = a' * n ∧ b * n' = b' * n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have heq : (a + b * x) / n = (a' + b' * x) / n' := by
    rcases lt_trichotomy ((a + b * x) / n) ((a' + b' * x) / n') with h | h | h
    · exact absurd (lt_of_level hπ0 hπ1 hτ0 hx hlev hn hn' hu hu' h) (lt_irrefl u)
    · exact h
    · exact absurd (lt_of_level hπ0 hπ1 hτ0 hx hlev hn' hn hu' hu h) (lt_irrefl u)
  rw [div_eq_div_iff hnr.ne' hnr'.ne'] at heq
  have h0 := DeepLevels.eq_zero_of_irrational hxi (A := a * n' - a' * n) (B := b * n' - b' * n)
    (by push_cast; linarith)
  omega

/-- At an irrational level, values compare as their exponents: if `u ^ n = π ^ a * τ ^ b` and
`w ^ n' = π ^ a' * τ ^ b'`, then `u ≤ w` if and only if `(a' + b' x) / n' ≤ (a + b x) / n`. -/
private theorem le_iff_of_level {π τ u w : Γ₀} (hπ0 : π ≠ 0) (hπ1 : π < 1) (hτ0 : τ ≠ 0)
    {x : ℝ} (hx : 0 < x) (hxi : Irrational x)
    (hlev : ∀ i n : ℕ, 0 < n → ((i : ℝ) / n < x → τ ^ n ≤ π ^ i) ∧
      (x < (i : ℝ) / n → π ^ i ≤ τ ^ n))
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') {a b a' b' : ℤ} (hu : u ^ n = π ^ a * τ ^ b)
    (hw : w ^ n' = π ^ a' * τ ^ b') : u ≤ w ↔ (a' + b' * x) / n' ≤ (a + b * x) / n := by
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ (lt_of_level hπ0 hπ1 hτ0 hx hlev hn hn' hu hw hlt).not_ge h,
    fun h ↦ ?_⟩
  rcases h.lt_or_eq with hlt | heq
  · exact (lt_of_level hπ0 hπ1 hτ0 hx hlev hn' hn hw hu hlt).le
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr' : (0 : ℝ) < n' := by exact_mod_cast hn'
  rw [div_eq_div_iff hnr'.ne' hnr.ne'] at heq
  obtain ⟨h1, h2⟩ := DeepLevels.eq_zero_of_irrational hxi (A := a' * n - a * n')
    (B := b' * n - b * n')
    (by push_cast; linarith)
  refine le_of_pow_le_pow_left₀ (Nat.mul_pos hn hn').ne' zero_le (le_of_eq ?_)
  rw [pow_mul, hu, mul_comm n n', pow_mul, hw, mul_pow, mul_pow, zpow_pow, zpow_pow, zpow_pow,
    zpow_pow, show a * n' = a' * n by omega, show b * n' = b' * n by omega]

end LevelOrder

/-- **Values of algebraic elements are torsion.** If a positive power of each nonzero value
`v (f a)` is a product of integer powers of `π` and `τ`, then so is a positive power of the
value of each nonzero root of a polynomial over `A` with nonzero image under `f`: the largest
term of the sum is attained twice. -/
private theorem exists_pow_eq_zpow_mul_zpow {L A Γ₀ : Type*} [Field L] [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (f : A →+* L) {π τ : Γ₀}
    (hπ : π ≠ 0) (hτ : τ ≠ 0) {q : A[X]} (hq : q.map f ≠ 0) {y : L} (hy : y ≠ 0)
    (hqy : (q.map f).eval y = 0)
    (h : ∀ a, f a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ m₁ m₂ : ℤ, v (f a) ^ n = π ^ m₁ * τ ^ m₂) :
    ∃ n : ℕ, 0 < n ∧ ∃ m₁ m₂ : ℤ, v y ^ n = π ^ m₁ * τ ^ m₂ := by
  obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow v hq hy hqy
  simp only [coeff_map] at hi hj hv
  obtain ⟨ni, hni, ai, bi, hai⟩ := h _ hi
  obtain ⟨nj, hnj, aj, bj, haj⟩ := h _ hj
  have hvj : v (f (q.coeff j)) ≠ 0 := (Valuation.ne_zero_iff v).mpr hj
  refine ⟨(j - i) * (ni * nj), Nat.mul_pos (Nat.sub_pos_of_lt hij) (Nat.mul_pos hni hnj),
    ai * nj - aj * ni, bi * nj - bj * ni, ?_⟩
  have hyv : v y ^ (j - i) = v (f (q.coeff i)) / v (f (q.coeff j)) := by
    rw [hv, mul_div_cancel_left₀ _ hvj]
  rw [pow_mul, hyv, div_pow, pow_mul, hai, mul_comm ni nj, pow_mul, haj, mul_pow, mul_pow,
    zpow_pow, zpow_pow, zpow_pow, zpow_pow, zpow_sub₀ hπ, zpow_sub₀ hτ, mul_comm (aj : ℤ),
    mul_comm (bj : ℤ), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

/-- **Residues over an algebraically closed subfield.** Let `K` be algebraically closed,
`φ : K → L` and `v z ≤ 1`. If a polynomial `g` over `K` has `v (g(z)) < v (φ (g_j))` for some
coefficient `g_j`, then `v (z - φ c) < 1` for some `c ∈ K`. Split off a linear factor
`X - α` of `g`: unless `v (z - φ α) < 1`, the value of `z - φ α` bounds the growth of the
coefficients under multiplication by `X - α`, and the cofactor satisfies the same
hypothesis. -/
private theorem exists_valuation_sub_lt_one {K L Γ₀ : Type*} [Field K] [IsAlgClosed K]
    [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (φ : K →+* L) {z : L}
    (hz : v z ≤ 1) (g : K[X]) (j : ℕ) (hg : v ((g.map φ).eval z) < v (φ (g.coeff j))) :
    ∃ c : K, v (z - φ c) < 1 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, g.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing g j with
  | _ n ih =>
  have hdeg : 0 < g.natDegree := by
    by_contra h0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), Polynomial.map_C, eval_C,
      coeff_C] at hg
    split_ifs at hg
    · exact lt_irrefl _ hg
    · simp only [map_zero] at hg
      exact not_lt_zero hg
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  set h := g /ₘ (X - C α) with hh
  have hgh : (X - C α) * h = g := mul_divByMonic_eq_iff_isRoot.mpr hα
  by_cases hzα : v (z - φ α) < 1
  · exact ⟨α, hzα⟩
  push Not at hzα
  set D := v (z - φ α)
  have hαD : v (φ α) ≤ D := by
    rcases le_or_gt (v (φ α)) 1 with h1 | h1
    · exact h1.trans hzα
    · exact (Valuation.map_sub_eq_of_lt_right _ (hz.trans_lt h1)).ge
  have hh0 : h ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hgh
    rw [← hgh] at hdeg
    simp at hdeg
  obtain ⟨j', -, hj'⟩ := h.support.exists_max_image (fun i ↦ v (φ (h.coeff i)))
    (nonempty_support_iff.mpr hh0)
  set M := v (φ (h.coeff j'))
  have hM (i : ℕ) : v (φ (h.coeff i)) ≤ M := by
    by_cases hi : i ∈ h.support
    · exact hj' i hi
    · rw [notMem_support_iff.mp hi, map_zero, map_zero]
      exact zero_le
  have hcoef (i : ℕ) : v (φ (g.coeff i)) ≤ D * M := by
    rw [← hgh, mul_comm]
    cases i with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, map_neg,
        Valuation.map_neg, map_mul, Valuation.map_mul, mul_comm D]
      exact mul_le_mul' (hM 0) hαD
    | succ i =>
      rw [coeff_mul_X_sub_C, map_sub, map_mul]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · calc v (φ (h.coeff i)) ≤ 1 * M := by rw [one_mul]; exact hM i
          _ ≤ D * M := mul_le_mul_left hzα M
      · rw [Valuation.map_mul, mul_comm D]
        exact mul_le_mul' (hM _) hαD
  have heval : (g.map φ).eval z = (z - φ α) * (h.map φ).eval z := by
    rw [← hgh, Polynomial.map_mul, eval_mul, Polynomial.map_sub, map_X, Polynomial.map_C,
      eval_sub, eval_X, eval_C]
  have hlt : v ((h.map φ).eval z) < M := by
    have h1 := hg.trans_le (hcoef j)
    rw [heval, Valuation.map_mul] at h1
    by_contra hge
    exact h1.not_ge (mul_le_mul_right (not_lt.mp hge) D)
  have hdeg' : h.natDegree < n := by
    rw [← hn, hh, natDegree_divByMonic _ (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  exact ih _ hdeg' h j' hlt rfl

/-- **A valuation subring has finitely many extensions to a finite extension.** By the
fundamental inequality, `r` distinct extensions to `L` give `r ≤ [L : K]`. -/
private theorem finite_comap_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (O : ValuationSubring K) :
    {w : ValuationSubring L | w.comap (algebraMap K L) = O}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K L + 1)
  have hw (i : s) : (i : ValuationSubring L).comap (algebraMap K L) = O := hs i.2
  have h := FundamentalInequality.sum_le_finrank (V := O)
    (w := fun i : s ↦ (i : ValuationSubring L)) hw Subtype.val_injective (m := fun _ ↦ 1)
    (fun _ _ ↦ 1) fun i ↦ by
      let := FundamentalInequality.residueAlgebra (hw i)
      exact LinearIndependent.of_subsingleton (0 : Fin 1) one_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
    hcard] at h
  omega

/-- **Rank one at an irrational level.** Let `π` be topologically nilpotent for `V`, let `τ`
sit at an irrational level `x > 0` relative to `π`, and let every value be torsion over the
values of `π` and `τ`. Then `V` is maximal: `π ^ a τ ^ b ↦ a + b x` orders the values in `ℝ`,
so some power of any value above one exceeds any given value. -/
private theorem isCoatom_of_level {M : Type*} [Field M] (V : ValuationSubring M) {π τ : M}
    (hπ0 : π ≠ 0) (hπ1 : V.valuation π < 1) (hτ0 : τ ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxi : Irrational x)
    (hlev : ∀ i n : ℕ, 0 < n → ((i : ℝ) / n < x → V.valuation τ ^ n ≤ V.valuation π ^ i) ∧
      (x < (i : ℝ) / n → V.valuation π ^ i ≤ V.valuation τ ^ n))
    (htor : ∀ y : M, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ a b : ℤ,
      V.valuation y ^ n = V.valuation π ^ a * V.valuation τ ^ b) :
    IsCoatom V := by
  have hπ0' : V.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have hτ0' : V.valuation τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ0
  refine ⟨fun htop ↦ ?_, fun Z hZ ↦ ?_⟩
  · have hi : π⁻¹ ∈ V := htop ▸ ValuationSubring.mem_top _
    rw [← V.valuation_le_one_iff, map_inv₀] at hi
    exact ((one_lt_inv₀ (zero_lt_iff.mpr hπ0')).mpr hπ1).not_ge hi
  obtain ⟨z, hzZ, hzV⟩ := Set.exists_of_ssubset hZ
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzV V.zero_mem
  have hz1 : 1 < V.valuation z := by
    rw [← not_le, V.valuation_le_one_iff]
    exact hzV
  obtain ⟨n, hn, a, b, hab⟩ := htor z hz0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : V.ValueGroup) ^ 1 = V.valuation π ^ (0 : ℤ) * V.valuation τ ^ (0 : ℤ) := by
    simp
  have hE : (a + b * x) / n < 0 := by
    rcases lt_trichotomy ((a + b * x) / n) 0 with h | h | h
    · exact h
    · obtain ⟨rfl, rfl⟩ := DeepLevels.eq_zero_of_irrational hxi (A := a) (B := b)
        ((div_eq_zero_iff.mp h).resolve_right hnr.ne')
      rw [zpow_zero, zpow_zero, mul_one] at hab
      exact absurd hab (one_lt_pow₀ hz1 hn.ne').ne'
    · have := lt_of_level hπ0' hπ1 hτ0' hx hlev one_pos hn h1 hab (by simpa using h)
      exact absurd hz1 this.not_gt
  refine eq_top_iff.mpr fun y _ ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Z.zero_mem
  obtain ⟨n', hn', a', b', hab'⟩ := htor y hy0
  obtain ⟨N, hN⟩ := exists_nat_gt (((a' + b' * x) / n') / ((a + b * x) / n))
  have hzN : V.valuation (z ^ N) ^ n = V.valuation π ^ (a * N) * V.valuation τ ^ (b * N) := by
    rw [map_pow, ← pow_mul, mul_comm, pow_mul, hab, mul_pow, zpow_pow, zpow_pow]
  have hlt : V.valuation y < V.valuation (z ^ N) := by
    refine lt_of_level hπ0' hπ1 hτ0' hx hlev hn hn' hzN hab' ?_
    have h2 : (((a * N : ℤ) : ℝ) + ((b * N : ℤ) : ℝ) * x) / n = N * ((a + b * x) / n) := by
      push_cast
      ring
    rw [h2]
    exact (div_lt_iff_of_neg hE).mp hN
  have hzN0 : z ^ N ≠ 0 := pow_ne_zero N hz0
  have hyz : y / z ^ N ∈ V := by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hzN0))).mpr hlt.le
  rw [show y = y / z ^ N * z ^ N by rw [div_mul_cancel₀ _ hzN0]]
  exact mul_mem (hZ.le hyz) (pow_mem hzZ N)

/-- Two valuation subrings agreeing on `k̄` give the same elements of `k̄` the value one. -/
private theorem valuation_eq_one_iff_of_agree {V W : ValuationSubring (Ω F)}
    (hVW : ∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) {y : Ω F} (hy : y ∈ Kbar k F) :
    V.valuation y = 1 ↔ W.valuation y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have key (U : ValuationSubring (Ω F)) : U.valuation y = 1 ↔ y ∈ U ∧ y⁻¹ ∈ U := by
    rw [← U.valuation_le_one_iff, ← U.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).mpr hy0), le_antisymm_iff]
  rw [key, key, hVW ⟨y, hy⟩, hVW ⟨y⁻¹, inv_mem hy⟩]

section Constants

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] k]

/-- The value of a nonzero `p`-adic number at a valuation subring containing the image of
`ℤ_p` is the power of the value of `p` given by its `p`-adic valuation. -/
private theorem valuation_padic {V : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ V)
    {a : ℚ_[p]} (ha : a ≠ 0) :
    V.valuation (algebraMap k (Ω F) (algebraMap ℚ_[p] k a)) =
      V.valuation (p : Ω F) ^ a.valuation := by
  let ι : ℚ_[p] →+* Ω F := (algebraMap k (Ω F)).comp (algebraMap ℚ_[p] k)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpr : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set u : ℚ_[p] := a * (p : ℚ_[p]) ^ (-a.valuation) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation ha, neg_neg,
      ← zpow_add₀ hpr.ne', neg_add_cancel, zpow_zero]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hV1 : V.valuation (ι u) = 1 := by
    have h1 := (V.valuation_le_one_iff _).mpr (hW u hu.le)
    have h2 := (V.valuation_le_one_iff _).mpr (hW u⁻¹ (by rw [norm_inv, hu, inv_one]))
    change V.valuation (ι u⁻¹) ≤ 1 at h2
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr
      ((map_ne_zero ι).mpr hu0))] at h2
    exact le_antisymm h1 h2
  have ha' : a = u * (p : ℚ_[p]) ^ a.valuation := by
    rw [hu_def, mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
  have hιa : ι a = ι u * (p : Ω F) ^ a.valuation := by
    conv_lhs => rw [ha']
    rw [map_mul, map_zpow₀, map_natCast]
  change V.valuation (ι a) = _
  rw [hιa, map_mul, map_zpow₀, hV1, one_mul]

variable [FiniteDimensional ℚ_[p] k]

/-- **Values of constants are rational powers of the value of `p`.** For a valuation subring
`W` of `Ω` containing the image of `ℤ_p`, every nonzero `c ∈ k̄` has `|c| ^ n = |p| ^ m` for
some `n > 0`, and so for every valuation subring agreeing with `W` on `k̄`. Elements of `k`
are algebraic over `ℚ_p`, and those of `k̄` over `k`: the largest term of an algebraic
relation is attained twice. -/
private theorem exists_pow_eq_zpow_of_Kbar {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (c : Kbar k F) (hc : c ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m := by
  let ι : ℚ_[p] →+* Ω F := (algebraMap k (Ω F)).comp (algebraMap ℚ_[p] k)
  have hp0 : (p : Ω F) ≠ 0 := by
    rw [← map_natCast ι p]
    exact (map_ne_zero ι).mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hπ : W.valuation (p : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
  -- Elements of `k`.
  have hk (b : k) (hb : algebraMap k (Ω F) b ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∃ m₁ m₂ : ℤ,
      W.valuation (algebraMap k (Ω F) b) ^ n = W.valuation (p : Ω F) ^ m₁ * 1 ^ m₂ := by
    obtain ⟨q, hq, hqb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) b
    refine exists_pow_eq_zpow_mul_zpow W.valuation ι hπ one_ne_zero
      ((Polynomial.map_ne_zero_iff ι.injective).mpr hq) hb ?_ fun a ha ↦
        ⟨1, one_pos, a.valuation, 0, ?_⟩
    · rw [eval_map, ← hom_eval₂, ← aeval_def, hqb, map_zero]
    · have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h, map_zero])
      rw [pow_one, zpow_zero, mul_one]
      exact valuation_padic hW ha0
  -- Elements of `k̄`.
  have hc0 : (c : Ω F) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  obtain ⟨q, hq, hqc⟩ := mem_algebraicClosure_iff.mp c.2
  obtain ⟨n, hn, m, m₂, hm⟩ := exists_pow_eq_zpow_mul_zpow W.valuation (algebraMap k (Ω F)) hπ
    one_ne_zero ((Polynomial.map_ne_zero_iff (algebraMap k (Ω F)).injective).mpr hq) hc0
    (by rwa [eval_map_algebraMap]) hk
  rw [one_zpow, mul_one] at hm
  refine ⟨n, hn, m, fun V hVW ↦ ?_⟩
  -- Transfer from `W` to `V`.
  have hmem : (c : Ω F) ^ n * ((p : Ω F) ^ m)⁻¹ ∈ Kbar k F :=
    mul_mem (pow_mem c.2 n) (inv_mem (zpow_mem (natCast_mem _ p) m))
  have hW1 : W.valuation ((c : Ω F) ^ n * ((p : Ω F) ^ m)⁻¹) = 1 := by
    rw [map_mul, map_pow, map_inv₀, map_zpow₀, hm, mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
  have hV1 := (valuation_eq_one_iff_of_agree hVW hmem).mpr hW1
  rw [map_mul, map_pow, map_inv₀, map_zpow₀, mul_inv_eq_one₀
    (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hp0))] at hV1
  exact hV1

end Constants

/-- At a point of the level, `p` is topologically nilpotent. -/
private theorem valuation_natCast_lt_one {p : ℕ} {W : ValuationSubring (Ω F)} {t : K₀} {x : ℝ}
    {V : ValuationSubring (Ω F)} (hV : AtCollarLevel p W t x V) (hp : (p : Ω F)⁻¹ ∉ W) :
    V.valuation (p : Ω F) < 1 := by
  by_contra! hle
  apply hp
  have hi : (p : Ω F)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hle
  simpa using (hV.1 ((p : Kbar k F)⁻¹)).mp (by simpa using hi)

/-- The value of a monomial `c tᵐ` at a point agreeing with `W` on `k̄`, from a uniform
expression of the value of `c` as a rational power of the value of `p`. -/
private theorem valuation_monomial_pow {p : ℕ} {W V : ValuationSubring (Ω F)}
    (hVW : ∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) {c : Kbar k F} {n : ℕ} {a : ℤ}
    (hc : ∀ V : ValuationSubring (Ω F), (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
      V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ a) (t : Ω F) (m : ℕ) :
    V.valuation ((c : Ω F) * t ^ m) ^ n =
      V.valuation (p : Ω F) ^ a * V.valuation t ^ ((m * n : ℕ) : ℤ) := by
  rw [map_mul, mul_pow, hc V hVW, map_pow, ← pow_mul, zpow_natCast]

/-- **The dominant term at an irrational level.** If the values of nonzero constants are
rational powers of the value of `p`, the terms `cᵢ tⁱ` of a nonzero polynomial in `t` have
pairwise distinct exponents `v(cᵢ) + i x` (with `v(p) = 1`), independent of the point of the
level. The term of least exponent dominates at every point of the level. -/
private theorem exists_dominant_term {p : ℕ} {W : ValuationSubring (Ω F)}
    (hp : (p : Ω F)⁻¹ ∉ W) {t : K₀} (ht0 : (t : Ω F) ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxi : Irrational x)
    (hconst : ∀ c : Kbar k F, c ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m)
    (d : Ω F) (hd : d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}) (hd0 : d ≠ 0) :
    ∃ (c : Kbar k F) (m : ℕ), ∀ V, AtCollarLevel p W t x V →
      V.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
        V.valuation ((c : Ω F) * (t : Ω F) ^ m) := by
  classical
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  have hP : P ≠ 0 := by
    rintro rfl
    exact hd0 (map_zero _)
  have hc' (c : Kbar k F) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, c ≠ 0 → ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m := by
    by_cases hc : c = 0
    · exact ⟨1, one_pos, 0, fun h ↦ (h hc).elim⟩
    · obtain ⟨n, hn, m, hm⟩ := hconst c hc
      exact ⟨n, hn, m, fun _ ↦ hm⟩
  choose nc hnc mc hmc using hc'
  let E : ℕ → ℝ := fun i ↦ (mc (P.coeff i) : ℝ) / nc (P.coeff i) + i * x
  obtain ⟨i₀, hi₀, hmin⟩ := P.support.exists_min_image E (nonempty_support_iff.mpr hP)
  refine ⟨P.coeff i₀, i₀, fun V hV ↦ ?_⟩
  have hπ1 := valuation_natCast_lt_one hV hp
  have hπ0 : V.valuation (p : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
  have hτ0 : V.valuation (t : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  have hrep (i : ℕ) (hi : i ∈ P.support) :=
    valuation_monomial_pow hV.1 (hmc _ (mem_support_iff.mp hi)) (t : Ω F) i
  have hE (i : ℕ) : ((mc (P.coeff i) : ℝ) +
      ((i * nc (P.coeff i) : ℕ) : ℤ) * x) / nc (P.coeff i) = E i := by
    have : (nc (P.coeff i) : ℝ) ≠ 0 := by exact_mod_cast (hnc _).ne'
    simp only [E]
    push_cast
    field_simp
  have hlt (i : ℕ) (hi : i ∈ P.support) (hne : i ≠ i₀) :
      V.valuation ((P.coeff i : Ω F) * (t : Ω F) ^ i) <
        V.valuation ((P.coeff i₀ : Ω F) * (t : Ω F) ^ i₀) := by
    have hEne : E i₀ ≠ E i := by
      intro heq
      have hne' : ((i₀ : ℤ) - i) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
      apply (hxi.intCast_mul hne').ne_rat
        ((mc (P.coeff i) : ℚ) / nc (P.coeff i) - (mc (P.coeff i₀) : ℚ) / nc (P.coeff i₀))
      simp only [E] at heq
      push_cast
      linarith
    refine lt_of_level hπ0 hπ1 hτ0 hx hV.2 (hnc _) (hnc _) (hrep i₀ hi₀) (hrep i hi) ?_
    rw [hE i₀, hE i]
    exact lt_of_le_of_ne (hmin i hi) hEne
  have hsum : aeval (t : Ω F) P - (P.coeff i₀ : Ω F) * (t : Ω F) ^ i₀ =
      ∑ i ∈ P.support.erase i₀, (P.coeff i : Ω F) * (t : Ω F) ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hi₀]
    simp only [IntermediateField.algebraMap_apply]
    ring
  rw [show (aeval (t : Ω F)).toRingHom P = aeval (t : Ω F) P from rfl, hsum]
  have hne0 : V.valuation ((P.coeff i₀ : Ω F) * (t : Ω F) ^ i₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero
      (fun h ↦ mem_support_iff.mp hi₀ (Subtype.ext h)) (pow_ne_zero _ ht0))
  exact Valuation.map_sum_lt _ hne0 fun i hi ↦
    hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

/-- **Values at the level are torsion over those of `p` and `t`.** Polynomials in `t` take
the value of their dominant term, and `Ω` is algebraic over `k̄[t]`. -/
private theorem exists_pow_eq_of_atCollarLevel {p : ℕ} {W : ValuationSubring (Ω F)}
    {t : K₀} {x : ℝ}
    (hconst : ∀ c : Kbar k F, c ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m)
    (hdom : ∀ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 →
      ∃ (c : Kbar k F) (m : ℕ), ∀ V, AtCollarLevel p W t x V →
        V.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
          V.valuation ((c : Ω F) * (t : Ω F) ^ m))
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (Kbar k F) {(t : Ω F)}) (Ω F))
    (hp0 : (p : Ω F) ≠ 0) (ht0 : (t : Ω F) ≠ 0)
    {V : ValuationSubring (Ω F)} (hV : AtCollarLevel p W t x V) (y : Ω F) (hy : y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ a b : ℤ,
      V.valuation y ^ n = V.valuation (p : Ω F) ^ a * V.valuation (t : Ω F) ^ b := by
  set R := Algebra.adjoin (Kbar k F) {(t : Ω F)}
  have hR : Function.Injective (algebraMap R (Ω F)) := Subtype.val_injective
  obtain ⟨q, hq, hqy⟩ := halg.isAlgebraic y
  refine exists_pow_eq_zpow_mul_zpow V.valuation (algebraMap R (Ω F))
    ((Valuation.ne_zero_iff _).mpr hp0) ((Valuation.ne_zero_iff _).mpr ht0)
    ((Polynomial.map_ne_zero_iff hR).mpr hq) hy (by rwa [eval_map_algebraMap]) fun z hz ↦ ?_
  obtain ⟨c, m, hcm⟩ := hdom z z.2 hz
  have h1 := hcm V hV
  have hzv : V.valuation (z : Ω F) = V.valuation ((c : Ω F) * (t : Ω F) ^ m) :=
    Valuation.map_eq_of_sub_lt _ h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨n, hn, a, ha⟩ := hconst c hc0
  refine ⟨n, hn, a, ((m * n : ℕ) : ℤ), ?_⟩
  change V.valuation (z : Ω F) ^ n = _
  rw [hzv]
  exact valuation_monomial_pow hV.1 ha _ _

/-- **Points of the level agree on `k̄(t)`.** A quotient of polynomials in `t` lies in the
valuation ring when the dominant term of the numerator is at most that of the denominator; at
an irrational level this compares exponents independent of the point. -/
private theorem mem_of_mem_of_atCollarLevel {p : ℕ} {W : ValuationSubring (Ω F)}
    (hp : (p : Ω F)⁻¹ ∉ W) {t : K₀} (ht0 : (t : Ω F) ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxi : Irrational x)
    (hconst : ∀ c : Kbar k F, c ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m)
    (hdom : ∀ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 →
      ∃ (c : Kbar k F) (m : ℕ), ∀ V, AtCollarLevel p W t x V →
        V.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
          V.valuation ((c : Ω F) * (t : Ω F) ^ m))
    {V₁ V₂ : ValuationSubring (Ω F)} (h₁ : AtCollarLevel p W t x V₁)
    (h₂ : AtCollarLevel p W t x V₂) {u : Ω F}
    (hu : u ∈ IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) (h : u ∈ V₁) : u ∈ V₂ := by
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hu
  by_cases hr : aeval (t : Ω F) r = 0
  · rw [hr, zero_div]
    exact V₂.zero_mem
  by_cases hs : aeval (t : Ω F) s = 0
  · rw [hs, div_zero]
    exact V₂.zero_mem
  obtain ⟨cr, mr, hcr⟩ := hdom _ (aeval_mem_adjoin_singleton _ _) hr
  obtain ⟨cs, ms, hcs⟩ := hdom _ (aeval_mem_adjoin_singleton _ _) hs
  have hc0 {c : Kbar k F} {m : ℕ} {d : Ω F}
      (hcm : V₁.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
        V₁.valuation ((c : Ω F) * (t : Ω F) ^ m)) : c ≠ 0 := by
    rintro rfl
    simp at hcm
  obtain ⟨nr, hnr, ar, har⟩ := hconst cr (hc0 (hcr V₁ h₁))
  obtain ⟨ns, hns, as, has⟩ := hconst cs (hc0 (hcs V₁ h₁))
  have key {V : ValuationSubring (Ω F)} (hV : AtCollarLevel p W t x V) :
      aeval (t : Ω F) r / aeval (t : Ω F) s ∈ V ↔ (as + ((ms * ns : ℕ) : ℤ) * x) / ns ≤
        (ar + ((mr * nr : ℕ) : ℤ) * x) / nr := by
    rw [← V.valuation_le_one_iff, map_div₀,
      div_le_one₀ ((Valuation.pos_iff _).mpr hs), Valuation.map_eq_of_sub_lt _ (hcr V hV),
      Valuation.map_eq_of_sub_lt _ (hcs V hV)]
    exact le_iff_of_level ((Valuation.ne_zero_iff _).mpr hp0) (valuation_natCast_lt_one hV hp)
      ((Valuation.ne_zero_iff _).mpr ht0) hx hxi hV.2 hnr hns
      (valuation_monomial_pow hV.1 har _ _) (valuation_monomial_pow hV.1 has _ _)
  exact (key h₂).mpr ((key h₁).mp h)

/-- **The residue field at the level is that of the constants.** A unit `z` is a root of a
nonzero polynomial over `k̄[t]`. By irrationality of the level, the dominant terms of its
coefficients of largest value share the same power of `t`, and their constants give a
polynomial over `k̄` whose value at `z` falls below that of its largest coefficient. Since
`k̄` is algebraically closed, `z` is congruent to a constant. -/
private theorem exists_sub_lt_one_of_atCollarLevel {p : ℕ} {W : ValuationSubring (Ω F)}
    (hp : (p : Ω F)⁻¹ ∉ W) {t : K₀} (ht0 : (t : Ω F) ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxi : Irrational x)
    (hconst : ∀ c : Kbar k F, c ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ∀ V : ValuationSubring (Ω F),
      (∀ c' : Kbar k F, (c' : Ω F) ∈ V ↔ (c' : Ω F) ∈ W) →
        V.valuation (c : Ω F) ^ n = V.valuation (p : Ω F) ^ m)
    (hdom : ∀ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 →
      ∃ (c : Kbar k F) (m : ℕ), ∀ V, AtCollarLevel p W t x V →
        V.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
          V.valuation ((c : Ω F) * (t : Ω F) ^ m))
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (Kbar k F) {(t : Ω F)}) (Ω F))
    {V : ValuationSubring (Ω F)} (hV : AtCollarLevel p W t x V) (z : Ω F)
    (hz : V.valuation z = 1) : ∃ c : Kbar k F, V.valuation ((c : Ω F) - z) < 1 := by
  classical
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have hπ1 := valuation_natCast_lt_one hV hp
  have hπ0 : V.valuation (p : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
  have hτ0 : V.valuation (t : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  obtain ⟨q, hq, hqz⟩ := halg.isAlgebraic z
  -- The dominant monomials of the coefficients.
  have hd' (i : ℕ) : ∃ (c : Kbar k F) (m : ℕ), (q.coeff i : Ω F) ≠ 0 →
      V.valuation ((q.coeff i : Ω F) - (c : Ω F) * (t : Ω F) ^ m) <
        V.valuation ((c : Ω F) * (t : Ω F) ^ m) := by
    by_cases h : (q.coeff i : Ω F) = 0
    · exact ⟨0, 0, fun h' ↦ (h' h).elim⟩
    · obtain ⟨c, m, hcm⟩ := hdom _ (q.coeff i).2 h
      exact ⟨c, m, fun _ ↦ hcm V hV⟩
  choose c m hcm using hd'
  have hQ (i : ℕ) (hi : i ∈ q.support) : (q.coeff i : Ω F) ≠ 0 := fun h ↦
    mem_support_iff.mp hi (Subtype.ext h)
  have hc0 (i : ℕ) (hi : i ∈ q.support) : c i ≠ 0 := by
    intro h0
    have := hcm i (hQ i hi)
    rw [h0] at this
    simp at this
  obtain ⟨i₀, hi₀, hmax⟩ := q.support.exists_max_image
    (fun i ↦ V.valuation ((c i : Ω F) * (t : Ω F) ^ m i)) (nonempty_support_iff.mpr hq)
  set μ := V.valuation ((c i₀ : Ω F) * (t : Ω F) ^ m i₀) with hμ
  have hμ0 : μ ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (fun h ↦ hc0 i₀ hi₀ (Subtype.ext h)) (pow_ne_zero _ ht0))
  set I := q.support.filter fun i ↦ V.valuation ((c i : Ω F) * (t : Ω F) ^ m i) = μ
  -- The coefficients of largest value share the power of `t`.
  have hmI (i : ℕ) (hi : i ∈ I) : m i = m i₀ := by
    obtain ⟨his, hiμ⟩ := Finset.mem_filter.mp hi
    obtain ⟨n, hn, a, ha⟩ := hconst (c i) (hc0 i his)
    obtain ⟨n₀, hn₀, a₀, ha₀⟩ := hconst (c i₀) (hc0 i₀ hi₀)
    have h2 := valuation_monomial_pow hV.1 ha₀ (t : Ω F) (m i₀)
    rw [← hμ, ← hiμ] at h2
    have h3 := (eq_of_level hπ0 hπ1 hτ0 hx hxi hV.2 hn hn₀
      (valuation_monomial_pow hV.1 ha (t : Ω F) (m i)) h2).2
    have h4 : m i * (n * n₀) = m i₀ * (n * n₀) := by
      have : ((m i * n * n₀ : ℕ) : ℤ) = ((m i₀ * n₀ * n : ℕ) : ℤ) := by push_cast at h3 ⊢; exact h3
      have := Int.ofNat.inj this
      rw [← mul_assoc, this]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hn hn₀) h4
  -- The polynomial over `k̄` from the constants of those dominant terms.
  let g : (Kbar k F)[X] := ∑ i ∈ I, C (c i) * X ^ i
  have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr ⟨hi₀, rfl⟩
  have hgc : g.coeff i₀ = c i₀ := by
    simp [g, finsetSum_coeff, hi₀I]
  have hgz : (g.map (algebraMap (Kbar k F) (Ω F))).eval z = ∑ i ∈ I, (c i : Ω F) * z ^ i := by
    simp [g, Polynomial.map_sum, eval_finsetSum]
  have hkey : V.valuation ((t : Ω F) ^ m i₀ * ∑ i ∈ I, (c i : Ω F) * z ^ i) < μ := by
    have haev : ∑ i ∈ q.support, (q.coeff i : Ω F) * z ^ i = 0 := by
      rw [← hqz, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      rfl
    rw [← Finset.sum_filter_add_sum_filter_not q.support
      (fun i ↦ V.valuation ((c i : Ω F) * (t : Ω F) ^ m i) = μ)] at haev
    have h1 : (t : Ω F) ^ m i₀ * ∑ i ∈ I, (c i : Ω F) * z ^ i =
        ∑ i ∈ I, (c i : Ω F) * (t : Ω F) ^ m i * z ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hmI i hi]
      ring
    have h2 : ∑ i ∈ I, ((q.coeff i : Ω F) - (c i : Ω F) * (t : Ω F) ^ m i) * z ^ i =
        ∑ i ∈ I, (q.coeff i : Ω F) * z ^ i - ∑ i ∈ I, (c i : Ω F) * (t : Ω F) ^ m i * z ^ i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : (t : Ω F) ^ m i₀ * ∑ i ∈ I, (c i : Ω F) * z ^ i =
        -(∑ i ∈ I, ((q.coeff i : Ω F) - (c i : Ω F) * (t : Ω F) ^ m i) * z ^ i +
          ∑ i ∈ q.support.filter (fun i ↦ ¬ V.valuation ((c i : Ω F) * (t : Ω F) ^ m i) = μ),
            (q.coeff i : Ω F) * z ^ i) := by
      rw [h1, h2]
      linear_combination haev
    rw [h3, Valuation.map_neg]
    refine Valuation.map_add_lt _ (Valuation.map_sum_lt _ hμ0 fun i hi ↦ ?_)
      (Valuation.map_sum_lt _ hμ0 fun i hi ↦ ?_)
    · obtain ⟨his, hiμ⟩ := Finset.mem_filter.mp hi
      rw [map_mul, map_pow, hz, one_pow, mul_one, ← hiμ]
      exact hcm i (hQ i his)
    · obtain ⟨his, hiμ⟩ := Finset.mem_filter.mp hi
      rw [map_mul, map_pow, hz, one_pow, mul_one, Valuation.map_eq_of_sub_lt _ (hcm i (hQ i his))]
      exact lt_of_le_of_ne (hmax i his) hiμ
  have hlt : V.valuation ((g.map (algebraMap (Kbar k F) (Ω F))).eval z) <
      V.valuation (algebraMap (Kbar k F) (Ω F) (g.coeff i₀)) := by
    rw [hgz, hgc]
    rw [map_mul, hμ, map_mul, mul_comm (V.valuation (c i₀ : Ω F))] at hkey
    by_contra hge
    exact hkey.not_ge (mul_le_mul_right (not_lt.mp hge) _)
  obtain ⟨c', hc'⟩ := exists_valuation_sub_lt_one V.valuation (algebraMap (Kbar k F) (Ω F))
    hz.le g i₀ hlt
  exact ⟨c', by rw [Valuation.map_sub_swap]; exact hc'⟩

/-- **Finitely many restrictions.** Valuation subrings of `Ω` that agree on `k̄(t)` have
finitely many restrictions to a finite extension `Y` of `K₀`. Indeed `Y` lies in a finite
extension of `k̄(t)`, generated by generators of `F` over `k` and a basis of `Y` over `K₀`, and
a valuation subring of `k̄(t)` has finitely many extensions to it. -/
private theorem finite_comap_of_agree (hF : IsCurveFunctionField k F) {t : K₀}
    (ht : (t : Ω F) ∉ Kbar k F) (Y : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ Y]
    (S : Set (ValuationSubring (Ω F)))
    (hS : ∀ V₁ ∈ S, ∀ V₂ ∈ S, ∀ u ∈ IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
      u ∈ V₁ → u ∈ V₂) :
    ((fun V : ValuationSubring (Ω F) ↦ V.comap (algebraMap Y (Ω F))) '' S).Finite := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · simp
  set E := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
  have halg : Algebra.IsAlgebraic E (Ω F) := by
    have := (isTranscendenceBasis_of_notMem hF ht).isAlgebraic_field
    rwa [Set.range_const] at this
  obtain ⟨s, hs⟩ := hF.fg
  let b := Module.finBasis K₀ Y
  let T : Set (Ω F) := algebraMap F (Ω F) '' (s : Set F) ∪ Set.range fun i ↦ (b i : Ω F)
  have : Finite T := ((s.finite_toSet.image _).union (Set.finite_range _)).to_subtype
  let Y' := IntermediateField.adjoin E T
  have : FiniteDimensional E Y' := IntermediateField.finiteDimensional_adjoin fun y _ ↦
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hTY (u : Ω F) (hu : u ∈ T) : u ∈ Y' := IntermediateField.subset_adjoin E T hu
  have hKY (c : Kbar k F) : (c : Ω F) ∈ Y' :=
    Y'.algebraMap_mem ⟨(c : Ω F), E.algebraMap_mem c⟩
  have hFY (f : F) : algebraMap F (Ω F) f ∈ Y' := by
    let Fk : IntermediateField k F :=
      (Y'.toSubfield.comap (algebraMap F (Ω F))).toIntermediateField fun c ↦ by
        change algebraMap F (Ω F) (algebraMap k F c) ∈ Y'
        rw [← IsScalarTower.algebraMap_apply]
        exact hKY (algebraMap k (Kbar k F) c)
    have hle : IntermediateField.adjoin k (s : Set F) ≤ Fk :=
      IntermediateField.adjoin_le_iff.mpr fun f hf ↦ hTY _ (Or.inl ⟨f, hf, rfl⟩)
    rw [hs] at hle
    exact hle IntermediateField.mem_top
  have hK₀Y (y : Ω F) (hy : y ∈ K₀) : y ∈ Y' := by
    let YF : IntermediateField F (Ω F) := Y'.toSubfield.toIntermediateField hFY
    have hle : K₀ ≤ YF := IntermediateField.adjoin_le_iff.mpr fun c hc ↦ hKY ⟨c, hc⟩
    exact hle hy
  have hYY (y : Ω F) (hy : y ∈ Y) : y ∈ Y' := by
    have h := congrArg (fun w : Y ↦ (w : Ω F)) (b.sum_repr ⟨y, hy⟩)
    simp only at h
    rw [← h, IntermediateField.coe_sum]
    refine Y'.sum_mem fun i _ ↦ ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact Y'.mul_mem (hK₀Y _ (b.repr ⟨y, hy⟩ i).2) (hTY _ (Or.inr ⟨i, rfl⟩))
  let ι : Y →+* Y' :=
    { toFun := fun y ↦ ⟨y, hYY y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp : (algebraMap Y' (Ω F)).comp ι = algebraMap Y (Ω F) := RingHom.ext fun _ ↦ rfl
  refine ((finite_comap_eq (V₀.comap (algebraMap E (Ω F)))).image
    fun B : ValuationSubring Y' ↦ B.comap ι).subset ?_
  rintro _ ⟨V, hV, rfl⟩
  refine ⟨V.comap (algebraMap Y' (Ω F)), ?_, ?_⟩
  · ext u
    change (u : Ω F) ∈ V ↔ (u : Ω F) ∈ V₀
    exact ⟨hS V hV V₀ hV₀ _ u.2, hS V₀ hV₀ V hV _ u.2⟩
  · change (V.comap (algebraMap Y' (Ω F))).comap ι = V.comap (algebraMap Y (Ω F))
    rw [ValuationSubring.comap_comap, hcomp]

end IrrationalFibre

section AnnularApproximants

/-- A regular approximate root on the whole collar suffices in §4, `lem:annular-unit`.
The truncated geometric series in `1 - T ^ ℓ / t` gives the required approximate inverse. -/
theorem HasAnnularApproximants.of_pow_bound {p ℓ : ℕ} {W : ValuationSubring (Ω F)}
    {Y : IntermediateField K₀ (Ω F)} {t : K₀} {r a b q : ℕ}
    (hp : (p : Ω F)⁻¹ ∉ W) (hℓ : 0 < ℓ) (ht : t ≠ 0) (hq : 0 < q)
    (T : collarRing Y t)
    (h : ∀ V ∈ collarValuations p W (t ^ r) a b,
      V.valuation ((t : Ω F)⁻¹ * (T : Ω F) ^ ℓ - 1) ^ q ≤ V.valuation (p : Ω F)) :
    HasAnnularApproximants p ℓ W Y t r a b := by
  let s : collarRing Y t := ((collarUnit Y t ht)⁻¹ : (collarRing Y t)ˣ)
  let z := 1 - s * T ^ ℓ
  let T' := s * T ^ (ℓ - 1) * ∑ i ∈ Finset.range q, z ^ i
  have heq : T * T' - 1 = -(z ^ q) := by
    calc T * T' - 1 = (∑ i ∈ Finset.range q, z ^ i) * (1 - z) - 1 := by
          rw [show 1 - z = s * T ^ ℓ by simp [z],
            show T ^ ℓ = T ^ (ℓ - 1) * T by rw [← pow_succ, Nat.sub_add_cancel hℓ]]
          unfold T'
          ring
      _ = -(z ^ q) := by rw [geom_sum_mul_neg]; ring
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ T, fun _ ↦ T', fun _ ↦ 1, fun _ ↦ 1, q, hq,
    fun V _ ↦ ⟨(), by simp, fun j hj ↦ (hj (Subsingleton.elim _ _)).elim⟩, ?_⟩
  intro _ V hV _
  have hπ : V.valuation (p : Ω F) < 1 := by
    by_contra! hle
    apply hp
    have hi : (p : Ω F)⁻¹ ∈ V := by
      rw [← V.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
    simpa using (hV.2.1 ((p : Kbar k F)⁻¹)).mp (by simpa using hi)
  constructor
  · have he := congrArg (fun x : collarRing Y t ↦ (x : Ω F)) heq
    change (T : Ω F) * T' - 1 = -((1 - (t : Ω F)⁻¹ * (T : Ω F) ^ ℓ) ^ q) at he
    rw [he, V.valuation.map_neg, map_pow, V.valuation.map_sub_swap]
    exact h V hV
  · simpa [mul_comm] using principal_inv V.valuation hπ (h V hV)

end AnnularApproximants

section LocalDegree

open scoped Pointwise in
/-- **Roots of values divide the local degree**, the last step of
`exists_local_degree_of_genus_on_both_sides`: on passing to a Galois closure, the expansion
factor divides the local degree (*The p-adic section conjecture* (6 October 2026), §4,
`lem:stable-edge-root`). Let `Z` be a finite Galois extension of `K₀`, and `U` a rank-one
valuation that is nontrivial on `K₀`. Suppose that the value of some `y ∈ Z` is not the value of
an element of an intermediate field `Y`, while its `ℓ`-th power is the value of `b ∈ Y`. Then
`ℓ` divides the order of the decomposition group of `U` on `Z`.

Otherwise, let `d` be that order and `N` the product of the conjugates of `y` under the
decomposition group. Its elements preserve the values on `Z`, so `U(N) = U(y) ^ d`, which is
nonzero as `y ≠ 0` by `hnot` at `0`. Every automorphism of `Ω/K₀` that preserves `U` fixes `N`,
so `N` lies in the closure of `K₀` (`mem_closure_of_decomposition_fixed`) and has the value of
some `a ∈ K₀`. Writing `1 = s d + t ℓ` gives `U(y) = U(a ^ s b ^ t)`, with `a ^ s b ^ t ∈ Y`. -/
theorem dvd_card_decompositionSubgroup_of_value_root [CharZero k] {U : ValuationSubring (Ω F)}
    (hrU : IsCoatom U) (hn : ∃ a : K₀, (a : Ω F) ∉ U) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Z : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ Z] [IsGalois K₀ Z]
    (Y : IntermediateField K₀ (Ω F)) {y b : Ω F} (hy : y ∈ Z) (hb : b ∈ Y)
    (hpow : U.valuation y ^ ℓ = U.valuation b) (hnot : ∀ c ∈ Y, U.valuation y ≠ U.valuation c) :
    ℓ ∣ Nat.card ((U.comap (algebraMap Z (Ω F))).decompositionSubgroup K₀) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap F K₀).injective
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let : IsAlgClosure K₀ (Ω F) := ⟨inferInstance, inferInstance⟩
  let W := U.comap (algebraMap Z (Ω F))
  let D := W.decompositionSubgroup K₀
  let : Fintype D := Fintype.ofFinite D
  let v := U.valuation
  by_contra hdvd
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hnot 0 Y.zero_mem rfl
  -- The decomposition group preserves the values on `Z`.
  have hpres (γ : D) (z : Z) (hz : z ∈ W) : γ.val z ∈ W := by
    have he := ValuationSubring.smul_mem_pointwise_smul_iff (g := γ.val) (S := W) (x := z)
    rw [MulAction.mem_stabilizer_iff.mp γ.property] at he
    exact he.mpr hz
  have hval (γ : D) (z : Z) :
      v (algebraMap Z (Ω F) (γ.val z)) = v (algebraMap Z (Ω F) z) :=
    (Standard.valuation_map_eq_iff (algebraMap Z (Ω F)) U (γ.val z) z).mpr
      (Standard.valuation_apply_eq γ.val (hpres γ) (hpres γ⁻¹) z)
  -- The product of the conjugates of `y` under the decomposition group.
  let yZ : Z := ⟨y, hy⟩
  let N : Z := ∏ γ : D, γ.val yZ
  let n : Ω F := algebraMap Z (Ω F) N
  have hN : v n = v y ^ Nat.card D := by
    have hc : n = ∏ γ : D, algebraMap Z (Ω F) (γ.val yZ) := map_prod _ _ _
    rw [hc, map_prod, Finset.prod_congr rfl fun γ _ ↦ hval γ yZ, Finset.prod_const,
      Finset.card_univ, Nat.card_eq_fintype_card]
    rfl
  have hn0 : n ≠ 0 := by
    intro h0
    have h := hN
    rw [h0, map_zero] at h
    exact pow_ne_zero _ ((map_ne_zero v).mpr hy0) h.symm
  -- It is fixed by every automorphism of `Ω/K₀` preserving `U`.
  have hfix : ∀ σ : Gal(Ω F / K₀), σ • U = U → σ n = n := by
    intro σ hσ
    let δ : Z ≃ₐ[K₀] Z := σ.restrictNormal Z
    have hU (x : Ω F) : x ∈ U ↔ σ⁻¹ x ∈ U := by
      conv_lhs => rw [← hσ]
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    have hδ : δ ∈ D := by
      refine MulAction.mem_stabilizer_iff.mpr (SetLike.ext fun z ↦ ?_)
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        ValuationSubring.mem_comap, ValuationSubring.mem_comap, hU (algebraMap Z (Ω F) z),
        ← AlgEquiv.restrictNormal_commutes]
      have hinv : δ⁻¹ = σ⁻¹.restrictNormal Z :=
        (map_inv (AlgEquiv.restrictNormalHom (F := K₀) (K₁ := Ω F) Z) σ).symm
      rw [hinv]
    change σ (algebraMap Z (Ω F) N) = algebraMap Z (Ω F) N
    rw [← AlgEquiv.restrictNormal_commutes]
    congr 1
    change δ (∏ γ : D, γ.val yZ) = ∏ γ : D, γ.val yZ
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨δ, hδ⟩ : D)) fun γ : D ↦ γ.val yZ
  -- So it has the value of an element of `K₀`.
  let := Valued.mk' U.valuation
  have hcl : n ∈ closure (Set.range (algebraMap K₀ (Ω F))) :=
    mem_closure_of_decomposition_fixed U hrU hn n hfix
  let B : Set (Ω F) := {z | v.restrict (z - n) < v.restrict n}
  have hB : IsOpen B :=
    (Valued.isOpen_ball (Ω F) (v.restrict n)).preimage (continuous_id.sub continuous_const)
  have hnB : n ∈ B := by
    change v.restrict (n - n) < v.restrict n
    rw [v.restrict_lt_iff, sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr hn0
  obtain ⟨_, ha, a, rfl⟩ := (mem_closure_iff.mp hcl) B hB hnB
  have haN : v (algebraMap K₀ (Ω F) a) = v n := v.map_eq_of_sub_lt (v.restrict_lt_iff.mp ha)
  -- Bézout.
  obtain ⟨s, t, hst⟩ : IsCoprime (Nat.card D : ℤ) (ℓ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hdvd).symm
  apply hnot (algebraMap K₀ (Ω F) a ^ s * b ^ t)
    (mul_mem (zpow_mem (Y.algebraMap_mem a) s) (zpow_mem hb t))
  have hvy : v y ≠ 0 := (map_ne_zero v).mpr hy0
  calc v y = v y ^ (s * (Nat.card D : ℤ) + t * ℓ) := by rw [hst, zpow_one]
    _ = (v y ^ Nat.card D) ^ s * (v y ^ ℓ) ^ t := by
      rw [zpow_add₀ hvy, mul_comm s, mul_comm t, zpow_mul, zpow_mul, zpow_natCast,
        zpow_natCast]
    _ = v (algebraMap K₀ (Ω F) a ^ s * b ^ t) := by
      rw [map_mul, map_zpow₀, map_zpow₀, hpow, ← hN, ← haN]

/-- **Residue genus in finite extensions.** For `Y ≤ Y'` finite over `K₀` and any valuation `V`,
the residue curve of `V` on `Y'` has genus at least that on `Y`. This is the step "its residue
curve at the restriction of `V₁` dominates that of `Y₁`" in
`exists_etale_root_of_genus_on_both_sides`, for `lem:etale-collars` in §4 of *The p-adic section
conjecture* (6 October 2026).

The residue field of the constants `k̄` is algebraically closed, and the residue field of `V` on
`Y'` is finite over that on `Y`. If the residue field on `Y` is algebraic over that of the
constants, the two agree and the genus is `0`. Otherwise both residue fields are function fields
of one variable over it (Abhyankar's inequality in the case of equality: Bourbaki, *Commutative
Algebra*, VI, §10, no. 3, Corollary 1). In the application `V` restricts to the `p`-adic
valuation of `k̄`, so they have characteristic `p`, and `genus_le_genus` (characteristic `0`)
does not apply. The genus does not decrease in finite extensions of function fields over a
perfect field: by the Hurwitz genus formula for separable extensions (Stichtenoth, *Algebraic
Function Fields and Codes*, Theorem 3.4.13; `WeilCurves.FunctionField.riemannHurwitz`), and as a
finite purely inseparable extension of a function field over a perfect field is a Frobenius
twist `K^{1/p^m}`, of the same genus (ibid., §3.10; `Curves.genus_eq_of_isFrobeniusTwist`). If
`V` is trivial on `Y`, this is `genus_le_genus`. Finiteness of `Y'` is needed: `genus` takes junk
values on infinite algebraic extensions. See `Standard.ResidueDichotomy` and
`Standard.GenusMonotonicity` for the two cases of the residue extension. -/
theorem residueGenus_le_of_le [CharZero k] (hF : IsCurveFunctionField k F)
    {Y Y' : IntermediateField K₀ (Ω F)} (hYY' : Y ≤ Y') [FiniteDimensional K₀ Y']
    (V : ValuationSubring (Ω F)) :
    residueGenus (constantsHom Y) (V.comap (algebraMap Y (Ω F))) ≤
      residueGenus (constantsHom Y') (V.comap (algebraMap Y' (Ω F))) := by
  let := constantsAlgebra k F
  have := isScalarTower_constants (k := k) (F := F)
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : Algebra Y Y' := (IntermediateField.inclusion hYY').toAlgebra
  have : IsScalarTower K₀ Y Y' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (Kbar k F) Y Y' := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₀ Y := FiniteDimensional.left K₀ Y Y'
  have : FiniteDimensional Y Y' := FiniteDimensional.right K₀ Y Y'
  exact Standard.residueGenus_le_of_finite (isCurveFunctionField_of_finite_adjoin hF Y)
    (W := V.comap (algebraMap Y' (Ω F))) (V := V.comap (algebraMap Y (Ω F))) rfl

end LocalDegree

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

section Goals

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- At one point of an irrational level, divisibility of the order of the
decomposition group by a tame prime supplies all the required roots of values.
This uses the constant residues and rational rank one over the constants in
§4 of *The p-adic section conjecture* (6 October 2026), `lem:annular-unit`. -/
theorem exists_value_root_of_decomposition_order [CharZero k]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    {t : K₀} (ht : (t : Ω F) ∉ Kbar k F) {x : ℝ} (hx : 0 < x) (hxi : Irrational x)
    {U : ValuationSubring (Ω F)} (hU : AtCollarLevel p W t x U)
    (Y : IntermediateField K₀ (Ω F)) (hY : FiniteDimensional K₀ Y)
    (hd : ℓ ∣ Nat.card ((U.comap (algebraMap Y (Ω F))).decompositionSubgroup K₀)) :
    ∀ a : K₀, ∃ y ∈ Y, U.valuation y ^ ℓ = U.valuation (a : Ω F) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let := hY
  let ι := (algebraMap (Kbar k F) (Ω F)).codRestrict K₀
    (fun c ↦ IntermediateField.subset_adjoin F _ c.2)
  let v := U.valuation.comap (algebraMap Y (Ω F))
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have ht0 : (t : Ω F) ≠ 0 := fun h ↦ ht (by rw [h]; exact (Kbar k F).zero_mem)
  have hconst := exists_pow_eq_zpow_of_Kbar (F := F) hW
  have hdom := exists_dominant_term hp ht0 hx hxi hconst
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (Kbar k F) {(t : Ω F)}) (Ω F) := by
    have := (isTranscendenceBasis_of_notMem hF ht).isAlgebraic
    rwa [Set.range_const] at this
  have hunit : v (ℓ : Y) = 1 := by
    change U.valuation (algebraMap Y (Ω F) ℓ) = 1
    rw [map_natCast]
    exact Standard.CyclicNorm.valuation_natCast_eq_one U (p := p)
      (U.mem_nonunits_iff.mpr (valuation_natCast_lt_one hU hp))
      fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm
  have hc (a : Y) (ha : v a = 1) : ∃ c : K₀, v (algebraMap K₀ Y c - a) < 1 := by
    obtain ⟨c, h⟩ := exists_sub_lt_one_of_atCollarLevel hp ht0 hx hxi hconst hdom halg hU a ha
    exact ⟨ι c, h⟩
  have hgen (a : Y) (ha : a ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∃ (j : ℤ) (c : Kbar k F),
      v a ^ n = U.valuation (t : Ω F) ^ j * v (algebraMap K₀ Y (ι c)) := by
    obtain ⟨n, hn, i, j, he⟩ := exists_pow_eq_of_atCollarLevel hconst hdom halg hp0 ht0 hU a
      (fun h ↦ ha (Subtype.ext h))
    refine ⟨n, hn, j, (p : Kbar k F) ^ i, ?_⟩
    change U.valuation (a : Ω F) ^ n =
      U.valuation (t : Ω F) ^ j * U.valuation ((p : Ω F) ^ i)
    rw [map_zpow₀, he, mul_comm]
  obtain ⟨σ, hσ, hσne, hv⟩ := exists_order_prime_of_local_degree U hℓ hd
  intro a
  obtain ⟨y, hy⟩ := exists_value_root_of_local_action ι v σ hℓ hσ hσne hunit hv hc _ hgen a
  exact ⟨y, y.property, hy⟩

variable {k F} in
/-- A circuit through the restriction of `U` to the function field `D`, in the space of
normalized nonarchimedean absolute values extending the given one on the constants.
We use pointwise continuity on the function field. On a skeleton every nonzero rational
function has finite, nonzero absolute value, since its zeros and poles are classical points. -/
def OnCircuit (D : IntermediateField K₀ (Ω F)) (U : ValuationSubring (Ω F)) : Prop :=
  ∃ φ : AddCircle (1 : ℝ) → MulRingSeminorm D, Function.Injective φ ∧
    (∀ y : D, Continuous fun s ↦ φ s y) ∧
    (∀ s, IsNonarchimedean (φ s) ∧ φ s (p : D) = (p : ℝ)⁻¹) ∧
    (∀ s, ∀ y : D, (y : Ω F) ∈ Kbar k F → φ s y = φ 0 y) ∧
    ∀ y : D, φ 0 y ≤ 1 ↔ (y : Ω F) ∈ U

open scoped NNReal in
/-- Regard a nonnegative real valuation as a multiplicative seminorm.
Both parametrizing a circuit and changing its marked point use this map. -/
def valuationSeminorm {M : Type} [Field M] (v : Valuation M ℝ≥0) :
    MulRingSeminorm M where
  toFun a := v a
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp
  add_le' a b := by
    exact_mod_cast (v.map_add a b).trans (max_le (by simp) (by simp))
  neg' a := by rw [v.map_neg]

open scoped Pointwise NNReal in
variable {p k F} in
omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- Conjugation preserves the intermediate Galois field, the horizontal
value groups, and the normalization of the seminorms on the circuit. -/
theorem exists_conjugate_circuit [CharZero k]
    {E D : IntermediateField K₀ (Ω F)}
    (hE : IsGalois K₀ E) (hED : E ≤ D) (hd : FiniteDimensional K₀ D)
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ D, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    {U U' : ValuationSubring (Ω F)}
    (v : AddCircle (1 : ℝ) → Valuation D ℝ≥0) (hv : Function.Injective v)
    (hcont : ∀ y : D, Continuous fun s ↦ v s y)
    (hnorm : ∀ s, (v s (p : D) : ℝ) = (p : ℝ)⁻¹)
    (s : AddCircle (1 : ℝ))
    (hconst : ∀ t, ∀ y : D, (y : Ω F) ∈ Kbar k F → v t y = v s y)
    (hmem : ∀ y : D, v s y ≤ 1 ↔ (y : Ω F) ∈ U')
    (hc : U'.comap (algebraMap K₀ (Ω F)) = U.comap (algebraMap K₀ (Ω F))) :
    ∃ D' : IntermediateField K₀ (Ω F), E ≤ D' ∧ FiniteDimensional K₀ D' ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ D', ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      OnCircuit p D' U := by
  let := hE
  let := hd
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsGalois F (Ω F) := IsAlgClosure.isGalois F (Ω F)
  obtain ⟨g, hg⟩ := Standard.exists_smul_eq_of_comap_eq (K := K₀) hc
  let D' := D.map g.toAlgHom
  let e : D ≃ₐ[K₀] D' := D.equivMap g.toAlgHom
  have he (x : D') : (e.symm x : Ω F) = g.symm (x : Ω F) := by
    apply g.injective
    rw [g.apply_symm_apply]
    exact congrArg (fun z : D' ↦ (z : Ω F)) (e.apply_symm_apply x)
  refine ⟨D', ?_, inferInstance, ?_, ?_⟩
  · intro x hx
    refine ⟨g.symm x, hED ?_, g.apply_symm_apply x⟩
    let y : E := ⟨x, hx⟩
    rw [← g.symm.restrictNormal_apply E y]
    exact (g.symm.restrictNormal E y).property
  · rintro P V hV _ ⟨y, hy, rfl⟩
    have hV' : LiesOver k F (g⁻¹ • V) P := by
      intro x
      have hfix : g (algebraMap F (Ω F) x) = algebraMap F (Ω F) x :=
        (g.restrictScalars F).commutes x
      rw [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, hfix]
      exact hV x
    obtain ⟨a, ha⟩ := het P _ hV' y hy
    have hfix : g (a : Ω F) = (a : Ω F) := g.commutes a
    have heq : (g⁻¹ • V).valuation.IsEquiv (V.valuation.comap g.toRingEquiv.toRingHom) := by
      apply Valuation.isEquiv_of_val_le_one
      intro z
      rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_inv_pointwise_smul_iff,
        AlgEquiv.smul_def, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
      rfl
    have cmp (x z : Ω F) :
        (g⁻¹ • V).valuation x ≤ (g⁻¹ • V).valuation z ↔ V.valuation (g x) ≤ V.valuation (g z) :=
      heq x z
    refine ⟨a, ?_⟩
    have he' := le_antisymm ((cmp y a).mp ha.le) ((cmp a y).mp ha.ge)
    rw [hfix] at he'
    exact he'
  · let f : D' →+* D := e.symm.toRingEquiv.toRingHom
    refine ⟨fun t ↦ valuationSeminorm ((v (t + s)).comap f), ?_, ?_, ?_, ?_, ?_⟩
    · intro t t' h
      refine add_right_cancel (show t + s = t' + s from ?_)
      apply hv
      apply DFunLike.ext
      intro y
      have heq : v (t + s) (e.symm (e y)) = v (t' + s) (e.symm (e y)) :=
        NNReal.eq (DFunLike.congr_fun h (e y))
      simpa only [AlgEquiv.symm_apply_apply] using heq
    · intro y
      exact NNReal.continuous_coe.comp
        ((hcont (e.symm y)).comp (continuous_id.add continuous_const))
    · intro t
      constructor
      · intro x y
        change (((v (t + s)).comap f) (x + y) : ℝ) ≤
          max (((v (t + s)).comap f) x : ℝ) (((v (t + s)).comap f) y : ℝ)
        exact_mod_cast ((v (t + s)).comap f).map_add x y
      · change (v (t + s) (f (p : D')) : ℝ) = _
        rw [map_natCast]
        exact hnorm _
    · intro t y hy
      dsimp only
      rw [zero_add]
      have hfix : g.symm (y : Ω F) = (y : Ω F) :=
        g.symm.commutes ⟨y, IntermediateField.subset_adjoin F _ hy⟩
      exact congrArg ((↑) : ℝ≥0 → ℝ) (hconst (t + s) (e.symm y) (by rwa [he, hfix]))
    · intro y
      change (v (0 + s) (e.symm y) : ℝ) ≤ 1 ↔ (y : Ω F) ∈ U
      rw [zero_add, ← hg, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        AlgEquiv.smul_def, AlgEquiv.aut_inv, ← he]
      exact_mod_cast hmem (e.symm y)

open scoped NNReal in
/-- The geometric step of *The p-adic section conjecture* (6 October 2026), §4,
`lem:stable-edge-root` (lines 145–178 of `04-tame-roots.tex`). Make a circuit through
two prescribed positive-genus components, recording their restrictions to the base.
After finite descent, choose a split semistable model with the two valuations as
vertices. Take connected cyclic covers of the same prime degree away from the
residue characteristic on those two components and trivial covers on the others.
Match the fibres over each node and lift the finite étale cover. Two lifts of a
simple path between the vertices close up to a circuit since the endpoints are
connected and the interior components split. The node charts give the valuations
on its edges, as in `onCircuit_of_split_nodes`.

This needs further decomposition. -/
theorem exists_circuit_over_two_components [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (V₁ V₂ : ValuationSubring (Ω F))
    (hc₁ : ∀ c : Kbar k F, (c : Ω F) ∈ V₁ ↔ (c : Ω F) ∈ W) (hr₁ : IsCoatom V₁)
    (hc₂ : ∀ c : Kbar k F, (c : Ω F) ∈ V₂ ↔ (c : Ω F) ∈ W) (hr₂ : IsCoatom V₂)
    (hne : V₁.comap (algebraMap K₀ (Ω F)) ≠ V₂.comap (algebraMap K₀ (Ω F)))
    (E : IntermediateField K₀ (Ω F)) (hE : FiniteDimensional K₀ E) (hgal : IsGalois K₀ E)
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ E, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hg₁ : 2 ≤ residueGenus (constantsHom E) (V₁.comap (algebraMap E (Ω F))))
    (hg₂ : 2 ≤ residueGenus (constantsHom E) (V₂.comap (algebraMap E (Ω F)))) :
    ∃ D : IntermediateField K₀ (Ω F), E ≤ D ∧ FiniteDimensional K₀ D ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ D, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∃ (v : AddCircle (1 : ℝ) → Valuation D ℝ≥0) (b c : AddCircle (1 : ℝ)),
        Function.Injective v ∧ (∀ y : D, Continuous fun t ↦ v t y) ∧
        (∀ t, (v t (p : D) : ℝ) = (p : ℝ)⁻¹) ∧
        (∀ t, ∀ y : D, (y : Ω F) ∈ Kbar k F → v t y = v b y) ∧
        (∀ y : K₀, v b (algebraMap K₀ D y) ≤ 1 ↔ (y : Ω F) ∈ V₁) ∧
        (∀ y : K₀, v c (algebraMap K₀ D y) ≤ 1 ↔ (y : Ω F) ∈ V₂) := by
  sorry

/-- The preliminary cover of *The p-adic section conjecture* (6 October 2026), §4,
`lem:stable-edge-root` (lines 145–178 of `04-tame-roots.tex`), at the irrational level of
`lem:etale-collars`. As in `exists_etale_expansion_of_genus_on_both_sides` below, the genus
bounds put the restriction of `U` on an edge. For a nonseparating edge take `D = E`.
For a bridge, take a connected unramified cover of each side of the same prime degree
different from `p`. Matching the fibres of the two boundary marks gives parallel lifts of
the bridge between the connected sides, so every lift belongs to a circuit. Lift the
covering of metrized complexes by Amini–Baker–Brugallé–Rabinoff, *Lifting harmonic
morphisms I*, Theorem 7.7, and descend by SGA 1, Exposé X, Corollary 1.8.

This needs further decomposition. -/
theorem exists_etale_circuit_of_genus_on_both_sides [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hxi : Irrational x)
    (huniq : ∀ V V', AtCollarLevel p W u x V → IsCoatom V → AtCollarLevel p W u x V' →
      IsCoatom V' → V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F)))
    (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁x : x₁ < x) (hxx₂ : x < x₂)
    (V₁ V₂ : ValuationSubring (Ω F)) (hV₁ : AtCollarLevel p W u x₁ V₁) (hr₁ : IsCoatom V₁)
    (hV₂ : AtCollarLevel p W u x₂ V₂) (hr₂ : IsCoatom V₂)
    (E : IntermediateField K₀ (Ω F)) (hE : FiniteDimensional K₀ E) (hgal : IsGalois K₀ E)
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ E, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hg₁ : 2 ≤ residueGenus (constantsHom E) (V₁.comap (algebraMap E (Ω F))))
    (hg₂ : 2 ≤ residueGenus (constantsHom E) (V₂.comap (algebraMap E (Ω F))))
    (U : ValuationSubring (Ω F)) (hU : AtCollarLevel p W u x U) (hrU : IsCoatom U) :
    ∃ D : IntermediateField K₀ (Ω F), E ≤ D ∧ FiniteDimensional K₀ D ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ D, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      OnCircuit p D U := by
  clear hu hxi
  have h₁ : DeepLevels.IsLevel (V₁.valuation (p : Ω F))
      (V₁.valuation (algebraMap K₀ (Ω F) u)) x₁ := hV₁.2
  have h₂ : DeepLevels.IsLevel (V₂.valuation (p : Ω F))
      (V₂.valuation (algebraMap K₀ (Ω F) u)) x₂ := hV₂.2
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have hne := DeepLevels.IsLevel.comap_ne_of_lt (K := K₀) (u := u) h₁ h₂
    (V₁.valuation.pos_iff.mpr hp0) (valuation_natCast_lt_one hV₁ hp) hx₁ (hx₁x.trans hxx₂)
  obtain ⟨D, hED, hd, hetD, v, b, c, hv, hcont, hnorm, hconst, hb, hc⟩ :=
    exists_circuit_over_two_components p k F hF hg W hW hp hr V₁ V₂ hV₁.1 hr₁ hV₂.1 hr₂
      hne E hE hgal het hg₁ hg₂
  let : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let : Algebra.IsAlgebraic D (Ω F) := Algebra.IsAlgebraic.tower_top (K := K₀) D
  obtain ⟨s, U', hs, hr', hmem, hbase⟩ :=
    DeepLevels.exists_intermediate_circuit_point (K := K₀) (u := u) hx₁ hx₁x hxx₂
      v hcont hnorm h₁ h₂ hb hc
  have hU' : AtCollarLevel p W u x U' := by
    refine ⟨fun z ↦ ?_, hs⟩
    let y : K₀ := ⟨z, IntermediateField.subset_adjoin F _ z.2⟩
    exact (hbase y (hconst s _ z.2)).trans (hV₁.1 z)
  exact exists_conjugate_circuit hgal hED hd hetD v hv hcont hnorm s
    (fun t y hy ↦ (hconst t y hy).trans (hconst s y hy).symm) hmem (huniq U' U hU' hr' hU hrU)

/-- An alternative to the nonseparating construction in *The p-adic section conjecture*
(6 October 2026), §4, `lem:stable-edge-root` (lines 101–144 of `04-tame-roots.tex`).
The manuscript lifts a cover of metrized complexes. Here we seek a Kummer class on
`D` itself. The horizontal orders of the function are multiples of `ℓ`, while its slope
on the edge through the irrational point is prime to `ℓ`. Thus its value is not an
`ℓ`-th power in the value group of `D`, by `lem:annular-unit`.

On a split regular semistable model subdivide each oriented circuit edge into `ℓ`
equal parts and label successive vertices by `0, 1, …, ℓ - 1, 0`, using zero off
the circuit. The vertical divisor has component degrees divisible by `ℓ` by the graph
Laplacian formula. After base change to the valuation ring of the algebraic closure of
the constants, test divisibility of its class by the Kummer boundary (`Mu.c1_zero_iff`)
and proper base change (`EtProperBaseChange.qiso`). On the closed fibre, excision
reduces the test to the smooth components, where the boundary is degree modulo `ℓ`
(`Mu.Curves.prime`, equivalently use divisibility of Pic⁰ as in Milne, *Abelian
Varieties*, Theorem 8.2). See `Standard/PicardDivisibility.lean` for the Lean proofs.
Trivializing at the generic point gives the function, whose slope is the difference
of adjacent labels modulo `ℓ`.

This needs further decomposition. -/
theorem exists_detected_class_on_circuit [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hx : 0 < x) (hxi : Irrational x)
    (D : IntermediateField K₀ (Ω F)) (hD : FiniteDimensional K₀ D)
    (U : ValuationSubring (Ω F)) (hU : AtCollarLevel p W u x U) (hrU : IsCoatom U)
    (hc : OnCircuit p D U) :
    ∃ g ∈ D, (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ c ∈ D, V.valuation g = V.valuation c ^ ℓ) ∧
      ∀ c ∈ D, U.valuation g ≠ U.valuation c ^ ℓ := by
  sorry

/-- **Expansion factors on a stable node annulus**, *The p-adic section conjecture* (6 October
2026), §4, `lem:stable-edge-root` (lines 69–188 of `04-tame-roots.tex`) with
`lem:annular-unit`, at the irrational level of `lem:etale-collars`. Let `E` be a finite Galois
étale cover of `X_k̄` whose residue curves at the restrictions of `V₁` and `V₂`, on the levels
`x₁ < x < x₂`, have genus at least `2`. Then a finite étale cover `Y` contains an element `y`
whose value at `U` is an `ℓ`-th root of the value of an element `b` of `E`, but is not the value
of an element of `E`. So on the compositum `Y E`, the ramification index of `U` over `E` is
divisible by `ℓ`.

As explained for `exists_etale_root_of_genus_on_both_sides`: by `huniq` the level `v(u) = x` is a
single point `ξ`, so its two sides `v(u) < x` and `v(u) > x` are connected. By conjugation, every
point of `E` above the restrictions of `V₁` and `V₂` to `K₀` has positive genus, and the
component of the inverse image of each side through a branch of the restriction `ξ'` of `U` to
`E` maps onto that side. So `ξ'` lies on an open edge of the stable skeleton of `E`, in a node
annulus with coordinate `S`. By `lem:stable-edge-root`, a finite étale cover extracts an `ℓ`-th
root `R` of `S` on the whole inverse image of that annulus, and it descends to `k̄` (SGA 1,
Exposé X, Corollary 1.8). By `lem:annular-unit`, near `ξ'` every function of `E` is a constant
times a power of `S` times a principal unit, and the value of `S` at `ξ'` is not the value of a
constant, as `ξ'` has type three. So the values of `E` at `ξ'` are the values of constants times
powers of the value of `S`, and the value of `R` is not among them. The function fields are dense
in the completed residue fields, so `b ∈ E` and `y ∈ Y` can be taken with the values of `S` and
`R`.

For the single point needed here we use the preliminary cover and the cyclic class on a
circuit separately. The least positive power of the radical with value in the value group
of `E` gives the required expansion by `exists_etale_expansion_of_detected_class`. -/
theorem exists_etale_expansion_of_genus_on_both_sides [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hxi : Irrational x)
    (huniq : ∀ V V', AtCollarLevel p W u x V → IsCoatom V → AtCollarLevel p W u x V' →
      IsCoatom V' → V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F)))
    (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁x : x₁ < x) (hxx₂ : x < x₂)
    (V₁ V₂ : ValuationSubring (Ω F)) (hV₁ : AtCollarLevel p W u x₁ V₁) (hr₁ : IsCoatom V₁)
    (hV₂ : AtCollarLevel p W u x₂ V₂) (hr₂ : IsCoatom V₂)
    (E : IntermediateField K₀ (Ω F)) (hE : FiniteDimensional K₀ E) (hgal : IsGalois K₀ E)
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ E, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hg₁ : 2 ≤ residueGenus (constantsHom E) (V₁.comap (algebraMap E (Ω F))))
    (hg₂ : 2 ≤ residueGenus (constantsHom E) (V₂.comap (algebraMap E (Ω F))))
    (U : ValuationSubring (Ω F)) (hU : AtCollarLevel p W u x U) (hrU : IsCoatom U) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∃ y ∈ Y, ∃ b ∈ E, U.valuation y ^ ℓ = U.valuation b ∧
        ∀ c ∈ E, U.valuation y ≠ U.valuation c := by
  obtain ⟨D, hED, hD, hetD, hc⟩ := exists_etale_circuit_of_genus_on_both_sides p k F hF hg W
    hW hp hr u hu x hxi huniq x₁ x₂ hx₁ hx₁x hxx₂ V₁ V₂ hV₁ hr₁ hV₂ hr₂ E hE hgal het hg₁
    hg₂ U hU hrU
  obtain ⟨g, hg, hdiv, hdet⟩ := exists_detected_class_on_circuit p k F hF W hW hp hr ℓ hℓ ho
    hne u hu x (hx₁.trans hx₁x) hxi D hD U hU hrU hc
  exact exists_etale_expansion_of_detected_class hF hℓ hED hetD hg hdiv hdet

/-- **Local degree on a stable edge**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:stable-edge-root` (lines 69–190 of
`04-tame-roots.tex`), at the irrational level of `lem:etale-collars`.

Fix one prolongation `U`. The geometric input needed here is a finite étale
cover on which the stabilizer of the restriction of `U` has order divisible
by `ℓ`. First pass to the Galois closure of the two given covers. The
positive-genus points on the two sides put the point over the irrational
level on a stable edge, as explained below. The tame covering of the
metrized complex in `lem:stable-edge-root` has expansion factor `ℓ` there
(for a bridge, first make its lifts nonseparating). On passing to a Galois
closure, the expansion factor divides the local degree, the order of the
decomposition group. One such factor at the chosen point suffices.

The three steps are `residueGenus_le_of_le` (the residue curves of the Galois closure),
`exists_etale_expansion_of_genus_on_both_sides` (the stable edge and its cover) and
`dvd_card_decompositionSubgroup_of_value_root` (the expansion factor divides the local
degree). -/
theorem exists_local_degree_of_genus_on_both_sides [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hxi : Irrational x)
    (huniq : ∀ V V', AtCollarLevel p W u x V → IsCoatom V → AtCollarLevel p W u x V' →
      IsCoatom V' → V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F)))
    (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁x : x₁ < x) (hxx₂ : x < x₂)
    (V₁ V₂ : ValuationSubring (Ω F)) (hV₁ : AtCollarLevel p W u x₁ V₁) (hr₁ : IsCoatom V₁)
    (hV₂ : AtCollarLevel p W u x₂ V₂) (hr₂ : IsCoatom V₂)
    (Y₁ Y₂ : IntermediateField K₀ (Ω F)) (hY₁ : FiniteDimensional K₀ Y₁)
    (hY₂ : FiniteDimensional K₀ Y₂)
    (het₁ : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y₁, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (het₂ : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y₂, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hg₁ : 2 ≤ residueGenus (constantsHom Y₁) (V₁.comap (algebraMap Y₁ (Ω F))))
    (hg₂ : 2 ≤ residueGenus (constantsHom Y₂) (V₂.comap (algebraMap Y₂ (Ω F))))
    (U : ValuationSubring (Ω F)) (hU : AtCollarLevel p W u x U) (hrU : IsCoatom U) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ℓ ∣ Nat.card ((U.comap (algebraMap Y (Ω F))).decompositionSubgroup K₀) := by
  have := hY₁
  have := hY₂
  let Y₀ : Bool → IntermediateField K₀ (Ω F) := fun i ↦ cond i Y₁ Y₂
  have hY₀ : ∀ i, FiniteDimensional K₀ (Y₀ i) := fun i ↦ by cases i <;> assumption
  have het₀ : ∀ i, ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y₀ i, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F) := fun i ↦ by
    cases i <;> assumption
  obtain ⟨_, hCfix⟩ := finite_compositum_fixed_by_inertia_powers Y₀ 1 hY₀ fun i ↦
    have := hY₀ i
    inertia_pow_fixes_of_index hF fun P V hV y hy ↦ by simpa using het₀ i P V hV y hy
  obtain ⟨E, hCE, hEfin, hEgal, hEfix⟩ := exists_galois_fixed_by_inertia_powers _ 1 hCfix
  have hEet : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ E, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F) := fun P V hV y hy ↦ by
    simpa using horizontal_index_of_inertia_pow_fixes hF hEfix P V hV y hy
  have h₁ : Y₁ ≤ E := (le_iSup Y₀ true).trans hCE
  have h₂ : Y₂ ≤ E := (le_iSup Y₀ false).trans hCE
  obtain ⟨Y', hY', hY'et, y, hy, b, hb, hpow, hnot⟩ :=
    exists_etale_expansion_of_genus_on_both_sides p k F hF hg W hW hp hr ℓ hℓ ho hne u hu x hxi
      huniq x₁ x₂ hx₁ hx₁x hxx₂ V₁ V₂ hV₁ hr₁ hV₂ hr₂ E hEfin hEgal hEet
      (hg₁.trans (residueGenus_le_of_le hF h₁ V₁)) (hg₂.trans (residueGenus_le_of_le hF h₂ V₂))
      U hU hrU
  have := hY'
  obtain ⟨Z, hYZ, hZfin, hZgal, hZfix⟩ := exists_galois_fixed_by_inertia_powers Y' 1
    (inertia_pow_fixes_of_index hF fun P V hV y hy ↦ by simpa using hY'et P V hV y hy)
  have hn : ∃ a : K₀, (a : Ω F) ∉ U :=
    ⟨⟨_, IntermediateField.subset_adjoin F _ ((p : Kbar k F)⁻¹).2⟩, fun h ↦
      hp (by simpa using (hU.1 ((p : Kbar k F)⁻¹)).mp h)⟩
  exact ⟨Z, hZfin, fun P V hV z hz ↦ by
      simpa using horizontal_index_of_inertia_pow_fixes hF hZfix P V hV z hz,
    dvd_card_decompositionSubgroup_of_value_root hrU hn hℓ Z E (hYZ hy) hb hpow hnot⟩

/-- **Roots on stable node annuli**, *The p-adic section conjecture* (6 October 2026), §4,
`lem:stable-edge-root`, with `lem:annular-unit`, for the annulus around an irrational level.
Let `u` be a function on the curve `X` whose level `v(u) = x` is a single point `ξ` of the
analytic curve (as for a deep level of a function with one zero). Let `V₁` and `V₂` be points
on the levels `x₁ < x < x₂`, and suppose that finite étale covers `Y₁` and `Y₂` of `X_k̄` have
residue curves of genus at least two there. Then on a finite étale cover the value at `ξ` of
every function on `X` is divisible by `ℓ`.

The preprint gets the stable node annuli from blowups and model domination. Here they come
from the genus on both sides, by the following argument on the analytic curve of `X` over
the completion of `k̄`.

*The two sides of `ξ`.* A point of irrational level is of type three, and it is determined by
its restriction to `K₀`, since the functions over `k̄` are dense. So by `huniq` the level is
one point `ξ`. Every connected component of the complement of `ξ` has `ξ` in its closure, and
a point of type three has two branches, so there are at most two components. On each of them
`v(u) - x` has constant sign, and both signs occur, at the zeros and the poles of `u`. Hence
the sets `v(u) < x` and `v(u) > x` are the two components: they are connected.

*From the hypotheses to a stable node annulus.* Let `Y` be the Galois closure of `Y₁ Y₂`, a
finite étale cover of `X_k̄`. Its residue curve at the restriction of `V₁` dominates that of
`Y₁`, so it has positive genus, and by conjugation so has the residue curve at every point
of `Y` above the point of `X` given by `V₁`; likewise for `V₂`. Let `ξ'` be a point of `Y`
above `ξ`. Its two branches map to the two branches of `ξ`. Let `D` be the connected
component of the inverse image of `v(u) < x` containing the branch on that side. A finite map
of curves is open and closed, so `D` maps onto the connected set `v(u) < x`, and `D` contains
a point of positive genus. The same holds on the other side. A point of type three outside
the stable skeleton lies in an open disk attached to the skeleton, and one of its two sides
is an open disk, which has no point of positive genus. Hence `ξ'` lies on the stable skeleton
of `Y`, and on an open edge, as the vertices are of type two: it belongs to a stable node
annulus. There are finitely many such `ξ'`.

*The cover.* By `lem:stable-edge-root` a further finite étale cover `Y'` extracts an `ℓ`-th
root of the coordinates `S` of these annuli on their whole inverse images, and it descends to
`k̄` (SGA 1, Exposé X, Corollary 1.8). Let `a` be a nonzero function on `X`. On a smaller
annulus around `ξ'` without zeros and poles of `a`, `lem:annular-unit` gives
`a = c S ^ d (1 + h)` with `|h| < 1`, and the values of constants are divisible. So the value
of `a` at a point `ξ''` of `Y'` above `ξ'` is the `ℓ`-th power of the value of an analytic
function near `ξ''`. The function field of `Y'` is dense in the completed residue field of
`ξ''`, so this is the value of a function on `Y'`.

The proof below uses only the local degree at one prolongation of `ξ`. It obtains the roots
of values by the cyclic action and passes to a Galois closure for the other prolongations. -/
theorem exists_etale_root_of_genus_on_both_sides [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hxi : Irrational x)
    (huniq : ∀ V V', AtCollarLevel p W u x V → IsCoatom V → AtCollarLevel p W u x V' →
      IsCoatom V' → V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F)))
    (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁x : x₁ < x) (hxx₂ : x < x₂)
    (V₁ V₂ : ValuationSubring (Ω F)) (hV₁ : AtCollarLevel p W u x₁ V₁) (hr₁ : IsCoatom V₁)
    (hV₂ : AtCollarLevel p W u x₂ V₂) (hr₂ : IsCoatom V₂)
    (Y₁ Y₂ : IntermediateField K₀ (Ω F)) (hY₁ : FiniteDimensional K₀ Y₁)
    (hY₂ : FiniteDimensional K₀ Y₂)
    (het₁ : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y₁, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (het₂ : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y₂, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    (hg₁ : 2 ≤ residueGenus (constantsHom Y₁) (V₁.comap (algebraMap Y₁ (Ω F))))
    (hg₂ : 2 ≤ residueGenus (constantsHom Y₂) (V₂.comap (algebraMap Y₂ (Ω F)))) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∀ V, AtCollarLevel p W u x V → IsCoatom V →
        ∀ a : K₀, ∃ y ∈ Y, V.valuation y ^ ℓ = V.valuation (a : Ω F) := by
  by_cases h : ∃ U, AtCollarLevel p W u x U ∧ IsCoatom U
  · obtain ⟨U, hU, hrU⟩ := h
    obtain ⟨Y, hY, het, hd⟩ := exists_local_degree_of_genus_on_both_sides p k F hF hg W hW
      hp hr ℓ hℓ ho hne u hu x hxi huniq x₁ x₂ hx₁ hx₁x hxx₂ V₁ V₂ hV₁ hr₁ hV₂ hr₂
      Y₁ Y₂ hY₁ hY₂ het₁ het₂ hg₁ hg₂ U hU hrU
    have hroot := exists_value_root_of_decomposition_order p k F hF hW hp hℓ hne hu
      (hx₁.trans hx₁x) hxi hU Y hY hd
    obtain ⟨Z, hZ, hetZ, hz⟩ := exists_galois_root_over_point hF Y hY het hroot
    exact ⟨Z, hZ, hetZ, fun V hV hrV ↦ hz V (huniq U V hU hrU hV hrV)⟩
  · exact ⟨Y₁, hY₁, het₁, fun V hV hrV ↦ (h ⟨V, hV, hrV⟩).elim⟩

variable {p k F} in
omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- The points of type two on a positive rational level of a nonconstant function, as in §4,
`lem:etale-collars`: the residue of a suitable `z` is transcendental over the constants. -/
theorem exists_typeTwo_point [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    {u : K₀} (hu : (u : Ω F) ∉ Kbar k F) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ V, AtCollarLevel p W u ((i : ℝ) / n) V ∧ IsCoatom V ∧
      ∃ z ∈ V, ∀ c : Kbar k F, z - c ∉ V.nonunits := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have : CharZero (Ω F) := charZero_of_injective_algebraMap (algebraMap k (Ω F)).injective
  have hp0 : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Kbar k F) ^ i) hn
  have hc' : (c : Ω F) ^ n = (p : Ω F) ^ i := by
    have := congrArg (fun a : Kbar k F ↦ (a : Ω F)) hc
    simpa using this
  have hc0 : (c : Ω F) ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hc'
    exact pow_ne_zero i hp0 hc'.symm
  let z : Ω F := (u : Ω F) * (c : Ω F)⁻¹
  have hzK : z ∉ Kbar k F := fun h ↦ hu (by
    have := mul_mem h c.2
    rwa [show z * (c : Ω F) = u from inv_mul_cancel_right₀ hc0 _] at this)
  have hz : Transcendental (Kbar k F) z :=
    fun h ↦ hzK (mem_algebraicClosure_iff.mpr (h.restrictScalars k))
  obtain ⟨V, hV, hzV, hzc⟩ := exists_gauss_prolongation (W.comap (algebraMap (Kbar k F) (Ω F))) hz
  have hVW (a : Kbar k F) : (a : Ω F) ∈ V ↔ (a : Ω F) ∈ W := hV a
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (Kbar k F) {z}) (Ω F) := by
    have hd : Algebra.trdeg (Kbar k F) (Ω F) = 1 := by
      have h1 := trdeg_add_eq (A := Ω F) k (Kbar k F)
      have h2 := trdeg_add_eq (A := Ω F) k F
      rw [trdeg_eq_zero (R := k) (A := Kbar k F), zero_add] at h1
      rw [trdeg_eq_zero (R := F) (A := Ω F), add_zero, hF.trdeg_eq_one] at h2
      rw [h1, ← h2]
    have hb : IsTranscendenceBasis (Kbar k F) (fun _ : Unit ↦ z) :=
      (algebraicIndependent_unique_type_iff.mpr hz
        ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hd]; simp)
    have := hb.isAlgebraic
    rwa [Set.range_const] at this
  have hVc : IsCoatom V := isCoatom_of_gauss hr (π := (p : Kbar k F)) (by simpa using hp) hVW
    hzV hzc halg
  refine ⟨V, ⟨hVW, fun j m hm ↦ ?_⟩, hVc, z, hzV, hzc⟩
  have hz1 : V.valuation z = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr hzV) (not_lt.mp ?_)
    have := hzc 0
    rwa [map_zero, sub_zero] at this
  have hun : V.valuation (u : Ω F) ^ n = V.valuation (p : Ω F) ^ i := by
    rw [show (u : Ω F) = z * c from (inv_mul_cancel_right₀ hc0 _).symm, map_mul, hz1, one_mul,
      ← map_pow, hc', map_pow]
  have hp1 : V.valuation (p : Ω F) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V p)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro h
    have h' : j * n ≤ i * m := by exact_mod_cast ((div_lt_div_iff₀ hm' hn').mp h).le
    refine le_of_pow_le_pow_left₀ hn.ne' zero_le ?_
    rw [← pow_mul, mul_comm m n, pow_mul, hun, ← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one zero_le hp1 h'
  · intro h
    have h' : i * m ≤ j * n := by exact_mod_cast ((div_lt_div_iff₀ hn' hm').mp h).le
    refine le_of_pow_le_pow_left₀ hn.ne' zero_le ?_
    rw [← pow_mul, ← pow_mul, mul_comm m n, pow_mul _ n, hun, ← pow_mul]
    exact pow_le_pow_of_le_one zero_le hp1 h'

/-- **Roots at a single point of irrational level**, *The p-adic section conjecture* (6 October
2026), §4, `lem:etale-collars`. Choose points of type two on rational levels on both sides.
Resolution of nonsingularities makes them components of positive genus on étale covers. So the
points above the level lie in stable node annuli, and the values become divisible by `ℓ` on a
further étale cover. -/
theorem exists_etale_root_at_single_point [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (u : K₀) (hu : (u : Ω F) ∉ Kbar k F)
    (x : ℝ) (hx : 0 < x) (hxi : Irrational x)
    (huniq : ∀ V V', AtCollarLevel p W u x V → IsCoatom V → AtCollarLevel p W u x V' →
      IsCoatom V' → V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F))) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∀ V, AtCollarLevel p W u x V → IsCoatom V →
        ∀ a : K₀, ∃ y ∈ Y, V.valuation y ^ ℓ = V.valuation (a : Ω F) := by
  obtain ⟨i₁, n₁, hn₁, h1, h1x⟩ := DeepLevels.exists_nat_div_btwn le_rfl hx
  obtain ⟨i₂, n₂, hn₂, hx2, -⟩ := DeepLevels.exists_nat_div_btwn hx.le (lt_add_one x)
  have hcover (i n : ℕ) (hn : 0 < n) : ∃ V, AtCollarLevel p W u ((i : ℝ) / n) V ∧ IsCoatom V ∧
      ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
        (∀ (P : Place k F) (U : ValuationSubring (Ω F)), LiesOver k F U P →
          ∀ y ∈ Y, ∃ a : K₀, U.valuation y = U.valuation (a : Ω F)) ∧
        2 ≤ residueGenus (constantsHom Y) (V.comap (algebraMap Y (Ω F))) := by
    obtain ⟨V, hV, hVc, z, hz, hzc⟩ := exists_typeTwo_point hF hp hr hu i hn
    refine ⟨V, hV, hVc, Standard.exists_etale_two_le_residueGenus p k F hF hg V (fun a ha ↦ ?_)
      (fun h ↦ hp ?_) hVc z hz hzc⟩
    · exact (hV.1 (algebraMap k (Kbar k F) (algebraMap ℚ_[p] k a))).mpr (hW a ha)
    · simpa using (hV.1 (p : Kbar k F)⁻¹).mp (by simpa using h)
  obtain ⟨V₁, hV₁, hr₁, Y₁, hY₁, het₁, hg₁⟩ := hcover i₁ n₁ hn₁
  obtain ⟨V₂, hV₂, hr₂, Y₂, hY₂, het₂, hg₂⟩ := hcover i₂ n₂ hn₂
  exact exists_etale_root_of_genus_on_both_sides p k F hF hg W hW hp hr ℓ hℓ ho hne u hu x hxi
    huniq _ _ h1 h1x hx2 V₁ V₂ hV₁ hr₁ hV₂ hr₂ Y₁ Y₂ hY₁ hY₂ het₁ het₂ hg₁ hg₂

variable {k F} in
omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- A finite compositum of étale covers is étale, in terms of the values at the places. -/
theorem finite_compositum_unramified [CharZero k] (hF : IsCurveFunctionField k F)
    {ι : Type*} [Finite ι] (Y : ι → IntermediateField K₀ (Ω F))
    (hY : ∀ i, FiniteDimensional K₀ (Y i))
    (het : ∀ i, ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ Y i, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) :
    FiniteDimensional K₀ (⨆ i, Y i : IntermediateField K₀ (Ω F)) ∧
      ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ (⨆ i, Y i), ∃ a : K₀, V.valuation y = V.valuation (a : Ω F) := by
  obtain ⟨hfin, hfix⟩ := finite_compositum_fixed_by_inertia_powers Y 1 hY fun i ↦
    have := hY i
    inertia_pow_fixes_of_index hF fun P V hV y hy ↦ by simpa using het i P V hV y hy
  exact ⟨hfin, fun P V hV y hy ↦ by
    simpa using horizontal_index_of_inertia_pow_fixes hF hfix P V hV y hy⟩

variable {p k F} in
omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- If the values of `t ^ n` and `u ^ e` agree, the level `x` of `t` becomes the level
`n x / e` of `u`: the change of local parameter in §4, `lem:etale-collars`. -/
theorem AtCollarLevel.of_pow_eq {W V : ValuationSubring (Ω F)} {t u : K₀} {x : ℝ}
    (h : AtCollarLevel p W t x V) {n e : ℕ} (hn : 0 < n) (he : 0 < e)
    (heq : V.valuation (t : Ω F) ^ n = V.valuation (u : Ω F) ^ e) :
    AtCollarLevel p W u (n * x / e) V := by
  refine ⟨h.1, fun j m hm ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (V.valuation (u : Ω F) ^ m) ^ e = V.valuation (t : Ω F) ^ (m * n) := by
    rw [← pow_mul, mul_comm m e, pow_mul, ← heq, ← pow_mul, mul_comm n m]
  have hl := h.2 (j * e) (m * n) (Nat.mul_pos hm hn)
  constructor
  · intro hj
    refine le_of_pow_le_pow_left₀ he.ne' zero_le ?_
    rw [hpow, ← pow_mul]
    refine hl.1 ?_
    rw [div_lt_div_iff₀ hm' he'] at hj
    push_cast
    rw [div_lt_iff₀ (mul_pos hm' hn')]
    linarith
  · intro hj
    refine le_of_pow_le_pow_left₀ he.ne' zero_le ?_
    rw [hpow, ← pow_mul]
    refine hl.2 ?_
    rw [div_lt_div_iff₀ he' hm'] at hj
    push_cast
    rw [lt_div_iff₀ (mul_pos hm' hn')]
    linarith

/-- **Translation of deep levels into local parameters**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars`. There are finitely many functions `u i`, one for
each zero of `t`, such that a point on a deep irrational level `x` of `t` lies on the level
`n i * x / e i` of one of them, by the orders of `t` and `u i` at the zero. Each of these
levels is a single point of the analytic curve. -/
theorem exists_local_levels [CharZero k] (hF : IsCurveFunctionField k F)
    (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → K₀) (n e : ι → ℕ) (M : ℕ),
      (∀ i, (u i : Ω F) ∉ Kbar k F ∧ 0 < n i ∧ 0 < e i) ∧
      (∀ (x : ℝ) V, M < x → AtCollarLevel p W t x V →
        ∃ i, AtCollarLevel p W (u i) (n i * x / e i) V) ∧
      ∀ i, ∀ x : ℝ, M < x → Irrational x → ∀ V V', AtCollarLevel p W (u i) x V →
        AtCollarLevel p W (u i) x V' →
          V.comap (algebraMap K₀ (Ω F)) = V'.comap (algebraMap K₀ (Ω F)) := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  let B : IntermediateField (Kbar k F) (Ω F) :=
    (K₀).toSubfield.toIntermediateField
      fun c ↦ IntermediateField.subset_adjoin F _ c.property
  have hB : B.toSubfield = (algebraMap F (Ω F)).fieldRange ⊔ (Kbar k F).toSubfield := by
    have h : B.toSubfield = (K₀).toSubfield := Subfield.ext fun _ ↦ Iff.rfl
    rw [h, IntermediateField.adjoin_toSubfield]
    apply le_antisymm
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        exact le_sup_left (a := (algebraMap F (Ω F)).fieldRange)
          (b := (Kbar k F).toSubfield) ⟨x, rfl⟩
      · exact fun _ hx ↦ le_sup_right (a := (algebraMap F (Ω F)).fieldRange)
          (b := (Kbar k F).toSubfield) hx
    · refine sup_le ?_ fun x hx ↦ Subfield.subset_closure (.inr hx)
      rintro _ ⟨x, rfl⟩
      exact Subfield.subset_closure (.inl ⟨x, rfl⟩)
  let : WeilCurves.FunctionField.IsFunctionField (Kbar k F) B :=
    (isCurve_geometric_compositum hF B hB).isFunctionField
  let O := W.comap (algebraMap (Kbar k F) (Ω F))
  have hpO : (p : Kbar k F)⁻¹ ∉ O := fun h ↦ hp (by
    have h' : algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∈ W := h
    simpa using h')
  have hO : IsCoatom O := by
    refine ⟨fun h ↦ hpO (h ▸ ValuationSubring.mem_top _), fun Z hZ ↦ ?_⟩
    obtain ⟨a, haZ, haO⟩ := Set.exists_of_ssubset hZ
    have ha0 : a ≠ 0 := by rintro rfl; exact haO O.zero_mem
    refine eq_top_iff.mpr fun c _ ↦ ?_
    obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isCoatom hr (p := ((a⁻¹ : Kbar k F) : Ω F))
      (fun h ↦ haO (show (a : Ω F) ∈ W by simpa using h)) (c : Ω F)
    have hm' : a⁻¹ ^ m * c ∈ O := by
      change algebraMap (Kbar k F) (Ω F) (a⁻¹ ^ m * c) ∈ W
      rw [map_mul, map_pow]
      exact hm
    have : c = a ^ m * (a⁻¹ ^ m * c) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, one_mul]
    rw [this]
    exact Z.mul_mem _ _ (pow_mem haZ m) (hZ.le hm')
  have hT : DeepLevels.HasTorsionValues O (p : Kbar k F) := by
    let : Algebra ℚ_[p] (Kbar k F) :=
      ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k)).toAlgebra
    have : IsScalarTower ℚ_[p] k (Kbar k F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic ℚ_[p] (Kbar k F) := Algebra.IsAlgebraic.trans ℚ_[p] k _
    exact fun c hc ↦ exists_valuation_pow_eq_padic O (fun a ha ↦ hW a ha) hc
  have htr (a : B) (ha : (a : Ω F) ∉ Kbar k F) : Transcendental (Kbar k F) a := by
    intro h
    have h' : IsAlgebraic (Kbar k F) (a : Ω F) := h.algHom B.val
    exact ha (mem_algebraicClosure_iff.mpr (h'.restrictScalars k))
  obtain ⟨ι, hι, u, n, e, M, h1, h2, h3⟩ :=
    DeepLevels.exists_local_functions hO hpO hT (htr ⟨t, t.2⟩ ht)
  let v (V : ValuationSubring (Ω F)) := V.valuation.comap (algebraMap B (Ω F))
  have hp' (V : ValuationSubring (Ω F)) :
      v V (algebraMap (Kbar k F) B (p : Kbar k F)) = V.valuation (p : Ω F) := by
    simp [v]
  have hv (V : ValuationSubring (Ω F)) (hV : ∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W)
      (c : Kbar k F) : v V (algebraMap (Kbar k F) B c) ≤ 1 ↔ c ∈ O :=
    (V.valuation_le_one_iff _).trans (hV c)
  refine ⟨ι, hι, fun i ↦ ⟨u i, (u i).2⟩, n, e, M, fun i ↦ ⟨fun h ↦ (h1 i).1 ?_, (h1 i).2⟩,
    fun x V hx hV ↦ ?_, fun i x hx hxi V V' hV hV' ↦ ?_⟩
  · exact ⟨Polynomial.X - Polynomial.C ⟨u i, h⟩, Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      exact Subtype.ext rfl⟩
  · obtain ⟨i, hi⟩ := h2 (v V) (hv V hV.1) (by
      rw [hp']
      exact DeepLevels.isLevel_le hV.2 hx)
    exact ⟨i, hV.of_pow_eq (h1 i).2.1 (h1 i).2.2 hi⟩
  · ext a
    have hl (U : ValuationSubring (Ω F)) (hU : AtCollarLevel p W ⟨u i, (u i).2⟩ x U) :
        DeepLevels.AtLevel O (p : Kbar k F) (u i) x (v U) :=
      ⟨hv U hU.1, by rw [hp']; exact hU.2⟩
    have := h3 i x hx hxi (v V) (v V') (hl V hV) (hl V' hV') ⟨a, a.2⟩
    exact (V.valuation_le_one_iff _).symm.trans (this.trans (V'.valuation_le_one_iff _))

/-- **Divisibility on a single irrational level**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars` and `lem:stable-edge-root`. Near each zero,
translate a common deep irrational level of `t` into the local parameter by its order
and the valuation of its leading coefficient. Choose blowups and use model domination.
Vertices and smooth disk tubes give rational levels, so all points at this level are
in stable node annuli. Make their expansion factors divisible by `ℓ` on a common étale
cover and descend the cover. The annular unit formula gives divisibility of the value
of `t` there, since the constant value group is divisible. Completion does not change
the value group of a rank-one valued field.

The proof here takes the zeros one at a time, by functions `u i` with a single zero
(`exists_local_levels`): a deep irrational level of `u i` is a single point. Instead of
blowups and model domination, it uses points of positive genus on both sides of that point,
given by resolution of nonsingularities (`exists_etale_root_at_single_point`). The cover is
the compositum of the étale covers so obtained. -/
theorem exists_etale_divisible_level [CharZero k]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (N : ℕ) :
    ∃ x : ℝ, (N : ℝ) < x ∧ Irrational x ∧
      ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
        (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
          ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
        ∀ V, AtCollarLevel p W t x V → IsCoatom V →
          ∃ y ∈ Y, V.valuation y ^ ℓ = V.valuation (t : Ω F) := by
  obtain ⟨ι, hι, u, n, e, M, hu, hloc, huniq⟩ := exists_local_levels p k F hF W hW hp hr t ht
  have : Fintype ι := Fintype.ofFinite ι
  let x : ℝ := ((N + M * (1 + ∑ i, e i) : ℕ) : ℝ) + √2
  have hxi : Irrational x := irrational_sqrt_two.natCast_add _
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hxN : (N : ℝ) < x := by
    have : (N : ℝ) ≤ ((N + M * (1 + ∑ i, e i) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hxM (m : ℕ) (hm : m ≤ 1 + ∑ i, e i) : (M : ℝ) * m < x := by
    have : (M : ℝ) * m ≤ ((N + M * (1 + ∑ i, e i) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left M hm).trans (Nat.le_add_left _ _)
    linarith
  have hx0 : 0 < x := (Nat.cast_nonneg N).trans_lt hxN
  have hlev (i : ι) : (M : ℝ) < n i * x / e i ∧ Irrational (n i * x / e i) := by
    have he : (0 : ℝ) < e i := by exact_mod_cast (hu i).2.2
    have hn : (1 : ℝ) ≤ n i := by exact_mod_cast (hu i).2.1
    refine ⟨?_, (hxi.natCast_mul (hu i).2.1.ne').div_natCast (hu i).2.2.ne'⟩
    rw [lt_div_iff₀ he]
    have h1 := hxM (e i) ((Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
    nlinarith
  choose Y hY het hroot using fun i ↦ exists_etale_root_at_single_point p k F hF hg W hW hp hr
    ℓ hℓ ho hne (u i) (hu i).1 (n i * x / e i) ((Nat.cast_nonneg M).trans_lt (hlev i).1)
    (hlev i).2 fun V V' hV _ hV' _ ↦ huniq i _ (hlev i).1 (hlev i).2 V V' hV hV'
  obtain ⟨hfin, hunr⟩ := finite_compositum_unramified hF Y hY het
  refine ⟨x, hxN, hxi, ⨆ i, Y i, hfin, hunr, fun V hV hVc ↦ ?_⟩
  obtain ⟨i, hi⟩ := hloc x V (by simpa using hxM 1 (Nat.le_add_right _ _)) hV
  obtain ⟨y, hy, h⟩ := hroot i V hi hVc t
  exact ⟨y, le_iSup Y i hy, h⟩

/-- **The fibre at an irrational radius**, *The p-adic section conjecture* (6 October 2026),
§4, `lem:annular-unit` and the irrational-level step of `lem:etale-collars`. The values
of nonzero constants are rational powers of the value of `p`. Thus every nonzero
polynomial in `t` has a unique dominant term, common to all points on the level.
This specifies a single Gauss valuation on `Kbar(t)` of rank one with residue field
that of the constants. Prolongations to `Ω F` still have rank one and the same residue
field by algebraicity and algebraic closedness of the constant residue field. There are
only finitely many restrictions to the finite extension `Y / Kbar(t)`. -/
theorem irrational_level_fibre [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (x : ℝ) (hx : 0 < x) (hxi : Irrational x)
    (Y : IntermediateField K₀ (Ω F)) (hY : FiniteDimensional K₀ Y) :
    (∀ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 →
      ∃ (c : Kbar k F) (m : ℕ), ∀ V, AtCollarLevel p W t x V →
        V.valuation (d - (c : Ω F) * (t : Ω F) ^ m) <
          V.valuation ((c : Ω F) * (t : Ω F) ^ m)) ∧
    (∀ V, AtCollarLevel p W t x V → IsCoatom V ∧
      ∀ z : Ω F, V.valuation z = 1 → ∃ c : Kbar k F, V.valuation ((c : Ω F) - z) < 1) ∧
    ((fun V : ValuationSubring (Ω F) ↦ V.comap (algebraMap Y (Ω F))) ''
      {V | AtCollarLevel p W t x V}).Finite := by
  have _ := hr
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have ht0 : (t : Ω F) ≠ 0 := fun h ↦ ht (by rw [h]; exact (Kbar k F).zero_mem)
  have hconst := exists_pow_eq_zpow_of_Kbar (F := F) hW
  have hdom := exists_dominant_term hp ht0 hx hxi hconst
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (Kbar k F) {(t : Ω F)}) (Ω F) := by
    have := (isTranscendenceBasis_of_notMem hF ht).isAlgebraic
    rwa [Set.range_const] at this
  refine ⟨hdom, fun V hV ↦ ⟨?_,
    exists_sub_lt_one_of_atCollarLevel hp ht0 hx hxi hconst hdom halg hV⟩, ?_⟩
  · exact isCoatom_of_level V hp0 (valuation_natCast_lt_one hV hp) ht0 hx hxi hV.2
      (exists_pow_eq_of_atCollarLevel hconst hdom halg hp0 ht0 hV)
  · exact finite_comap_of_agree hF ht Y _ fun V₁ h₁ V₂ h₂ u hu h ↦
      mem_of_mem_of_atCollarLevel hp ht0 hx hxi hconst hdom h₁ h₂ hu h

/-- **Regular approximation on one irrational level**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:annular-unit` and `lem:etale-collars`. At each restriction to
`Y` multiply an element of the prescribed value by a constant to match the leading
residue, then use weak approximation. Clear denominators and invert the polynomial
denominator to leading order by its dominant monomial. -/
theorem exists_regular_root_at_irrational_level [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (t : K₀) (ht : (t : Ω F) ∉ Kbar k F) (x : ℝ) (hx : 0 < x) (hxi : Irrational x)
    (Y : IntermediateField K₀ (Ω F)) (hY : FiniteDimensional K₀ Y)
    (hdiv : ∀ V, AtCollarLevel p W t x V → IsCoatom V →
      ∃ y ∈ Y, V.valuation y ^ ℓ = V.valuation (t : Ω F)) :
    ∃ T : collarRing Y t, ∀ V, AtCollarLevel p W t x V →
      ∃ q : ℕ, 0 < q ∧ V.valuation ((t : Ω F)⁻¹ * (T : Ω F) ^ ℓ - 1) ^ q ≤
        V.valuation (p : Ω F) := by
  obtain ⟨hdom, hfib, hfin⟩ := irrational_level_fibre p k F hF W hW hp hr t ht x hx hxi Y hY
  have ht0 : (t : Ω F) ≠ 0 := fun he ↦ ht (he ▸ (Kbar k F).zero_mem)
  let S := {V | AtCollarLevel p W t x V}
  let f := algebraMap Y (Ω F)
  have hnon (V) (hV : V ∈ S) : ∃ a, f a ∉ V := by
    refine ⟨((p : Y)⁻¹), ?_⟩
    rw [map_inv₀, map_natCast]
    exact fun he ↦ hp ((hV.1 ((p : Kbar k F)⁻¹)).mp he)
  let b : Y := (algebraMap K₀ Y t)⁻¹
  have hb (z : Y) : f (b * z ^ ℓ - 1) = (t : Ω F)⁻¹ * (z : Ω F) ^ ℓ - 1 := by
    rw [map_sub, map_mul, map_pow, map_one, show b = (algebraMap K₀ Y t)⁻¹ from rfl, map_inv₀]
    rfl
  have hloc (V) (hV : V ∈ S) : ∃ z : Y, V.valuation (f (b * z ^ ℓ - 1)) < 1 := by
    simp only [hb]
    exact exists_rescaled_pow (hfib V hV).2 ht0 hℓ (hdiv V hV (hfib V hV).1)
  obtain ⟨y, hy⟩ := exists_simultaneous_pow_approx f S hfin (fun V hV ↦ (hfib V hV).1)
    hnon b ℓ hloc
  obtain ⟨d, hd, hd0, hdY⟩ := exists_collar_denominator hF Y t ht y y.property
  obtain ⟨c, m, hm⟩ := hdom d hd hd0
  let u := (c : Ω F) * (t : Ω F) ^ m
  have hu : u⁻¹ ∈ collarRing Y t := by
    rw [show u = (c : Ω F) * (t : Ω F) ^ m from rfl, mul_inv, ← inv_pow]
    exact (collarRing Y t).mul_mem
      (laurent_mem_collarRing Y (fun e ↦ ht0 (congrArg Subtype.val e))
        (Subalgebra.algebraMap_mem _ c⁻¹)) ((collarRing Y t).pow_mem
          ((collarUnit Y t (fun e ↦ ht0 (congrArg Subtype.val e)))⁻¹ : (collarRing Y t)ˣ).val.2 m)
  let T : collarRing Y t := ⟨u⁻¹ * (d * y), (collarRing Y t).mul_mem hu hdY⟩
  refine ⟨T, fun V hV ↦ ?_⟩
  have h1 := hy V hV
  rw [hb] at h1
  have h2 : V.valuation (u⁻¹ * d - 1) < 1 := by
    have hmu : V.valuation (d - u) < V.valuation u := hm V hV
    have huv : 0 < V.valuation u := zero_le.trans_lt hmu
    have hu0 := V.valuation.pos_iff.mp huv
    rw [show u⁻¹ * d - 1 = (d - u) / u by rw [sub_div, div_self hu0, div_eq_inv_mul],
      map_div₀, div_lt_one₀ huv]
    exact hmu
  let π := max (V.valuation ((t : Ω F)⁻¹ * (y : Ω F) ^ ℓ - 1)) (V.valuation (u⁻¹ * d - 1))
  have hπ : π < 1 := max_lt h1 h2
  have hmul : V.valuation ((t : Ω F)⁻¹ * (T : Ω F) ^ ℓ - 1) < 1 := by
    rw [show (T : Ω F) = (y : Ω F) * (u⁻¹ * d) by change u⁻¹ * (d * y) = _; ring,
      mul_pow, ← mul_assoc]
    have h := principal_mul V.valuation hπ (q := 1)
      (x := (t : Ω F)⁻¹ * (y : Ω F) ^ ℓ) (by rw [pow_one]; exact le_max_left _ _)
      (principal_pow V.valuation hπ one_ne_zero (x := u⁻¹ * d)
        (by rw [pow_one]; exact le_max_right _ _) ℓ)
    rw [pow_one] at h
    exact h.trans_lt hπ
  have hp0 : (p : Ω F) ≠ 0 := fun e ↦ hp (by rw [e, inv_zero]; exact W.zero_mem)
  obtain ⟨q, hq⟩ := exists_pow_lt_valuation_of_isCoatom (hfib V hV).1 hmul hp0
  exact ⟨q + 1, Nat.succ_pos _, (pow_le_pow_of_le_one zero_le hmul.le q.le_succ).trans hq.le⟩

/-- **Stable node collars carry annular approximants**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars`, `lem:stable-edge-root` and `lem:annular-unit`.
First obtain a regular approximate root at one irrational level of `t`. Compactness
gives a uniform error bound on an interval around that level. Shrinking to this interval
allows an empty exceptional set, and the same cover works for every closed subcollar. -/
theorem exists_stable_annular_approximants [CharZero k]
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
            HasAnnularApproximants p ℓ W Y t r a b := by
  obtain ⟨x, hN, hxi, Y, hY, hunram, hdiv⟩ :=
    exists_etale_divisible_level p k F hF hg W hW hp hr ℓ hℓ ho hne t ht N
  obtain ⟨T, hT⟩ := exists_regular_root_at_irrational_level p k F hF W hW hp hr ℓ hℓ.pos
    t ht x ((Nat.cast_nonneg N).trans_lt hN) hxi Y hY hdiv
  obtain ⟨u, v, q, hu, hv, hq, hbound⟩ := exists_collar_pow_bound hT
  have ht0 : t ≠ 0 := fun he ↦ ht (he ▸ (Kbar k F).zero_mem)
  refine ⟨max u N, v, ∅, le_max_right _ _, (max_lt hu hN).trans hv, isCompact_empty,
    by simp, fun r a b hr' hab hsub ↦ ⟨Y, hY, hunram, ?_⟩⟩
  apply HasAnnularApproximants.of_pow_bound hp hℓ.pos ht0 hq T
  exact hbound r a b hr' hab fun y hy ↦
    ⟨(le_max_left _ _).trans_lt (hsub hy).1.1, (hsub hy).1.2⟩

/-- Annular factors with a single piece: a ring isomorphism onto a complete ultrametric
normed ring with `‖1‖ = 1` in which the image of `x` factors as required. -/
theorem HasAnnularFactors.of_ringEquiv {A B : Type} [CommRing A] [NormedCommRing B]
    [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] (e : A ≃+* B) {ℓ : ℕ} {x : A}
    (h : ∃ (d c u : B) (S : Bˣ) (m : ℤ),
      (ℓ : B) * d = 1 ∧ ‖d‖ ≤ 1 ∧ ‖u - 1‖ < 1 ∧
        (∃ a : B, a ^ ℓ = c) ∧ (∃ T : Bˣ, T ^ ℓ = S) ∧
          e x = c * ((S ^ m : Bˣ) : B) * u) :
    HasAnnularFactors ℓ x :=
  ⟨Unit, inferInstance, fun _ ↦ B, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    e.trans (RingEquiv.piUnique fun _ : Unit ↦ B).symm, fun _ ↦ h⟩

variable {p k F} in
omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- On a closed collar with approximants, the regular functions `𝒯 = ∑ e j ^ (M + 1) * τ j`
and `𝒯' = ∑ e j ^ (M + 1) * τ' j`, with `τ j` an approximate `ℓ`-th root of `t / c j` and
`τ' j` its approximate inverse, satisfy `|1 - 𝒯 * 𝒯'| ≤ |p|` and
`|t * 𝒯' ^ ℓ - (𝒯 * 𝒯') ^ ℓ| ^ q ≤ |p|` at every rank-one point of the collar. -/
theorem HasAnnularApproximants.exists_approx_root [CharZero k] {W : ValuationSubring (Ω F)}
    {ℓ : ℕ} (hℓ : ℓ.Prime) {Y : IntermediateField K₀ (Ω F)} {t : K₀} {r a b : ℕ}
    (h : HasAnnularApproximants p ℓ W Y t r a b) (L : RingNorm (collarRing Y t))
    (hL : ∀ (x : collarRing Y t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W (t ^ r) a b,
        V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    (hπ : ∀ V ∈ collarValuations p W (t ^ r) a b, V.valuation (p : Ω F) < 1) :
    ∃ (q : ℕ) (𝒯 𝒯' : collarRing Y t), 0 < q ∧
      ∀ V ∈ collarValuations p W (t ^ r) a b,
        V.valuation (1 - (𝒯 : Ω F) * 𝒯') ≤ V.valuation (p : Ω F) ∧
          V.valuation ((t : Ω F) * (𝒯' : Ω F) ^ ℓ - ((𝒯 : Ω F) * 𝒯') ^ ℓ) ^ q ≤
            V.valuation (p : Ω F) := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨ι, hfin, e, T, T', c, m, q, hq, h1, h2⟩ := h
  have : Fintype ι := Fintype.ofFinite ι
  let S := collarValuations p W (t ^ r) a b
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  choose γ hγ using fun i ↦ IsAlgClosed.exists_pow_nat_eq (c i) hℓ.pos
  let κ : Kbar k F →+* collarRing Y t :=
    (algebraMap (Kbar k F) (Ω F)).codRestrict (collarRing Y t) fun c ↦
      ⟨Y.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.property⟩,
        fun P V hv _ ↦ coe_mem_of_liesOver hv c⟩
  have hκ (c : Kbar k F) : ((κ c : collarRing Y t) : Ω F) = c := rfl
  let τ (i : ι) : collarRing Y t := κ (γ i) * T i ^ (m i).toNat * T' i ^ (-m i).toNat
  let τ' (i : ι) : collarRing Y t := κ (γ i)⁻¹ * T' i ^ (m i).toNat * T i ^ (-m i).toNat
  have hτ (i : ι) : ((τ i : collarRing Y t) : Ω F) =
      (γ i : Ω F) * (T i : Ω F) ^ (m i).toNat * (T' i : Ω F) ^ (-m i).toNat := by
    simp [τ, hκ]
  have hτ' (i : ι) : ((τ' i : collarRing Y t) : Ω F) =
      (γ i : Ω F)⁻¹ * (T' i : Ω F) ^ (m i).toNat * (T i : Ω F) ^ (-m i).toNat := by
    simp [τ', hκ]
  have hbound (x : collarRing Y t) : ∃ M : ℕ, ∀ V ∈ S,
      V.valuation (p : Ω F) ^ M * V.valuation (x : Ω F) ≤ 1 := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (L x) hp'
    refine ⟨M, fun V hV ↦ ?_⟩
    have hle := (hL x M).mp (by rw [zpow_natCast]; exact hM.le) V hV
    have hp0 : V.valuation (p : Ω F) ^ M ≠ 0 := pow_ne_zero _ fun h0 ↦
      absurd (Valuation.zero_iff _ |>.mp h0) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [zpow_neg, zpow_natCast] at hle
    calc V.valuation (p : Ω F) ^ M * V.valuation (x : Ω F)
        ≤ V.valuation (p : Ω F) ^ M * (V.valuation (p : Ω F) ^ M)⁻¹ := mul_le_mul_right hle _
      _ = 1 := mul_inv_cancel₀ hp0
  choose Mx hMx using hbound
  obtain ⟨M, hM⟩ := Finite.exists_le fun ij : ι × ι ↦
    max (Mx (τ ij.2 * τ' ij.1)) (Mx (τ' ij.2 * τ ij.1))
  have hmono {V : ValuationSubring (Ω F)} (hV : V ∈ S) {M₀ M₁ : ℕ} {x : Ω F} (h01 : M₀ ≤ M₁)
      (hx : V.valuation (p : Ω F) ^ M₀ * V.valuation x ≤ 1) :
      V.valuation (p : Ω F) ^ M₁ * V.valuation x ≤ 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h01
    rw [pow_add, mul_comm (_ ^ M₀), mul_assoc]
    exact mul_le_one' (pow_le_one' (hπ V hV).le d) hx
  let 𝒯 : collarRing Y t := ∑ j, e j ^ (M + 1) * τ j
  let 𝒯' : collarRing Y t := ∑ j, e j ^ (M + 1) * τ' j
  have h𝒯 : ((𝒯 : collarRing Y t) : Ω F) = ∑ j, (e j : Ω F) ^ (M + 1) * (τ j : Ω F) := by
    simp [𝒯]
  have h𝒯' : ((𝒯' : collarRing Y t) : Ω F) = ∑ j, (e j : Ω F) ^ (M + 1) * (τ' j : Ω F) := by
    simp [𝒯']
  refine ⟨q, 𝒯, 𝒯', hq, fun V hV ↦ ?_⟩
  obtain ⟨i, hei, hej⟩ := h1 V hV
  obtain ⟨hTT, htc⟩ := h2 i V hV hei
  have hc0 : (c i : Ω F) ≠ 0 := ne_zero_of_principal_div V.valuation (hπ V hV) htc
  have hγ' : (γ i : Ω F) ^ ℓ = (c i : Ω F) := by rw [← hγ i]; rfl
  have hγ0 : (γ i : Ω F) ≠ 0 := fun h0 ↦ hc0 (by rw [← hγ', h0, zero_pow hℓ.ne_zero])
  have hii : V.valuation ((τ i : Ω F) * (τ' i : Ω F) - 1) ≤ V.valuation (p : Ω F) := by
    rw [hτ, hτ']
    exact val_tau_mul_sub_one_le V.valuation (hπ V hV) hγ0 hTT _ _
  have hA := val_sum_mul_sub_one_le V.valuation (hπ V hV) (fun j ↦ (e j : Ω F))
    (fun j ↦ (τ j : Ω F)) (τ' i : Ω F) i M hei hej hii fun j ↦
      hmono hV ((le_max_left _ _).trans (hM (i, j))) (by
        simpa using hMx (τ j * τ' i) V hV)
  have hB := val_sum_mul_sub_one_le V.valuation (hπ V hV) (fun j ↦ (e j : Ω F))
    (fun j ↦ (τ' j : Ω F)) (τ i : Ω F) i M hei hej (by rwa [mul_comm]) fun j ↦
      hmono hV ((le_max_right _ _).trans (hM (i, j))) (by
        simpa using hMx (τ' j * τ i) V hV)
  rw [← h𝒯, hτ'] at hA
  rw [← h𝒯', hτ] at hB
  exact principal_collar V.valuation (hπ V hV) hq.ne' hγ0 hγ' hTT htc hA hB

variable {p k F} in
/-- **The completion of the regular functions on a stable node collar**, *The p-adic section
conjecture* (6 October 2026), §4, `lem:annular-unit`. A norm given by the valuation bounds on
the collar is within a factor `p` of the uniform norm `σ` there, so `σ` extends to an
equivalent ultrametric power-multiplicative norm on the completion `A`, and each rank-one
point of the collar extends to a multiplicative seminorm on `A`. The approximate idempotents
`e i` lift to orthogonal idempotents of `A` summing to `1`; the nonzero ones split `A` as a
product of complete rings `e i * A`, normed by `σ`. On each factor `T i` is a unit, `ℓ` is a
unit of norm one since `ℓ ≠ p`, the constant `c i` has an `ℓ`-th root in `Kbar`, and
`t = c i * (T i ^ ℓ) ^ m i * u` with `σ (u - 1) ≤ p ^ (-1 / q) < 1`. -/
theorem HasAnnularApproximants.exists_annularFactors [CharZero k] {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ p) {Y : IntermediateField K₀ (Ω F)} {t : K₀}
    {r a b : ℕ} (h : HasAnnularApproximants p ℓ W Y t r a b) (L : RingNorm (collarRing Y t))
    (hL : ∀ (x : collarRing Y t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W (t ^ r) a b,
        V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing Y t →+* A)
    (hd : DenseRange f) (hn : ∀ x, ‖f x‖ = L x) :
    ∃ s : collarRing Y t, (s : Ω F) = t ∧ HasAnnularFactors ℓ (f s) := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let S := collarValuations p W (t ^ r) a b
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp1
  have hp0 : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcoe (c : Kbar k F) (V : ValuationSubring (Ω F)) (hV : V ∈ S) :
      (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W := hV.2.1 c
  -- `A` is nonzero and `‖1‖ ≤ 1`.
  have hL1 : L 1 ≤ 1 := by
    simpa using (hL 1 0).mpr fun V _ ↦ by simp
  have hA1 : ‖(1 : A)‖ ≤ 1 := by rw [← map_one f, hn]; exact hL1
  have hA0 : (1 : A) ≠ 0 := fun h0 ↦ by
    have : L 1 = 0 := by rw [← hn, map_one, h0, norm_zero]
    exact one_ne_zero ((map_eq_zero_iff_eq_zero L).mp this)
  have : Nontrivial A := nontrivial_of_ne 1 0 hA0
  -- `p` is not a unit on the collar.
  have hπ : ∀ V ∈ S, V.valuation (p : Ω F) < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨V₀, hV₀, h₀⟩ := hcon
    have hpk : (((p : Kbar k F)⁻¹ : Kbar k F) : Ω F) = (p : Ω F)⁻¹ := by simp
    have hW' : (p : Ω F)⁻¹ ∈ W := by
      rw [← hpk, ← hcoe _ V₀ hV₀, hpk, ← V₀.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ h₀
    have hall (V : ValuationSubring (Ω F)) (hV : V ∈ S) : V.valuation (p : Ω F) = 1 := by
      have hi : V.valuation (p : Ω F)⁻¹ ≤ 1 := by
        rw [V.valuation_le_one_iff, ← hpk, hcoe _ V hV, hpk]
        exact hW'
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (natCast_mem V p)) ?_
      calc (1 : V.ValueGroup) = V.valuation ((p : Ω F) * (p : Ω F)⁻¹) := by
            rw [mul_inv_cancel₀ hp0, map_one]
        _ = V.valuation (p : Ω F) * V.valuation (p : Ω F)⁻¹ := map_mul _ _ _
        _ ≤ V.valuation (p : Ω F) * 1 := mul_le_mul_right hi _
        _ = V.valuation (p : Ω F) := mul_one _
    have h1 : L 1 ≤ (p : ℝ) ^ (-1 : ℤ) := (hL 1 (-1)).mpr fun V hV ↦ by
      simp [hall V hV]
    have h2 : 1 ≤ L 1 := by
      have := one_le_norm_one A
      rwa [← map_one f, hn] at this
    have h3 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
      rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp'
    linarith
  -- The approximate root and its approximate inverse.
  obtain ⟨q, 𝒯, 𝒯', hq, happrox⟩ := h.exists_approx_root hℓ L hL hπ
  let s : collarRing Y t :=
    ⟨t, Y.algebraMap_mem t, fun _ V _ h ↦ (V.valuation_le_one_iff _).mp h.le⟩
  refine ⟨s, rfl, ?_⟩
  let z : collarRing Y t := 1 - 𝒯 * 𝒯'
  let w : collarRing Y t := s * 𝒯' ^ ℓ - (𝒯 * 𝒯') ^ ℓ
  have hz : L z ≤ (p : ℝ) ^ (-1 : ℤ) := (hL z (-1)).mpr fun V hV ↦ by
    simpa [z] using (happrox V hV).1
  have hw : L (w ^ q) ≤ (p : ℝ) ^ (-1 : ℤ) := (hL _ (-1)).mpr fun V hV ↦ by
    simpa [w, s] using (happrox V hV).2
  -- The constant `ℓ⁻¹` has norm at most one.
  let κ : Kbar k F →+* collarRing Y t :=
    (algebraMap (Kbar k F) (Ω F)).codRestrict (collarRing Y t) fun c ↦
      ⟨Y.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.property⟩,
        fun P V hv _ ↦ coe_mem_of_liesOver hv c⟩
  have hℓ0 : (ℓ : Kbar k F) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hdl : L (κ (ℓ : Kbar k F)⁻¹) ≤ 1 := by
    have hcop : p.Coprime ℓ := (Nat.coprime_primes (Fact.out : p.Prime) hℓ).mpr hne.symm
    have hnorm : ‖((ℓ : ℚ_[p]))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Padic.norm_natCast_eq_one_iff.mpr hcop, inv_one]
    have hmem : (((ℓ : Kbar k F)⁻¹ : Kbar k F) : Ω F) ∈ W := by
      have := hW _ hnorm
      simpa using this
    have := (hL (κ (ℓ : Kbar k F)⁻¹) 0).mpr fun V hV ↦ by
      rw [neg_zero, zpow_zero, V.valuation_le_one_iff]
      exact (hcoe _ V hV).mpr hmem
    rwa [zpow_zero] at this
  -- The power-multiplicative ultrametric norm on `A`.
  have hP : (0 : ℝ) < p := by positivity
  obtain ⟨hsum, hpow⟩ := sum_pow_bounds_of_denseRange L f hd hn hP
    (ringNorm_sum_le_of_valuation_bounds L (collarRing Y t).subtype S hp1 hL)
    (ringNorm_pow_ge_of_valuation_bounds L (collarRing Y t).subtype S hp1 hL)
  obtain ⟨N, hna, hpm, hone, hle, hcomp⟩ := exists_powMul_ringNorm hp'.le hA1 hsum hpow
  let ε := WithRingNorm.equiv N
  have : NormOneClass (WithRingNorm N) := ⟨hone⟩
  have : IsUltrametricDist (WithRingNorm N) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ hna x y
  have hNf (x : collarRing Y t) : ‖ε (f x)‖ ≤ L x := (hle (f x)).trans (hn x).le
  have hlt : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp'
  have hz' : ‖1 - ε (f 𝒯) * ε (f 𝒯')‖ < 1 := by
    rw [← map_mul, ← map_one ε, ← map_sub, ← map_mul, ← map_one f, ← map_sub]
    exact (hNf z).trans_lt (hz.trans_lt hlt)
  have hw' : ‖ε (f s) * ε (f 𝒯') ^ ℓ - (ε (f 𝒯) * ε (f 𝒯')) ^ ℓ‖ < 1 := by
    have heq : ε (f s) * ε (f 𝒯') ^ ℓ - (ε (f 𝒯) * ε (f 𝒯')) ^ ℓ = ε (f w) := by
      simp [w, map_sub, map_mul, map_pow]
    rw [heq]
    have hq0 : q ≠ 0 := hq.ne'
    have h1 : ‖ε (f w)‖ ^ q < 1 := by
      have : ‖ε (f w)‖ ^ q = ‖ε (f (w ^ q))‖ := by
        rw [map_pow, map_pow]
        exact (hpm _ (Nat.one_le_iff_ne_zero.mpr hq0)).symm
      rw [this]
      exact (hNf _).trans_lt (hw.trans_lt hlt)
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hq0).mp h1
  obtain ⟨U, u, -, hu, hx⟩ := exists_pow_mul_principal ℓ hz' hw'
  refine HasAnnularFactors.of_ringEquiv ε ⟨ε (f (κ (ℓ : Kbar k F)⁻¹)), 1, u, U ^ ℓ, 1, ?_,
    (hNf _).trans hdl, hu, ⟨1, one_pow ℓ⟩, ⟨U, rfl⟩, by rw [one_mul, zpow_one]; exact hx⟩
  have hcast : (ℓ : WithRingNorm N) = ε (f (κ (ℓ : Kbar k F))) := by simp
  rw [hcast, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hℓ0, map_one, map_one, map_one]

/-- **Annular factors on stable node collars**, *The p-adic section conjecture*
(6 October 2026), §4, `lem:etale-collars`, `lem:stable-edge-root` and
`lem:annular-unit`. Near each zero of `t`, use its order and the valuation of the
leading unit to translate a common deep interval to the local parameter. Choose node
annuli by blowups and apply model domination. The part outside the source node annuli
over a closed interval is compact. Its levels are rational, by the vertex and smooth
tube cases of `lem:etale-collars`; they form `S`.

Over a closed collar avoiding these levels, its inverse image lies in the source node
annuli. A common étale cover extracts `ℓ`-th roots of their stable edge coordinates.
By `lem:annular-unit`, on each annulus above the collar `t` is a constant times a
power of the edge coordinate times a principal unit. A norm given by the valuation
bounds on the collar is within a factor `p` of the uniform norm there. So a completion
of the regular functions in it is the algebra of the inverse image, the product of
these closed annuli: the regular functions are finite over the Laurent polynomials in
`t`, which are dense in the annulus algebra. This needs further decomposition. -/
theorem exists_stable_annular_factors [CharZero k]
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
            ∀ L : RingNorm (collarRing Y t),
              (∀ (x : collarRing Y t) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
                ∀ V ∈ collarValuations p W (t ^ r) a b,
                  V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
              ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing Y t →+* A),
                DenseRange f → (∀ x, ‖f x‖ = L x) →
                  ∃ s : collarRing Y t, (s : Ω F) = t ∧ HasAnnularFactors ℓ (f s) := by
  obtain ⟨u, v, S, hu, huv, hc, hq, h⟩ :=
    exists_stable_annular_approximants p k F hF hg W hW hp hr ℓ hℓ ho hne t ht N
  refine ⟨u, v, S, hu, huv, hc, hq, fun r a b hr0 hab hI ↦ ?_⟩
  obtain ⟨Y, hfin, het, hY⟩ := h r a b hr0 hab hI
  exact ⟨Y, hfin, het, fun L hL A _ _ f hd hn ↦
    hY.exists_annularFactors hW hℓ hne L hL A f hd hn⟩

end Goals

end SectionConjecture.Phase2
