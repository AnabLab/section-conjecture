import SectionConjecture.Phase2.CollarCompletion
import SectionConjecture.Phase2.NodeParts
import SectionConjecture.Phase2.DeepLevels
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Phase2.TypeTwoPoints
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

/-- A polynomial denominator clears all horizontal poles away from zero and infinity. -/
private theorem exists_collar_denominator (hF : IsCurveFunctionField k F)
    (Y : IntermediateField K₀ (Ω F)) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (y : Ω F) (hy : y ∈ Y) :
    ∃ d ∈ Algebra.adjoin (Kbar k F) {(t : Ω F)}, d ≠ 0 ∧ d * y ∈ collarRing Y t := by
  let R := Algebra.adjoin (Kbar k F) {(t : Ω F)}
  have htr : Transcendental (Kbar k F) (t : Ω F) :=
    fun h ↦ ht (mem_algebraicClosure_iff.mpr (h.restrictScalars k))
  have hd : Algebra.trdeg (Kbar k F) (Ω F) = 1 := by
    have h1 := trdeg_add_eq (A := Ω F) k (Kbar k F)
    have h2 := trdeg_add_eq (A := Ω F) k F
    rw [trdeg_eq_zero (R := k) (A := Kbar k F), zero_add] at h1
    rw [trdeg_eq_zero (R := F) (A := Ω F), add_zero, hF.trdeg_eq_one] at h2
    rw [h1, ← h2]
  have hb : IsTranscendenceBasis (Kbar k F) (fun _ : Unit ↦ (t : Ω F)) :=
    (algebraicIndependent_unique_type_iff.mpr htr
      ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hd]; simp)
  have : Algebra.IsAlgebraic R (Ω F) := by
    have ha := hb.isAlgebraic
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

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

section Goals

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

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
`ξ''`, so this is the value of a function on `Y'`. This needs further decomposition. -/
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
  sorry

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
only finitely many restrictions to the finite extension `Y / Kbar(t)`.
This needs further decomposition. -/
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
  sorry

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
