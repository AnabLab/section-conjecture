import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Invariant.Profinite
import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.PadicRankExtension
import SectionConjecture.Standard.TwoGeneratorKummer
import SectionConjecture.Standard.ValuationConjugate

/-!
# A valuation ring with inertia for a pro-`q` group with two generators

Let `H` be a pro-`q` group as in `TwoGeneratorKummer.lean`, inside `Gal(M/K)`, with fixed field `E`.
We construct a valuation ring `W` of `M` in which `q` is invertible, that is stable under `H` and
such that some nontrivial element of `H` acts trivially on the residue field of `W`
(`TwoGen.exists_stab_inert`).

The rigid elements give a valuation ring `O` of `E` whose value group is not `q`-divisible, and such
that `1 + 𝔪` consists of `q`-th powers. We enlarge `O` so that `q` becomes invertible
(`exists_coarsening`) and take any extension `W` to `M`. It is stable under `H` since `1 + 𝔪`
consists of `q`-th powers (`TwoGen.stab`: this is Hensel's lemma for extensions of degree `q`).
Finally, `E(x ^ (1/q)) / E` is totally ramified if the value of `x` is not divisible by `q`, so
the inertia group is not trivial (`TwoGen.exists_inert`).
-/

namespace SectionConjecture.Standard.TwoGeneratorKummer

open IndependentValuations TauCeti

/-! ### Making `q` invertible -/

section Coarsening

variable {E : Type*} [Field E] {q : ℕ} [Fact q.Prime] {O : ValuationSubring E}

/-- If `1 + 𝔪` consists of `q`-th powers, then the values between `v(q)` and `1` are divisible
by `q`. -/
theorem exists_valuation_eq_pow (h1 : ∀ u, O.valuation (1 - u) < 1 → ∃ t, u = t ^ q)
    {z : E} (hz : O.valuation (q : E) ≤ O.valuation z) (hz1 : O.valuation z ≤ 1) :
    ∃ y, O.valuation z = O.valuation y ^ q := by
  have hqp := (Fact.out : q.Prime)
  rcases hz1.eq_or_lt with hz1 | hz1
  · exact ⟨1, by rw [hz1, map_one, one_pow]⟩
  have hqO : O.valuation (q : E) < 1 := hz.trans_lt hz1
  obtain ⟨t, ht⟩ := h1 (1 + z) (by
    rw [show 1 - (1 + z) = -z by ring, Valuation.map_neg]; exact hz1)
  have hzO : z ∈ O := O.mem_of_valuation_le_one _ hz1.le
  have ht1 : O.valuation t ≤ 1 := by
    by_contra! h
    have h2 : O.valuation (t ^ q) ≤ 1 := by
      rw [← ht]; exact (O.valuation_le_one_iff _).mpr (add_mem (one_mem _) hzO)
    rw [map_pow] at h2
    exact absurd h2 (not_le.mpr (one_lt_pow₀ h hqp.ne_zero))
  have htO : t ∈ O := O.mem_of_valuation_le_one _ ht1
  have key : ∀ w ∈ O, ∃ r ∈ O, (1 + w) ^ q = 1 + w ^ q + q * w * r := by
    intro w hw
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hqp (1 : O) ⟨w, hw⟩
    refine ⟨r, r.2, ?_⟩
    have := congrArg Subtype.val hr
    push_cast at this
    rw [this]; ring
  set w := t - 1
  have hwO : w ∈ O := sub_mem htO (one_mem _)
  obtain ⟨r, hr, h2⟩ := key w hwO
  have h3 : z = w ^ q + q * (w * r) := by
    have h4 : (1 + w) ^ q = 1 + z := by rw [ht]; ring
    linear_combination -h4 + h2
  have hwr : O.valuation (q * (w * r)) ≤ O.valuation (q : E) := by
    rw [map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (mul_mem hwO hr))
  have hw1 : O.valuation w < 1 := by
    have h4 : O.valuation (w ^ q) < 1 := by
      rw [show w ^ q = z - q * (w * r) by linear_combination -h3]
      exact O.valuation.map_sub_lt hz1 (hwr.trans_lt hqO)
    rw [map_pow] at h4
    by_contra! h
    exact absurd h4 (not_lt.mpr (one_le_pow₀ h))
  refine ⟨w, ?_⟩
  rw [← map_pow]
  by_cases hq0 : O.valuation (q : E) = 0
  · have : (q : E) = 0 := by simpa using hq0
    rw [h3, this, zero_mul, add_zero]
  have hwr' : O.valuation (q * (w * r)) < O.valuation (q : E) := by
    rw [map_mul, map_mul]
    have h4 : O.valuation w * O.valuation r < 1 :=
      (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)).trans_lt hw1
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr hq0) h4
  have h5 : w ^ q = z - q * (w * r) := by linear_combination -h3
  rw [h5, Valuation.map_sub_eq_of_lt_left _ (hwr'.trans_le hz)]

/-- We may enlarge `O` such that `q` becomes invertible. -/
theorem exists_coarsening (hq0 : (q : E) ≠ 0)
    (h1 : ∀ u, O.valuation (1 - u) < 1 → ∃ t, u = t ^ q)
    (h2 : ∃ x, x ≠ 0 ∧ ∀ y, O.valuation x ≠ O.valuation y ^ q) :
    ∃ O' : ValuationSubring E, O'.valuation (q : E) = 1 ∧
      (∀ u, O'.valuation (1 - u) < 1 → ∃ t, u = t ^ q) ∧
      ∃ x, x ≠ 0 ∧ ∀ y, O'.valuation x ≠ O'.valuation y ^ q := by
  have hqO : (q : E) ∈ O := natCast_mem O q
  have hmono : ∀ {m n : ℕ} {z : E}, m ≤ n → (q : E) ^ m * z ∈ O → (q : E) ^ n * z ∈ O := by
    intro m n z hmn hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add, mul_comm ((q : E) ^ m), mul_assoc]
    exact mul_mem (pow_mem hqO k) hz
  let O' : ValuationSubring E :=
    { carrier := {z | ∃ n : ℕ, (q : E) ^ n * z ∈ O}
      mul_mem' := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        exact mul_mem hm hn
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨max m n, ?_⟩
        rw [mul_add]
        exact add_mem (hmono (le_max_left _ _) hm) (hmono (le_max_right _ _) hn)
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro a ⟨m, hm⟩
        exact ⟨m, by rw [mul_neg]; exact neg_mem hm⟩
      mem_or_inv_mem' := fun x => (O.mem_or_inv_mem x).imp (fun h => ⟨0, by simpa using h⟩)
        fun h => ⟨0, by simpa using h⟩ }
  have hle : O ≤ O' := fun z hz => ⟨0, by simpa using hz⟩
  refine ⟨O', ?_, ?_, ?_⟩
  · exact IsUnitIn.of_mem (hle hqO) ⟨1, by rw [pow_one, mul_inv_cancel₀ hq0]; exact one_mem _⟩ hq0
  · intro u hu
    refine h1 u ?_
    rw [valuation_lt_one_iff_inv] at hu ⊢
    exact hu.imp_right fun h h' => h (hle h')
  · obtain ⟨x, hx0, hx⟩ := h2
    refine ⟨x, hx0, fun y hy => ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (Fact.out : q.Prime).ne_zero] at hy
      exact hx0 (by simpa using hy)
    -- units of `O'` have divisible values
    have hv0 : 0 < O.valuation (q : E) := zero_lt_iff.mpr ((map_ne_zero _).mpr hq0)
    have key : ∀ (n : ℕ) (u : E), O.valuation (q : E) ^ n ≤ O.valuation u → O.valuation u ≤ 1 →
        ∃ y, O.valuation u = O.valuation y ^ q := by
      intro n
      induction n with
      | zero =>
        intro u hu hu1
        exact ⟨1, by rw [map_one, one_pow]; exact le_antisymm hu1 (by simpa using hu)⟩
      | succ n ih =>
        intro u hu hu1
        rcases le_total (O.valuation (q : E)) (O.valuation u) with h | h
        · exact exists_valuation_eq_pow h1 h hu1
        · obtain ⟨y₁, hy₁⟩ := ih (u / q) (by
            rw [map_div₀, le_div_iff₀ hv0, ← pow_succ]; exact hu) (by
            rw [map_div₀, div_le_one₀ hv0]; exact h)
          obtain ⟨y₂, hy₂⟩ := exists_valuation_eq_pow h1 (z := (q : E)) le_rfl
            ((O.valuation_le_one_iff _).mpr hqO)
          refine ⟨y₁ * y₂, ?_⟩
          rw [map_mul, mul_pow, ← hy₁, ← hy₂, ← map_mul, div_mul_cancel₀ _ hq0]
    have key' : ∀ u : E, u ≠ 0 → u ∈ O' → u⁻¹ ∈ O' → ∃ y, O.valuation u = O.valuation y ^ q := by
      have aux : ∀ u : E, u ≠ 0 → u⁻¹ ∈ O' → O.valuation u ≤ 1 →
          ∃ y, O.valuation u = O.valuation y ^ q := by
        rintro u hu0 ⟨n, hn⟩ hu1
        refine key n u ?_ hu1
        rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, ← div_eq_mul_inv,
          div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hu0))] at hn
        exact hn
      intro u hu0 hu hu'
      rcases le_total (O.valuation u) 1 with h | h
      · exact aux u hu0 hu' h
      · obtain ⟨y, hy⟩ := aux u⁻¹ (inv_ne_zero hu0) (by rwa [inv_inv]) (by
          rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
        exact ⟨y⁻¹, by rw [map_inv₀, inv_pow, ← hy, map_inv₀, inv_inv]⟩
    have hyq : O'.valuation (x / y ^ q) = 1 := by
      rw [map_div₀, map_pow, ← hy, div_self]
      exact (map_ne_zero _).mpr hx0
    obtain ⟨w, hw⟩ := key' (x / y ^ q) (div_ne_zero hx0 (pow_ne_zero _ hy0)) (IsUnitIn.mem hyq)
      (IsUnitIn.mem (IsUnitIn.inv hyq))
    refine hx (w * y) ?_
    rw [map_mul, mul_pow, ← hw, ← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hy0)]

end Coarsening

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [IsAlgClosed M] [Algebra.IsAlgebraic K M]

/-- `M` is separable, hence Galois, over the fixed field of any group. -/
theorem isGalois_fixedField (J : Subgroup Gal(M/K)) :
    IsGalois (IntermediateField.fixedField J) M := by
  set L := IntermediateField.fixedField J
  have hp : PerfectField L := by
    obtain ⟨p, hp⟩ := ExpChar.exists L
    have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap L M).injective p
    have hinj : Function.Injective fun x : M => x ^ p := frobenius_inj M p
    have : PerfectRing L p := PerfectRing.ofSurjective L p fun z => by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : M) (expChar_pos L p)
      refine ⟨⟨w, Fixed.mem_fixedField.mpr fun g hg => hinj ?_⟩, Subtype.ext hw⟩
      change g w ^ p = w ^ p
      rw [← map_pow, hw]
      exact Fixed.mem_fixedField.mp z.2 g hg
    exact PerfectRing.toPerfectField L p
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_top (K := K) L
  have : Normal L M := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  exact IsGalois.mk

/-- If `W` and `g⁻¹ W` have the same restriction to the fixed field of `J`, then `g σ`
preserves `W` for some `σ ∈ J`. -/
theorem exists_stab_mul {J : Subgroup Gal(M/K)} (hJ : IsClosed (J : Set Gal(M/K)))
    {W : ValuationSubring M} {g : Gal(M/K)}
    (h : ∀ x, Fixed J x → (x ∈ W ↔ g x ∈ W)) : ∃ σ ∈ J, Stab W (g * σ) := by
  have := isGalois_fixedField J
  have : Normal K M := TwoGen.normal
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq (K := IntermediateField.fixedField J)
    (W₁ := W) (W₂ := W.comap (g : M →+* M)) (by
      ext x
      exact h x (Fixed.mem_fixedField.mp x.2))
  refine ⟨σ.restrictScalars K, mem_of_forall_fixed hJ fun z hz => ?_, fun x => ?_⟩
  · exact σ.commutes ⟨z, Fixed.mem_fixedField.mpr hz⟩
  · have h1 := (SetLike.ext_iff.mp hσ) (σ x)
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h1
    exact h1.symm

namespace TwoGen

variable {q : ℕ} [Fact q.Prime] {H : Subgroup Gal(M/K)} [CompactSpace Gal(M/K)]
  {W : ValuationSubring M}

/-- The valuation ring on `M` that comes from the rigid elements. -/
theorem exists_valuationSubring_top (hH : TwoGen q H)
    (hneg : ∃ e : M, Fixed H e ∧ e ^ q = -1) :
    ∃ W : ValuationSubring M, W.valuation (q : M) = 1 ∧
      (∀ u, Fixed H u → W.valuation (1 - u) < 1 → ∃ t, Fixed H t ∧ u = t ^ q) ∧
        ∃ x, x ≠ 0 ∧ Fixed H x ∧ ∀ y, Fixed H y → W.valuation x ≠ W.valuation y ^ q := by
  obtain ⟨O, h1, h2⟩ := hH.exists_valuationSubring hneg
  have hq0 : ((q : IntermediateField.fixedField H)) ≠ 0 := fun h =>
    hH.natCast_ne_zero (by simpa using congrArg Subtype.val h)
  obtain ⟨O', hq, h1, x, hx0, hx⟩ := exists_coarsening hq0 h1 h2
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension O'
    (algebraMap (IntermediateField.fixedField H) M)
  refine ⟨W, ?_, fun u hu hu1 => ?_, x, fun h => hx0 (Subtype.ext h),
    Fixed.mem_fixedField.mp x.2, fun y hy h => ?_⟩
  · have := (valuation_algebraMap_eq_iff hW (q : IntermediateField.fixedField H) 1).mpr
      (by rw [hq, map_one])
    simpa using this
  · obtain ⟨t, ht⟩ := h1 ⟨u, Fixed.mem_fixedField.mpr hu⟩ (by
      have := (valuation_algebraMap_lt_iff hW
        (1 - ⟨u, Fixed.mem_fixedField.mpr hu⟩ : IntermediateField.fixedField H) 1).mp
        (by rw [map_one, map_one]; exact hu1)
      rwa [map_one] at this)
    exact ⟨t, Fixed.mem_fixedField.mp t.2, congrArg Subtype.val ht⟩
  · refine hx ⟨y, Fixed.mem_fixedField.mpr hy⟩ ?_
    have := (valuation_algebraMap_eq_iff hW x
      (⟨y, Fixed.mem_fixedField.mpr hy⟩ ^ q : IntermediateField.fixedField H)).mp
      (by rw [map_pow, map_pow]; exact h)
    rwa [map_pow] at this

omit [IsAlgClosed M] [CompactSpace Gal(M/K)] in
/-- The stabilizer of a valuation ring is closed. -/
theorem isClosed_stab (W : ValuationSubring M) : IsClosed {g : Gal(M/K) | Stab W g} := by
  have h1 : {g : Gal(M/K) | Stab W g} = ⋂ x : M, {g | g x ∈ W ↔ x ∈ W} := by
    ext g; simp [Stab]
  rw [h1]
  refine isClosed_iInter fun x => ?_
  have h2 := (((ValuationConjugate.isLocallyConstant_apply (K := K) x).comp
    fun y => (y ∈ W ↔ x ∈ W)).isClosed_fiber True)
  simpa only [Function.comp_apply, eq_iff_iff, iff_true] using h2

/-- **`W` is stable under `H`**, if `1 + 𝔪` consists of `q`-th powers in the fixed field. -/
theorem stab (hH : TwoGen q H)
    (h1 : ∀ u, Fixed H u → W.valuation (1 - u) < 1 → ∃ t, Fixed H t ∧ u = t ^ q)
    {h : Gal(M/K)} (hh : h ∈ H) : Stab W h := by
  have hqp := (Fact.out : q.Prime)
  have hnorm : Normal K M := TwoGen.normal
  let D : Subgroup Gal(M/K) :=
    { carrier := {g | g ∈ H ∧ Stab W g}
      mul_mem' := fun ha hb => ⟨H.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
      one_mem' := ⟨H.one_mem, Stab.one⟩
      inv_mem' := fun ha => ⟨H.inv_mem ha.1, ha.2.inv⟩ }
  have hDH : D ≤ H := fun g hg => hg.1
  have hDc : IsClosed (D : Set Gal(M/K)) := hH.isClosed.inter (isClosed_stab W)
  by_contra hcon
  have hlt : D < H := lt_of_le_of_ne hDH fun h' => hcon (h'.symm ▸ hh : h ∈ D).2
  obtain ⟨H₁, h₀, hH₁, hDH₁, hc⟩ := exists_isCyc hH.isClosed hH.isProP hDc hlt
  -- the conjugates of `W` have pairwise incomparable restrictions to the fixed field of `H₁`
  have hdist : ∀ k, ¬ q ∣ k → ∃ x, Fixed H₁ x ∧ x ∈ W ∧ (h₀ ^ k) x ∉ W := by
    intro k hk
    by_contra! hle
    have hle' : ∀ (n : ℕ) x, Fixed H₁ x → x ∈ W → ((h₀ ^ k) ^ n) x ∈ W := by
      intro n
      induction n with
      | zero => intro x _ hx; simpa using hx
      | succ n ih =>
        intro x hx hxW
        rw [pow_succ, AlgEquiv.mul_apply]
        exact ih _ (hc.fixed_pow_apply hx k) (hle x hx hxW)
    obtain ⟨σ, hσ, hs⟩ := exists_stab_mul hH₁ (W := W) (g := h₀ ^ k) fun x hx =>
      ⟨hle x hx, fun hgx => by
        have h2 := hle' (q - 1) _ (hc.fixed_pow_apply hx k) hgx
        rw [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel hqp.one_le, ← pow_mul,
          mul_comm, pow_mul] at h2
        rwa [hx _ (H₁.pow_mem hc.pow_mem k)] at h2⟩
    have h2 : h₀ ^ k * σ ∈ H₁ := hDH₁ ⟨H.mul_mem (H.pow_mem hc.mem k) (hc.le hσ), hs⟩
    exact hk (hc.pow_mem_iff ((H₁.mul_mem_cancel_right hσ).mp h2))
  -- the fixed field `F` of `H₁`, as an extension of the fixed field `E` of `H`
  set E := IntermediateField.fixedField H
  have hE : ∀ z : E, Fixed H (z : M) := fun z => Fixed.mem_fixedField.mp z.2
  let F : IntermediateField E M :=
    { carrier := {z | Fixed H₁ z}
      mul_mem' := Fixed.mul
      one_mem' := Fixed.one
      add_mem' := Fixed.add
      zero_mem' := fun g _ => map_zero g
      algebraMap_mem' := fun z => (hE z).mono hc.le
      inv_mem' := fun _ => Fixed.inv }
  have hF : ∀ z : F, Fixed H₁ (z : M) := fun z => z.2
  have hEM : Algebra.IsAlgebraic E M := Algebra.IsAlgebraic.tower_top (K := K) E
  have hEn : Normal E M := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have hFn : Normal E F := by
    rw [IntermediateField.normal_iff_forall_map_le']
    rintro σ _ ⟨z, hz, rfl⟩
    have h2 : σ.restrictScalars K ∈ H := mem_of_forall_fixed hH.isClosed fun z hz =>
      σ.commutes ⟨z, Fixed.mem_fixedField.mpr hz⟩
    exact hc.fixed_apply (hF ⟨z, hz⟩) h2
  -- elements of `F` that separate `W` from its conjugates
  have hsep : ∀ k, ¬ q ∣ k → ∃ d, Fixed H₁ d ∧ W.valuation d = 1 ∧ (∀ i, (h₀ ^ i) d ∈ W) ∧
      W.valuation ((h₀ ^ k) d) < 1 := by
    intro k hk
    obtain ⟨x, hx, hxW, hxk⟩ := hdist k hk
    let V : ℕ → ValuationSubring F := fun i =>
      W.comap (((h₀ ^ i : Gal(M/K)) : M →+* M).comp (algebraMap F M))
    let O := (W.comap (algebraMap F M)).comap (algebraMap E F)
    have hV : ∀ i, ValuationConjugate.Below O (V i) := by
      intro i a ha
      change (h₀ ^ i) (a : M) ∈ W
      rw [hE a _ (H.pow_mem hc.mem i)]
      exact ha
    obtain ⟨s, hs1, hs⟩ := ValuationConjugate.exists_denominator (O := O)
      (W := W.comap (algebraMap F M)) rfl (x := ⟨x, hx⟩) hxW
    refine ⟨s, hF s, ?_, fun i => (hs _ (hV i)).1, ?_⟩
    · have := (valuation_algebraMap_eq_iff (W := W) (L := M) (K := F) rfl s 1).mpr
        (by rw [hs1, map_one])
      simpa using this
    · have h2 : (h₀ ^ k) (s : M) * (h₀ ^ k) x ∈ W := by
        rw [← map_mul]; exact (hs _ (hV k)).2
      by_contra! h3
      apply hxk
      have h4 := (W.valuation_le_one_iff _).mpr h2
      rw [map_mul] at h4
      exact W.mem_of_valuation_le_one _ ((le_mul_of_one_le_left' h3).trans h4)
  choose! d hdF hd1 hdW hdk using hsep
  let s := ∏ k ∈ (Finset.range q).erase 0, d k
  have hnd : ∀ k ∈ (Finset.range q).erase 0, ¬ q ∣ k := fun k hk h => by
    rw [Finset.mem_erase, Finset.mem_range] at hk
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk.1) h) (not_le.mpr hk.2)
  have hsF : Fixed H₁ s := Fixed.prod _ _ fun k hk => hdF k (hnd k hk)
  have hs1 : W.valuation s = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun k hk => hd1 k (hnd k hk)
  have hsk : ∀ k ∈ (Finset.range q).erase 0, W.valuation ((h₀ ^ k) s) < 1 := by
    intro k hk
    rw [map_prod, ← Finset.mul_prod_erase _ _ hk, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hdk k (hnd k hk))
    exact (W.valuation_le_one_iff _).mpr (prod_mem fun j hj =>
      hdW j (hnd j (Finset.mem_of_mem_erase hj)) k)
  have hs0 : h₀ s ≠ s := fun h => by
    have h2 := hsk 1 (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr hqp.one_lt⟩)
    rw [pow_one, h, hs1] at h2
    exact lt_irrefl _ h2
  obtain ⟨ζ, hζ, a, ha, ha0, haF, haq, hha⟩ := hc.exists_eigenvector hH hsF hs0
  -- `a` and the trace `t` of `s` are congruent to `s`
  have hsum : ∀ ω : M, ω ^ q = 1 →
      W.valuation (∑ i ∈ Finset.range q, ω ^ i * (h₀ ^ i) s - s) < 1 := by
    intro ω hω
    have hω1 : W.valuation ω = 1 := by
      have : W.valuation ω ^ q = 1 := by rw [← map_pow, hω, map_one]
      exact (pow_eq_one_iff_of_nonneg zero_le hqp.ne_zero).mp this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hqp.pos)]
    simp only [pow_zero, one_mul, AlgEquiv.one_apply, add_sub_cancel_left]
    refine W.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow, hω1, one_pow, one_mul]
    exact hsk i hi
  set t := ∑ i ∈ Finset.range q, (h₀ ^ i) s with ht
  have htH : Fixed H t := hc.fixed_trace hsF
  have hts : W.valuation (t - s) < 1 := by
    simpa only [one_pow, one_mul] using hsum 1 (one_pow q)
  have hta : W.valuation (t - a) < 1 := by
    have := W.valuation.map_sub_lt hts (ha ▸ hsum ζ hζ)
    simpa using this
  have ht1 : W.valuation t = 1 := by
    have := Valuation.map_add_eq_of_lt_right W.valuation (x := t - s) (y := s) (by rwa [hs1])
    rwa [sub_add_cancel, hs1] at this
  have ht0 : t ≠ 0 := IsUnitIn.ne_zero ht1
  have hat : W.valuation (1 - a / t) < 1 := by
    rw [show 1 - a / t = (t - a) / t by field_simp, map_div₀, ht1, div_one]
    exact hta
  have hatW : a / t ∈ W := by
    have := sub_mem (one_mem W) (W.mem_of_valuation_le_one _ hat.le)
    simpa using this
  have hatq : W.valuation (1 - (a / t) ^ q) < 1 := by
    have h2 := mul_neg_geom_sum (a / t) q
    rw [← h2, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).mpr
      (sum_mem fun j _ => pow_mem hatW j))).trans_lt hat
  obtain ⟨τ, hτ, h2⟩ := h1 ((a / t) ^ q) (by rw [div_pow]; exact haq.div (htH.pow q)) hatq
  have hat0 : a / t ≠ 0 := div_ne_zero ha0 ht0
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    rw [zero_pow hqp.ne_zero] at h2
    exact pow_ne_zero _ hat0 h2
  have h3 := hH.fixed_root (ω := a / t / τ) (by
    rw [div_pow, h2, div_self (pow_ne_zero _ hτ0)])
  have h4 : a = a / t / τ * τ * t := by field_simp
  apply hha
  rw [h4]
  exact ((h3.mul hτ).mul htH) h₀ hc.mem

/-- **Nontrivial inertia**, if the values on the fixed field are not all divisible by `q`. -/
theorem exists_inert (hH : TwoGen q H) (hq : W.valuation (q : M) = 1)
    (hW : ∀ h ∈ H, Stab W h) {x : M} (hx0 : x ≠ 0) (hx : Fixed H x)
    (hxv : ∀ y, Fixed H y → W.valuation x ≠ W.valuation y ^ q) :
    ∃ ρ ∈ H, ρ ≠ 1 ∧ Inert W ρ := by
  have hqp := (Fact.out : q.Prime)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq x hqp.pos
  have hα0 : α ≠ 0 := by rintro rfl; exact hx0 (by rw [← hα, zero_pow hqp.ne_zero])
  have hαH : ¬ Fixed H α := fun h => hxv α h (by rw [← hα, map_pow])
  obtain ⟨h₁, hh₁, hh₁α⟩ : ∃ h ∈ H, h α ≠ α := by
    by_contra! h; exact hαH h
  obtain ⟨hprim, hpow, hc⟩ := hH.isCyc_stabilizer hα0 (by rwa [hα]) hh₁ hh₁α
  set c := h₁ α / α with hcdef
  set H₁ := H ⊓ MulAction.stabilizer Gal(M/K) α
  have hH₁c : IsClosed (H₁ : Set Gal(M/K)) := hH.isClosed.inter (isClosed_stabilizer α)
  have hαF : Fixed H₁ α := fun g hg => hg.2
  have hcF : Fixed H c := hH.fixed_root hprim.pow_eq_one
  have hc0 : c ≠ 0 := hprim.ne_zero hqp.ne_zero
  have hc1 : W.valuation c = 1 := by
    have : W.valuation c ^ q = 1 := by rw [← map_pow, hprim.pow_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hqp.ne_zero).mp this
  have hh₁α' : h₁ α = c * α := by simpa using hpow 1
  -- `h₁` acts trivially on the residues of the elements fixed by `H₁`
  have hres : ∀ z, Fixed H₁ z → z ∈ W → W.valuation (h₁ z - z) < 1 := by
    intro z hz hzW
    let e : ℕ → M := fun j => ∑ i ∈ Finset.range q, (c⁻¹ ^ j) ^ i * (h₁ ^ i) z
    have heF : ∀ j, Fixed H₁ (e j) := fun j => Fixed.sum _ _ fun i _ =>
      (((hcF.mono hc.le).inv.pow j).pow i).mul (hc.fixed_pow_apply hz i)
    have he : ∀ j, h₁ (e j) = c ^ j * e j := by
      intro j
      have h2 := Finset.sum_range_succ (fun i => (c⁻¹ ^ j) ^ i * (h₁ ^ i) z) q
      have h3 : (c⁻¹ ^ j) ^ q = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow, hprim.pow_eq_one, inv_one, one_pow]
      rw [Finset.sum_range_succ', hc.pow_apply hz, h3, pow_zero, pow_zero,
        AlgEquiv.one_apply] at h2
      simp only [e]
      conv_rhs => rw [← add_right_cancel h2]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_pow, map_inv₀, hcF h₁ hh₁, pow_succ' h₁, AlgEquiv.mul_apply,
        pow_succ (c⁻¹ ^ j) i, inv_pow]
      have := pow_ne_zero j hc0
      field_simp
    have heW : ∀ j, e j ∈ W := fun j => sum_mem fun i _ => by
      refine mul_mem (pow_mem (pow_mem (IsUnitIn.mem (IsUnitIn.inv hc1)) j) i) ?_
      exact ((hW _ (H.pow_mem hh₁ i)) z).mpr hzW
    have hej : ∀ j ∈ Finset.range q, W.valuation (h₁ (e j) - e j) < 1 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [he, pow_zero, one_mul, sub_self, map_zero]; exact zero_lt_one
      have hjq : ¬ q ∣ j := fun h => absurd (Nat.le_of_dvd hj0 h)
        (not_le.mpr (Finset.mem_range.mp hj))
      have h2 : W.valuation (e j) < 1 := by
        refine lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr (heW j)) fun h1 => ?_
        have hbF : Fixed H (e j / α ^ j) := by
          refine hc.fixed ((heF j).div (hαF.pow j)) ?_
          rw [map_div₀, map_pow, he, hh₁α', mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hc0)]
        obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr
          ((hqp.coprime_iff_not_dvd).mpr hjq) : IsCoprime (q : ℤ) (j : ℤ))
        have hvα0 : W.valuation α ≠ 0 := (map_ne_zero _).mpr hα0
        -- the value of `α` is the value of an element fixed by `H`
        have h3 : W.valuation α = W.valuation (x ^ u * (e j / α ^ j)⁻¹ ^ v) := by
          rw [map_mul, map_zpow₀, map_zpow₀, map_inv₀, map_div₀, h1, one_div, inv_inv, map_pow,
            ← hα, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
            ← zpow_add₀ hvα0, mul_comm (q : ℤ), mul_comm (j : ℤ), huv, zpow_one]
        refine hxv _ ((hx.zpow u).mul (hbF.inv.zpow v)) ?_
        rw [← h3, ← hα, map_pow]
      exact W.valuation.map_sub_lt (((hW h₁ hh₁).lt_one_iff _).mpr h2) h2
    -- `q z` is the sum of the components
    have hqz : (q : M) * z = ∑ j ∈ Finset.range q, e j := by
      simp only [e]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hqp.pos),
        Finset.sum_eq_zero (s := (Finset.range q).erase 0) fun i hi => ?_]
      · simp
      · rw [Finset.mem_erase, Finset.mem_range] at hi
        rw [← Finset.sum_mul]
        have h2 : ∑ j ∈ Finset.range q, (c⁻¹ ^ j) ^ i = ∑ j ∈ Finset.range q, (c⁻¹ ^ i) ^ j :=
          Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h2]
        have h3 := mul_geom_sum (c⁻¹ ^ i) q
        rw [← pow_mul, mul_comm i, pow_mul, hprim.inv.pow_eq_one, one_pow, sub_self] at h3
        rw [(mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr fun h =>
          hi.1 (Nat.eq_zero_of_dvd_of_lt ((hprim.inv.pow_eq_one_iff_dvd i).mp h) hi.2)), zero_mul]
    have h2 : W.valuation ((q : M) * (h₁ z - z)) < 1 := by
      have h3 : (q : M) * (h₁ z - z) = ∑ j ∈ Finset.range q, (h₁ (e j) - e j) := by
        rw [Finset.sum_sub_distrib, ← map_sum, ← hqz, map_mul, map_natCast]; ring
      rw [h3]
      exact W.valuation.map_sum_lt one_ne_zero hej
    rwa [map_mul, hq, one_mul] at h2
  -- the action of `H₁` on `W`
  have : CompactSpace H₁ := isCompact_iff_compactSpace.mp hH₁c.isCompact
  let act : MulSemiringAction H₁ W :=
    { smul := fun g w => ⟨(g : Gal(M/K)) w, (hW g (hc.le g.2) w).mpr w.2⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun g => Subtype.ext (map_zero (g : Gal(M/K)))
      smul_add := fun g _ _ => Subtype.ext (map_add (g : Gal(M/K)) _ _)
      smul_one := fun g => Subtype.ext (map_one (g : Gal(M/K)))
      smul_mul := fun g _ _ => Subtype.ext (map_mul (g : Gal(M/K)) _ _) }
  have hact : ∀ (g : H₁) (w : W), ((g • w : W) : M) = (g : Gal(M/K)) w := fun _ _ => rfl
  let A : Subring W :=
    { carrier := {w | Fixed H₁ (w : M)}
      mul_mem' := Fixed.mul
      one_mem' := Fixed.one
      add_mem' := Fixed.add
      zero_mem' := fun g _ => map_zero g
      neg_mem' := fun {w} hw g hg => by
        change g (-(w : M)) = -(w : M)
        rw [map_neg, hw g hg] }
  have hA : ∀ a : A, Fixed H₁ ((a : W) : M) := fun a => a.2
  have : SMulCommClass H₁ A W := ⟨fun g a w => Subtype.ext <| by
    change (g : Gal(M/K)) (((a : W) : M) * w) = ((a : W) : M) * (g : Gal(M/K)) w
    rw [map_mul, hA a g g.2]⟩
  have : Algebra.IsInvariant A W H₁ := ⟨fun w hw =>
    ⟨⟨w, fun g hg => congrArg Subtype.val (hw ⟨g, hg⟩)⟩, rfl⟩⟩
  let : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  have : ContinuousSMul H₁ W := ⟨continuous_prod_of_discrete_right.mpr fun w =>
    ((IsLocallyConstant.desc (fun g : Gal(M/K) => g (w : M)) id
      (ValuationConjugate.isLocallyConstant_apply (w : M)) Function.injective_id).comp_continuous
        continuous_subtype_val |> fun h => (IsLocallyConstant.desc (fun g : H₁ => g • w)
          Subtype.val h Subtype.val_injective)).continuous⟩
  -- `h₁` gives an automorphism of the residue field of `W`
  let Q := IsLocalRing.maximalIdeal W
  let P := Q.under A
  have hQ : ∀ w : W, w ∈ Q ↔ W.valuation (w : M) < 1 := fun w => by
    rw [ValuationSubring.valuation_lt_one_iff]
  let f : W ≃+* W :=
    { toFun := fun w => ⟨h₁ w, (hW h₁ hh₁ w).mpr w.2⟩
      invFun := fun w => ⟨h₁⁻¹ w, (hW _ (H.inv_mem hh₁) w).mpr w.2⟩
      left_inv := fun w => Subtype.ext (by
        change h₁⁻¹ (h₁ (w : M)) = w
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      right_inv := fun w => Subtype.ext (by
        change h₁ (h₁⁻¹ (w : M)) = w
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      map_mul' := fun _ _ => Subtype.ext (map_mul h₁ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add h₁ _ _) }
  have hfQ : Q = Q.map (f : W →+* W) := by
    refine Ideal.ext fun w => ?_
    change w ∈ Q ↔ w ∈ Q.map f
    rw [← Ideal.comap_symm, Ideal.mem_comap, hQ, hQ]
    exact ((hW _ (H.inv_mem hh₁)).lt_one_iff _).symm
  let σ : (W ⧸ Q) ≃ₐ[A ⧸ P] (W ⧸ Q) :=
    { Ideal.quotientEquiv Q Q f hfQ with
      commutes' := by
        rintro ⟨a⟩
        change Ideal.Quotient.mk Q (f (a : W)) = Ideal.Quotient.mk Q (a : W)
        rw [Ideal.Quotient.eq, hQ]
        exact hres _ (hA a) (a : W).2 }
  obtain ⟨n, hn⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H₁) P Q σ
  have hn' : ∀ w : W, W.valuation (((n : H₁) : Gal(M/K)) (w : M) - h₁ w) < 1 := by
    intro w
    have h2 := congrArg (fun g => g (Ideal.Quotient.mk Q w)) hn
    have h3 : Ideal.Quotient.mk Q ((n : H₁) • w) = Ideal.Quotient.mk Q (f w) := h2
    rw [Ideal.Quotient.eq, hQ] at h3
    exact h3
  set m : Gal(M/K) := ((n : H₁) : Gal(M/K))
  have hm : m ∈ H₁ := (n : H₁).2
  refine ⟨m⁻¹ * h₁, H.mul_mem (H.inv_mem (hc.le hm)) hh₁, fun h => ?_, fun w hw => ?_⟩
  · have h2 : m = h₁ := inv_mul_eq_one.mp h
    exact hc.notMem (h2 ▸ hm)
  · rw [← (hW m (hc.le hm)).lt_one_iff, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left,
      Valuation.map_sub_swap]
    exact hn' ⟨w, hw⟩

/-- **The base step.** -/
theorem exists_stab_inert (hH : TwoGen q H) (hneg : ∃ e : M, Fixed H e ∧ e ^ q = -1) :
    ∃ W : ValuationSubring M, W.valuation (q : M) = 1 ∧ (∀ h ∈ H, Stab W h) ∧
      ∃ ρ ∈ H, ρ ≠ 1 ∧ Inert W ρ := by
  obtain ⟨W, hq, h1, x, hx0, hx, hxv⟩ := hH.exists_valuationSubring_top hneg
  have hW : ∀ h ∈ H, Stab W h := fun h hh => hH.stab h1 hh
  exact ⟨W, hq, hW, hH.exists_inert hq hW hx0 hx hxv⟩

end TwoGen

end SectionConjecture.Standard.TwoGeneratorKummer
