import SectionConjecture.Phase2.HorizontalValues
import SectionConjecture.Phase2.CyclicCoverTorsion
import SectionConjecture.Phase2.NodeAnnulusPatching
import SectionConjecture.Phase2.NodeDensity
import SectionConjecture.Phase2.PrincipalUnitRoot
import SectionConjecture.Phase2.RootOfSplit
import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Standard.GaussValuation

/-!
# Arbitrary roots on a collar of the line

§5 of *The p-adic section conjecture* (6 October 2026), Proposition
`prop:arbitrary-roots`: a cover of the line with ramification indices dividing `ℓ`,
on which the coordinate has an analytic `m`-th root over an annulus. Functions regular
over the punctured line approximate this root uniformly on each closed collar inside
the annulus.
-/

namespace SectionConjecture.Phase2

section Collar

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The elements of `L` regular over the punctured line `t ≠ 0, ∞`: they are integral
at every horizontal valuation at which `t` is a unit. For intermediate fields over `K₀`
this is `collarRing`. -/
def puncturedRing (L : Subfield (Ω F)) (t : K₀) : Subring (Ω F) where
  carrier := {x | x ∈ L ∧ ∀ (P : Place k F) (V : ValuationSubring (Ω F)),
    LiesOver k F V P → V.valuation (t : Ω F) = 1 → x ∈ V}
  zero_mem' := ⟨L.zero_mem, fun _ V _ _ ↦ V.zero_mem⟩
  one_mem' := ⟨L.one_mem, fun _ V _ _ ↦ V.one_mem⟩
  add_mem' hx hy := ⟨L.add_mem hx.1 hy.1, fun P V h h' ↦
    V.add_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩
  neg_mem' hx := ⟨L.neg_mem hx.1, fun P V h h' ↦ V.neg_mem _ (hx.2 P V h h')⟩
  mul_mem' hx hy := ⟨L.mul_mem hx.1 hy.1, fun P V h h' ↦
    V.mul_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩

/-- An analytic `m`-th root of `t` on the inverse image of the closed annulus
`|p|^b ≤ |t| ≤ |p|^a` in the cover with function field `L`, as in §5,
`prop:arbitrary-roots`. As in `HasNodeData`, the algebra of the inverse image is
represented by a normed ring `A` in which the functions regular over the punctured line
are dense, and evaluation at each rank-one point of the annulus is continuous at zero. -/
def HasAnnulusRoot (p : ℕ) (W : ValuationSubring (Ω F)) (L : Subfield (Ω F)) (t : K₀)
    (m a b : ℕ) : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (f : puncturedRing L t →+* A),
    DenseRange f ∧ ‖(p : A)‖ < 1 ∧
      (∃ (s : puncturedRing L t) (z : A), (s : Ω F) = t ∧ z ^ m = f s) ∧
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
        V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : puncturedRing L t, ‖f x‖ < ε → (x : Ω F) ∈ V

/-- The coordinate `t` factors as an `m`-th power times a principal unit `1 + h` with
`|h| < p^{-D}` on the inverse image of the closed annulus `|p|^b ≤ |t| ≤ |p|^a` in the cover
with function field `L`. This is the factorization in the proof of §5,
`prop:arbitrary-roots`: a slope-one character `u = c' t (1 + h)` with a root from
`lem:division-roots`, and an `m`-th root of the constant `c'`. As in `HasAnnulusRoot`, the
algebra of the inverse image is represented by a Banach algebra `A` over `ℚ_[p]` in which the
functions regular over the punctured line are dense. -/
def HasAnnulusFactorization (p : ℕ) [Fact p.Prime] (W : ValuationSubring (Ω F))
    (L : Subfield (Ω F)) (t : K₀) (m D a b : ℕ) : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : NormOneClass A) (_ : NormedAlgebra ℚ_[p] A)
    (_ : CompleteSpace A) (f : puncturedRing L t →+* A),
    DenseRange f ∧
      (∃ (s : puncturedRing L t) (d h : A), (s : Ω F) = t ∧ ‖h‖ < ((p : ℝ) ^ D)⁻¹ ∧
        f s = d ^ m * (1 + h)) ∧
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
        V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : puncturedRing L t, ‖f x‖ < ε → (x : Ω F) ∈ V

/-- The principal unit in a factorization has an `m`-th root when `D > v_p(m) + 1/(p-1)`
(§5, proof of `prop:arbitrary-roots`, the root `exp(m⁻¹ log(1 + h))`), so the coordinate has
an analytic `m`-th root. -/
theorem HasAnnulusFactorization.hasAnnulusRoot {p : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {L : Subfield (Ω F)} {t : K₀} {m D a b : ℕ} (hm : 0 < m)
    (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (h : HasAnnulusFactorization p W L t m D a b) : HasAnnulusRoot p W L t m a b := by
  obtain ⟨A, _, _, _, _, f, hf, ⟨s, d, h, hs, hh, hfs⟩, hcont⟩ := h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := by positivity
  have hroot : ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) < 1 :=
    calc ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1))
        ≤ ‖h‖ * (p : ℝ) ^ D := by
          rw [← Real.rpow_natCast]
          gcongr
          exact hp1.le
      _ < ((p : ℝ) ^ D)⁻¹ * (p : ℝ) ^ D := mul_lt_mul_of_pos_right hh hpD
      _ = 1 := inv_mul_cancel₀ hpD.ne'
  obtain ⟨z, hz⟩ := exists_pow_eq_one_add hm hroot
  refine ⟨A, inferInstance, f, hf, ?_, ⟨s, d * z, hs, by rw [mul_pow, hz, hfs]⟩, hcont⟩
  rw [← map_natCast (algebraMap ℚ_[p] A) p, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ hp1

/-- Regular functions `d, d'` over the punctured line with `d * d'` and `s * d' ^ m` within
`|p|^D` of `1` on the closed collar give the factorization of `HasAnnulusFactorization` in every
completion `A` in the collar norm: `f d` is a unit of `A`, and `f s * (f d)⁻¹ ^ m` is within
`p^{-D}` of `1`. The bounds pass to `A` through the closures of the collar-integral functions
and of those within `|p|^D` of `0`. -/
theorem exists_pow_mul_one_add_of_approximants {p : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {L : Subfield (Ω F)} {t : K₀} {m D a b : ℕ} (hD : 0 < D)
    {s d d' : puncturedRing L t}
    (hd : ∀ V ∈ collarValuations p W t a b,
      V.valuation ((d : Ω F) * d' - 1) ≤ V.valuation (p : Ω F) ^ D)
    (hs : ∀ V ∈ collarValuations p W t a b,
      V.valuation ((s : Ω F) * (d' : Ω F) ^ m - 1) ≤ V.valuation (p : Ω F) ^ D)
    (N : RingNorm (puncturedRing L t))
    (hN : ∀ (x : puncturedRing L t) (n : ℤ), N x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W t a b,
        V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    {A : Type} [NormedCommRing A] [CompleteSpace A] (f : puncturedRing L t →+* A)
    (hn : ∀ x, ‖f x‖ = N x) :
    ∃ e h : A, ‖h‖ ≤ ((p : ℝ) ^ D)⁻¹ ∧ f s = e ^ m * (1 + h) := by
  set S := collarValuations p W t a b
  let R₀ : Subring (puncturedRing L t) :=
    { carrier := {x | ∀ V ∈ S, V.valuation (x : Ω F) ≤ 1}
      mul_mem' := fun hx hy V hV ↦ by
        simpa using mul_le_one' (hx V hV) (hy V hV)
      one_mem' := fun V _ ↦ by simp
      add_mem' := fun hx hy V hV ↦ by
        simpa using V.valuation.map_add_le (hx V hV) (hy V hV)
      zero_mem' := fun V _ ↦ by simp
      neg_mem' := fun hx V hV ↦ by simpa using hx V hV }
  let I₀ : AddSubgroup (puncturedRing L t) :=
    { carrier := {x | ∀ V ∈ S, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ D}
      add_mem' := fun hx hy V hV ↦ by
        simpa using V.valuation.map_add_le (hx V hV) (hy V hV)
      zero_mem' := fun V _ ↦ by simp
      neg_mem' := fun hx V hV ↦ by simpa using hx V hV }
  have hpV (V : ValuationSubring (Ω F)) : V.valuation (p : Ω F) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (natCast_mem V.toSubring p)
  have hI₀R₀ {x} (hx : x ∈ I₀) : x ∈ R₀ := fun V hV ↦ (hx V hV).trans (pow_le_one₀ zero_le (hpV V))
  have hR₀I₀ {x y} (hx : x ∈ R₀) (hy : y ∈ I₀) : x * y ∈ I₀ := fun V hV ↦ by
    simpa using mul_le_mul' (hx V hV) (hy V hV)
  have hnorm {x} (hx : x ∈ I₀) : ‖f x‖ ≤ ((p : ℝ) ^ D)⁻¹ := by
    rw [hn, ← zpow_natCast, ← zpow_neg]
    exact (hN x _).mpr fun V hV ↦ by simpa using hx V hV
  let B := (R₀.map f).topologicalClosure
  let I := (I₀.map f.toAddMonoidHom).topologicalClosure
  have hB {x} (hx : x ∈ R₀) : f x ∈ B := Subring.le_topologicalClosure _ ⟨x, hx, rfl⟩
  have hI {x} (hx : x ∈ I₀) : f x ∈ I := AddSubgroup.le_topologicalClosure _ ⟨x, hx, rfl⟩
  have hBI {x y} (hx : x ∈ B) (hy : y ∈ I) : x * y ∈ I := by
    refine map_mem_closure₂ continuous_mul hx hy ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hR₀I₀ hx hy, map_mul f x y⟩
  have hIn {x} (hx : x ∈ I) : ‖x‖ ≤ ((p : ℝ) ^ D)⁻¹ := by
    have : (I : Set A) ⊆ Metric.closedBall 0 ((p : ℝ) ^ D)⁻¹ := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      rintro _ ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hnorm hx)
    exact mem_closedBall_zero_iff.mp (this hx)
  have hdI : d * d' - 1 ∈ I₀ := fun V hV ↦ by simpa using hd V hV
  have hsI : s * d' ^ m - 1 ∈ I₀ := fun V hV ↦ by simpa using hs V hV
  set η := f (d * d' - 1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hη : ‖-η‖ < 1 := by
    rw [norm_neg]
    exact (hnorm hdI).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 hD.ne'))
  set u := ∑' i, (-η) ^ i
  have hu1 : u * (1 + η) = 1 := by simpa using geom_series_mul_neg (-η) hη
  have huB : u ∈ B := by
    refine (Subring.isClosed_topologicalClosure _).mem_of_tendsto
      (summable_geometric_of_norm_lt_one hη).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun n ↦ B.sum_mem fun i _ ↦ B.pow_mem ?_ i)
    exact B.neg_mem (hB (hI₀R₀ hdI))
  have hu1I : u - 1 ∈ I := by
    have : u - 1 = u * -η := by linear_combination hu1
    rw [this]
    exact hBI huB (I.neg_mem (hI hdI))
  have hupow (n : ℕ) : u ^ n - 1 ∈ I := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : u ^ (n + 1) - 1 = u ^ n * (u - 1) + (u ^ n - 1) := by ring
      rw [this]
      exact I.add_mem (hBI (B.pow_mem huB n) hu1I) ih
  have hfd : f d * f d' = 1 + η := by simp [η]
  refine ⟨f d, f s * (f d' * u) ^ m - 1, hIn ?_, ?_⟩
  · have : f s * (f d' * u) ^ m - 1 = u ^ m * f (s * d' ^ m - 1) + (u ^ m - 1) := by
      simp only [map_sub, map_mul, map_pow, map_one]
      ring
    rw [this]
    exact I.add_mem (hBI (B.pow_mem huB m) (hI hsI)) (hupow m)
  · calc f s = f s * (f d * f d' * u) ^ m := by rw [hfd, mul_comm (1 + η), hu1, one_pow, mul_one]
      _ = f d ^ m * (1 + (f s * (f d' * u) ^ m - 1)) := by ring

private theorem isUnit_prime_puncturedRing [CharZero k] (L : Subfield (Ω F))
    (t : K₀) (p : ℕ) [Fact p.Prime] :
    IsUnit (p : puncturedRing L t) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hi : (p : Ω F)⁻¹ ∈ puncturedRing L t := by
    refine ⟨inv_mem (natCast_mem L p), fun P V hV _ ↦ ?_⟩
    simpa using coe_mem_of_liesOver hV ((p : Kbar k F)⁻¹)
  exact ⟨⟨p, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hp),
    Subtype.ext (inv_mul_cancel₀ hp)⟩, rfl⟩

/-- Approximate the analytic root uniformly on the closed collar by functions regular
over the punctured line, as in `HasCollarRoot`. -/
theorem HasAnnulusRoot.exists_collarBounds [CharZero k] {p m a b : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {L : Subfield (Ω F)} {t : K₀}
    (h : HasAnnulusRoot p W L t m a b) :
    ∃ q : ℕ → Ω F, (∀ n, q n ∈ L) ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        V.valuation (t : Ω F) = 1 → ∀ n, q n ∈ V) ∧ CollarBounds p W t m a b q := by
  obtain ⟨A, _, f, hf, hpA, ⟨s, z, hs, hz⟩, hcont⟩ := h
  obtain ⟨c, hc⟩ := isUnit_prime_puncturedRing L t p
  obtain ⟨q, hq⟩ := exists_collarBounds_of_continuousAt (puncturedRing L t).subtype f hf c hc
    (by rwa [hc, map_natCast]) hcont hs hz
  exact ⟨fun n ↦ q n, fun n ↦ (q n).property.1, fun P V hV ht n ↦ (q n).property.2 P V hV ht,
    hq⟩

end Collar

section LineIndex

open _root_.ValuationSubring IsLocalRing
open scoped Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {K : IntermediateField (Kbar k F) (Ω F)}

/-- On a radical of an element of a field containing the algebraic constants,
the action of an automorphism over that field is multiplication by a constant. -/
private theorem radical_action (σ : Gal(Ω F / K)) {u : Ω F} (hu : u ≠ 0)
    {d : ℕ} (hd : 0 < d) (hpow : u ^ d ∈ K) :
    σ u / u ∈ Kbar k F ∧ ∀ n : ℕ, (σ ^ n) u = (σ u / u) ^ n * u := by
  have hc : σ u / u ∈ Kbar k F := by
    apply mem_algebraicClosure_iff.mpr
    have h : (σ u / u) ^ d = 1 := by
      have hσ : σ (u ^ d) = u ^ d := σ.commutes ⟨_, hpow⟩
      rw [div_pow, ← map_pow, hσ, div_self (pow_ne_zero _ hu)]
    exact (IsIntegral.of_pow hd (by rw [h]; exact isIntegral_one)).isAlgebraic
  have hσ : σ (σ u / u) = σ u / u :=
    σ.commutes ⟨_, K.algebraMap_mem ⟨_, hc⟩⟩
  refine ⟨hc, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσ,
      pow_succ, mul_assoc, div_mul_cancel₀ _ hu]

variable [CharZero k]

/-- At a horizontal place, a decomposition element fixing `x` fixes a radical `u`
of the same value. The residue of `x/u` is a constant, and reduction is injective
on the constants, including the ratio of the two conjugates of `u`. -/
private theorem fixed_radical_of_same_value (hF : IsCurveFunctionField k F)
    {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P)
    (σ : Gal(Ω F / K)) (hst : σ • V = V) {x u : Ω F}
    (hx : x ≠ 0) (hxσ : σ x = x) (hv : V.valuation x = V.valuation u)
    (hc : σ u / u ∈ Kbar k F) : σ u = u := by
  have hu : u ≠ 0 := fun h ↦ hx ((map_eq_zero V.valuation).mp (hv.trans (by rw [h, map_zero])))
  let τ : decompositionSubgroup K V := ⟨σ, MulAction.mem_stabilizer_iff.mpr hst⟩
  have hres (a : V) : residue V (τ • a) = residue V a := by
    obtain ⟨c, hcV, ha⟩ := exists_residue_eq_of_liesOver_curve hF hV a
    have hfix : τ • (⟨c, hcV⟩ : V) = ⟨c, hcV⟩ := by
      apply Subtype.ext
      exact σ.commutes ⟨_, K.algebraMap_mem c⟩
    rw [ResidueField.residue_smul, ha, ← ResidueField.residue_smul, hfix]
  have hz : V.valuation (x / u) = 1 := by
    rw [map_div₀, hv, div_self ((map_ne_zero V.valuation).mpr hu)]
  let z : V := ⟨x / u, (V.valuation_le_one_iff _).mp hz.le⟩
  have hzne : residue V z ≠ 0 := (((V.valuation_eq_one_iff z).mpr hz).map (residue V)).ne_zero
  let c : Kbar k F := ⟨_, hc⟩
  let i : Kbar k F →+* V :=
    (Kbar k F).val.toRingHom.codRestrict V.toSubring (coe_mem_of_liesOver hV)
  have hmul : (τ • z) * i c = z := by
    apply Subtype.ext
    change σ (x / u) * (σ u / u) = x / u
    rw [map_div₀, hxσ, div_mul_div_cancel₀ ((map_ne_zero σ).mpr hu)]
  have he := congrArg (residue V) hmul
  rw [map_mul, hres] at he
  have he' : c = 1 := ((residue V).comp i).injective (by
    rw [map_one]
    exact mul_left_cancel₀ hzne (he.trans (mul_one _).symm))
  exact (div_eq_one_iff_eq hu).mp (congrArg Subtype.val he')

/-- **Horizontal indices in the cyclic cover and an étale extension**, §5 of
*The p-adic section conjecture*, proof of `prop:arbitrary-roots`. If the horizontal
decomposition elements fixing the radical `z` fix `x`, the `ℓ`-th power of its value is
a base value. Replace `x` by a radical `u` of the same value. Then `σ ^ ℓ` fixes `u`, so
`σ` fixes `u ^ ℓ`, and decomposition density on the line gives the desired element. -/
theorem horizontal_index_of_cyclic_etale (hF : IsCurveFunctionField k F)
    [Algebra.IsAlgebraic K (Ω F)] {P : Place k F} {V : ValuationSubring (Ω F)}
    (hV : LiesOver k F V P) {ℓ : ℕ} (hℓ : 0 < ℓ) {z x : Ω F} (hz : z ^ ℓ ∈ K)
    (hfix : ∀ σ : Gal(Ω F / K), σ • V = V → σ z = z → σ x = x) :
    ∃ a : K, V.valuation x ^ ℓ = V.valuation (a : Ω F) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp [zero_pow hℓ.ne']⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (Kbar k F) K).injective
  have : Module.IsTorsionFree K (Ω F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap K (Ω F)).injective
  have : IsAlgClosure K (Ω F) := ⟨inferInstance, inferInstance⟩
  have hr := isCoatom_of_liesOver hF hV
  have hn : ∃ a : K, algebraMap K (Ω F) a ∉ V := by
    by_contra! h
    let j := (algebraMap K (Ω F)).codRestrict V.toSubring h
    exact hr.1 (top_unique fun y _ ↦ LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral (R := K) y)))
  obtain ⟨q, hq, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hq' := (Polynomial.map_ne_zero_iff (algebraMap K (Ω F)).injective).mpr hq
  have hqx' : (q.map (algebraMap K (Ω F))).eval x = 0 := by
    rwa [Polynomial.eval_map_algebraMap]
  obtain ⟨i, j, hij, -, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow V.valuation hq' hx hqx'
  simp only [Polynomial.coeff_map] at hj hv
  have hd := Nat.sub_pos_of_lt hij
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (Ω F) (q.coeff i / q.coeff j)) hd
  have huK : u ^ (j - i) ∈ K := by rw [hu]; exact (q.coeff i / q.coeff j).property
  have hxu : V.valuation x = V.valuation u := by
    apply (pow_left_inj₀ zero_le zero_le hd.ne').mp
    rw [← map_pow V.valuation u, hu, map_div₀, map_div₀, hv,
      mul_div_cancel_left₀ _ ((map_ne_zero V.valuation).mpr hj)]
  have hu0 : u ≠ 0 := fun h ↦ hx ((map_eq_zero V.valuation).mp (hxu.trans (by rw [h, map_zero])))
  have hσz (σ : Gal(Ω F / K)) : (σ ^ ℓ) z = z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [map_zero]
    have hσ : σ (z ^ ℓ) = z ^ ℓ := σ.commutes ⟨_, hz⟩
    rw [(radical_action σ hz0 hℓ hz).2, div_pow, ← map_pow, hσ,
      div_self (pow_ne_zero _ hz0), one_mul]
  let := Valued.mk' V.valuation
  have hcl : u ^ ℓ ∈ closure (Set.range (algebraMap K (Ω F))) := by
    apply mem_closure_of_decomposition_fixed V hr hn
    intro σ hσ
    have hs : (σ ^ ℓ) • V = V :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.mpr hσ) ℓ)
    have hg := fixed_radical_of_same_value hF hV (σ ^ ℓ) hs hx (hfix _ hs (hσz σ)) hxu
      (radical_action (σ ^ ℓ) hu0 hd huK).1
    rw [(radical_action σ hu0 hd huK).2, mul_eq_right₀ hu0, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ hu0)] at hg
    rw [map_pow, hg]
  let v := V.valuation
  let B : Set (Ω F) := {y | v.restrict (y - u ^ ℓ) < v.restrict (u ^ ℓ)}
  have hB : IsOpen B :=
    (Valued.isOpen_ball (Ω F) (v.restrict (u ^ ℓ))).preimage (continuous_id.sub continuous_const)
  have hxB : u ^ ℓ ∈ B := by
    change v.restrict (u ^ ℓ - u ^ ℓ) < v.restrict (u ^ ℓ)
    rw [v.restrict_lt_iff, sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr (pow_ne_zero _ hu0)
  obtain ⟨_, hy, y, rfl⟩ := (mem_closure_iff.mp hcl) B hB hxB
  rw [hxu, ← map_pow]
  exact ⟨y, (v.map_eq_of_sub_lt (v.restrict_lt_iff.mp hy)).symm⟩

end LineIndex

section Periods

/-- Choose `m`-th roots of the character values on periods compatibly with
changes of lift, as in §5, `lem:division-roots`. Torsion freeness gives a unique
correction to the chosen representative of each class modulo `m`-th powers. -/
theorem exists_equivariant_period_root {Λ C : Type} [CommGroup Λ] [Field C] [IsAlgClosed C]
    {m : ℕ} (hm : 0 < m) (hinj : Function.Injective (fun x : Λ ↦ x ^ m))
    (χ : Λ →* Cˣ) :
    ∃ d : Λ → Cˣ, (∀ x, d x ^ m = χ x) ∧ ∀ x ρ, d (ρ ^ m * x) = χ ρ * d x := by
  classical
  let s : Setoid Λ := {
    r := fun x y ↦ ∃ ρ, x = ρ ^ m * y
    iseqv := {
      refl := fun x ↦ ⟨1, by simp⟩
      symm := by
        rintro x y ⟨ρ, rfl⟩
        exact ⟨ρ⁻¹, by rw [inv_pow, inv_mul_cancel_left]⟩
      trans := by
        rintro x y z ⟨ρ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨ρ * τ, by rw [mul_pow, mul_assoc]⟩ } }
  let rep (x : Λ) := (Quotient.mk s x).out
  have hex (x : Λ) : ∃ ρ, x = ρ ^ m * rep x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
  choose r hr using hex
  have hroot (x : Λ) : ∃ u : Cˣ, u ^ m = χ x := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ x : C) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (χ x).ne_zero (hz.symm.trans (zero_pow hm.ne'))
    exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩
  choose u hu using hroot
  refine ⟨fun x ↦ χ (r x) * u (rep x), fun x ↦ ?_, fun x ρ ↦ ?_⟩
  · rw [mul_pow, hu, ← map_pow, ← map_mul, ← hr]
  · have he : rep (ρ ^ m * x) = rep x :=
      congrArg Quotient.out (Quotient.sound (s := s) ⟨ρ, rfl⟩)
    have hr' : r (ρ ^ m * x) = ρ * r x := by
      apply hinj
      dsimp only
      apply mul_right_cancel (b := rep x)
      rw [← he, ← hr, mul_pow, he, mul_assoc, ← hr]
    dsimp only
    rw [he, hr', map_mul, mul_assoc]

/-- The local lift data of §5, `lem:division-roots`, for a character value `u`.
The charts `B i` cover the analytic space with function algebra `A`. The pairs in `R i j`
evaluate at common points of two charts, and compatible functions glue uniquely.
On each chart a lift has character value `w i` with period defect `l i`. On overlaps
the two lifts differ by a period `ρ`, hence their defects differ by `ρ ^ m`. -/
def HasDivisionCharts {A : Type} [CommRing A] (m : ℕ) (u : A) : Prop :=
  ∃ (C : Type) (_ : Field C) (_ : IsAlgClosed C) (Λ : Type) (_ : CommGroup Λ) (χ : Λ →* Cˣ)
    (ι : Type) (B : ι → Type) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, Algebra C (B i))
    (r : ∀ i, A →+* B i) (R : ∀ i j, Set ((B i →ₐ[C] C) × (B j →ₐ[C] C)))
    (l : ι → Λ) (w : ∀ i, B i),
    Function.Injective (fun x : Λ ↦ x ^ m) ∧
    (∀ v : ∀ i, B i, (∀ i j, ∀ e ∈ R i j, e.1 (v i) = e.2 (v j)) →
      ∃! x : A, ∀ i, r i x = v i) ∧
    (∀ i, w i ^ m = algebraMap C (B i) (χ (l i) : C) * r i u) ∧
    ∀ i j, ∀ e ∈ R i j, ∃ ρ : Λ, l i = ρ ^ m * l j ∧ e.1 (w i) = (χ ρ : C) * e.2 (w j)

/-- **Roots after division**, §5 of *The p-adic section conjecture*, `lem:division-roots`.
Divide each local character value by the chosen root of its period defect. These
functions agree on every overlap, even for orders divisible by the residue characteristic. -/
theorem HasDivisionCharts.exists_root {A : Type} [CommRing A] {m : ℕ} {u : A}
    (h : HasDivisionCharts m u) (hm : 0 < m) : ∃ x : A, x ^ m = u := by
  obtain ⟨C, _, _, Λ, _, χ, ι, B, _, _, r, R, l, w, hinj, hglue, hw, hcompat⟩ := h
  obtain ⟨d, hd, hρ⟩ := exists_equivariant_period_root hm hinj χ
  let v (i : ι) := algebraMap C (B i) ((d (l i) : C)⁻¹) * w i
  have hv (i j : ι) (e) (he : e ∈ R i j) : e.1 (v i) = e.2 (v j) := by
    obtain ⟨ρ, hl, hwe⟩ := hcompat i j e he
    simp only [v, map_mul, AlgHom.commutes, hl, hρ, Units.val_mul, hwe]
    change ((χ ρ : C) * d (l j))⁻¹ * ((χ ρ : C) * e.2 (w j)) =
      (d (l j) : C)⁻¹ * e.2 (w j)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (χ ρ).ne_zero]
  obtain ⟨x, hx, -⟩ := hglue v hv
  obtain ⟨y, -, hy⟩ := hglue (fun i ↦ v i ^ m) fun i j e he ↦ by
    rw [map_pow, map_pow, hv i j e he]
  refine ⟨x, (hy (x ^ m) (fun i ↦ by rw [map_pow, hx])).trans (hy u ?_).symm⟩
  intro i
  have hdi : (d (l i) : C) ^ m = χ (l i) := congrArg Units.val (hd (l i))
  simp only [v, mul_pow, ← map_pow, inv_pow, hdi, hw]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (χ (l i)).ne_zero, map_one, one_mul]

/-- An `m`-th power has the local lift data of `lem:division-roots`, §5 of *The p-adic section
conjecture* (6 October 2026): one chart, and the trivial period lattice. With
`HasDivisionCharts.exists_root` this says that the local lift data are equivalent to a root,
for algebras over an algebraically closed field. -/
theorem HasDivisionCharts.of_pow {A C : Type} [CommRing A] [Field C] [IsAlgClosed C] {m : ℕ}
    (φ : C →+* A) (x : A) : HasDivisionCharts m (x ^ m) := by
  let : Algebra C A := φ.toAlgebra
  refine ⟨C, inferInstance, inferInstance, Unit, inferInstance, 1, Unit, fun _ ↦ A, inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ RingHom.id A, fun _ _ ↦ ∅, fun _ ↦ 1, fun _ ↦ x,
    fun _ _ _ ↦ rfl, fun v _ ↦ ⟨v (), fun _ ↦ rfl, fun y hy ↦ hy ()⟩, fun _ ↦ by simp,
    fun _ _ _ h ↦ h.elim⟩

end Periods

section Approximation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- Data on the inverse image of one closed subannulus in §5, `prop:arbitrary-roots`.
For the normalized inverse character `u`, the positive and negative Laurent tails of
`t u - 1` are multiples of `t` and `α/t` by analytic functions of norm at most one.
Integrality of these functions is expressed by closure of the regular functions bounded by one. -/
def HasLaurentDivision (p : ℕ) (W : ValuationSubring (Ω F)) {L : Subfield (Ω F)}
    {t : K₀} (m a b : ℕ) (α : Kbar k F) {A : Type} [NormedCommRing A]
    (f : puncturedRing L t →+* A) : Prop :=
  let R₀ := {x : puncturedRing L t | ∀ V ∈ collarValuations p W t a b, (x : Ω F) ∈ V}
  ∃ (s r : puncturedRing L t) (u y z : A),
    (s : Ω F) = t ∧ (r : Ω F) = α / (t : Ω F) ∧ HasDivisionCharts m u ∧
    y ∈ closure (f '' R₀) ∧ z ∈ closure (f '' R₀) ∧ f s * u - 1 = f s * y + f r * z

/-- **The Laurent estimate on a trimmed collar**, §5, `prop:arbitrary-roots`. Approximate the
inverse character root and the bounded quotients of the two tails simultaneously. At each
point the error is small and the two tails are bounded by `|t|` and `|α/t|` respectively. -/
theorem HasLaurentDivision.exists_inverse_approx {p m a b D : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W) {α : Kbar k F}
    (hm : 0 < m) (ha : D < a)
    (hb : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D))
    {L : Subfield (Ω F)} {t : K₀} {A : Type} [NormedCommRing A] {f : puncturedRing L t →+* A}
    (hdense : DenseRange f)
    (hf : ∀ (x : puncturedRing L t) (n : ℤ), ‖f x‖ ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W t a b, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n))
    (h : HasLaurentDivision p W m a b α f) :
    ∃ x : puncturedRing L t, ∀ V ∈ collarValuations p W t a b,
      V.valuation ((t : Ω F) * (x : Ω F) ^ m - 1) ≤ V.valuation (p : Ω F) ^ D := by
  obtain ⟨s, r, u, y, z, hs, hr, hchart, hy, hz, hu⟩ := h
  obtain ⟨w, hw⟩ := hchart.exists_root hm
  let R₀ := {x : puncturedRing L t | ∀ V ∈ collarValuations p W t a b, (x : Ω F) ∈ V}
  let U := {q : A × A × A | ‖f s * q.1 ^ m - 1 - (f s * q.2.1 + f r * q.2.2)‖ <
    (p : ℝ) ^ (-(D : ℤ))}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmem : (w, y, z) ∈ U := by
    change ‖f s * w ^ m - 1 - (f s * y + f r * z)‖ < _
    rw [hw, hu, sub_self, norm_zero]
    exact zpow_pos hpR _
  have hcl : (w, y, z) ∈ closure (Set.range f ×ˢ ((f '' R₀) ×ˢ (f '' R₀))) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hdense w, hy, hz⟩
  obtain ⟨⟨_, _, _⟩, he, ⟨x, rfl⟩, ⟨y', hy', rfl⟩, ⟨z', hz', rfl⟩⟩ :=
    (mem_closure_iff.mp hcl) U hU hmem
  let e := s * x ^ m - 1 - (s * y' + r * z')
  have he' : ‖f e‖ ≤ (p : ℝ) ^ (-(D : ℤ)) := by
    simp only [e, map_sub, map_mul, map_pow, map_one, map_add]
    exact le_of_lt he
  refine ⟨x, fun V hV ↦ ?_⟩
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have hv0 : 0 < V.valuation (p : Ω F) := (Valuation.pos_iff _).mpr hp0
  have hv1 : V.valuation (p : Ω F) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V p)
  have hvt : V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ D :=
    hV.2.2.2.trans (pow_le_pow_right_of_le_one' hv1 ha.le)
  have hvr : V.valuation (r : Ω F) ≤ V.valuation (p : Ω F) ^ D := by
    let c : Kbar k F := α / (p : Kbar k F) ^ (b + D)
    have hc : (c : Ω F) ∈ W := by
      change (α : Ω F) / (p : Ω F) ^ (b + D) ∈ W
      rw [← W.valuation_le_one_iff, map_div₀, map_pow,
        div_le_one₀ (pow_pos ((Valuation.pos_iff _).mpr hp0) _)]
      exact hb.le
    have hcV := (hV.2.1 c).mpr hc
    change (α : Ω F) / (p : Ω F) ^ (b + D) ∈ V at hcV
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos hv0 _),
      pow_add, mul_comm] at hcV
    rw [hr, map_div₀, div_le_iff₀ ((pow_pos hv0 b).trans_le hV.2.2.1)]
    exact hcV.trans (mul_le_mul_right hV.2.2.1 _)
  have hve := (hf e _).mp he' V hV
  rw [neg_neg, zpow_natCast] at hve
  have hsum : (t : Ω F) * (x : Ω F) ^ m - 1 =
      (e : Ω F) + ((s : Ω F) * y' + (r : Ω F) * z') := by
    have h : (e : Ω F) = (s : Ω F) * (x : Ω F) ^ m - 1 -
        ((s : Ω F) * y' + (r : Ω F) * z') := rfl
    rw [h, sub_add_cancel, hs]
  rw [hsum]
  refine V.valuation.map_add_le hve (V.valuation.map_add_le ?_ ?_)
  · rw [map_mul, hs]
    exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr (hy' V hV))).trans hvt
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr (hz' V hV))).trans hvr

end Approximation

section ArbitraryRoots

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- **A rank-one point on each circle of the line.** For `t` transcendental over `k̄`, the Gauss
valuation of radius `|p|^a` on `k̄(t)`, `|∑ cᵢ tⁱ| = maxᵢ |cᵢ| |p|^(a i)`, extends the rank-one
valuation of `W` on `k̄`. It extends further to the algebraic extension `Ω` of `k̄(t)`, still of
rank one. This is the point of the circle `v(t) = a` used to norm the algebra of a closed annulus
in §5 of *The p-adic section conjecture* (6 October 2026), proof of `prop:arbitrary-roots`.
Gauss valuations: A. J. Engler and A. Prestel, *Valued Fields* (Springer 2005), §2.2;
extension to algebraic extensions with the same rank: *ibid.*, §3.1 (Chevalley's theorem)
and §3.2. -/
theorem exists_isCoatom_valuation_eq_pow (hF : IsCurveFunctionField k F)
    (W : ValuationSubring (Ω F)) (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (t : K₀)
    (ht : (t : Ω F) ∉ Kbar k F) (a : ℕ) :
    ∃ V : ValuationSubring (Ω F), IsCoatom V ∧
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
        V.valuation (t : Ω F) = V.valuation (p : Ω F) ^ a := by
  classical
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  let O : ValuationSubring (Kbar k F) := W.comap (algebraMap (Kbar k F) (Ω F))
  let s : Ω F := (t : Ω F) * ((p : Ω F) ^ a)⁻¹
  have hts : (t : Ω F) = s * (p : Ω F) ^ a := by
    rw [inv_mul_cancel_right₀ (pow_ne_zero a hp0)]
  have hsk : Transcendental k s := fun h ↦ ht (by
    have hs : s ∈ Kbar k F := mem_algebraicClosure_iff.mpr h
    rw [hts]
    exact mul_mem hs (pow_mem (natCast_mem _ p) a))
  have hsK : Transcendental (Kbar k F) s := fun h ↦ hsk (h.restrictScalars_of_isIntegral k)
  obtain ⟨V, hVO, hVs, hgauss⟩ := Standard.exists_valuationSubring_gauss O hsK
  have hKV (c : Kbar k F) : (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W := hVO c
  -- `Ω` is algebraic over `k[s]`, since `F` has transcendence degree one over `k`
  have htr : Algebra.trdeg k (Ω F) = 1 := by
    rw [← trdeg_add_eq k F (A := Ω F), hF.trdeg_eq_one, trdeg_eq_zero, add_zero]
  have hb : IsTranscendenceBasis k (fun _ : Unit ↦ s) :=
    (algebraicIndependent_unique_type_iff.mpr hsk).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [htr]; simp)
  have halg := hb.isAlgebraic
  rw [Set.range_const] at halg
  have htor (y : Ω F) (hy : y ≠ 0) : ∃ e : ℕ, 0 < e ∧ ∃ c : Kbar k F, c ≠ 0 ∧
      V.valuation (y ^ e) = V.valuation (algebraMap (Kbar k F) (Ω F) c) := by
    obtain ⟨q, hq, hqy⟩ := halg.isAlgebraic y
    let R := Algebra.adjoin k {s}
    have hR : Function.Injective (algebraMap R (Ω F)) := Subtype.val_injective
    have hq' : q.map (algebraMap R (Ω F)) ≠ 0 := (Polynomial.map_ne_zero_iff hR).mpr hq
    have hqy' : (q.map (algebraMap R (Ω F))).eval y = 0 := by
      rwa [Polynomial.eval_map_algebraMap]
    have hval (z : R) (hz : z ≠ 0) : ∃ c : Kbar k F, c ≠ 0 ∧
        V.valuation (z : Ω F) = V.valuation (algebraMap (Kbar k F) (Ω F) c) := by
      have hzR : (z : Ω F) ∈ Algebra.adjoin k {s} := z.property
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hzR
      obtain ⟨f, hf⟩ := hzR
      obtain ⟨i, hcv, -⟩ := hgauss (f.map (algebraMap k (Kbar k F)))
      rw [Polynomial.aeval_map_algebraMap] at hcv
      have hzv := (congrArg V.valuation hf.symm).trans hcv
      refine ⟨_, fun hc ↦ hz (Subtype.ext ?_), hzv⟩
      rw [hc, map_zero, map_zero, Valuation.zero_iff] at hzv
      exact hzv
    obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow V.valuation hq' hy hqy'
    simp only [Polynomial.coeff_map] at hi hj hv
    obtain ⟨ci, hci, hvi⟩ := hval (q.coeff i) fun h ↦ hi (by simp [h])
    obtain ⟨cj, hcj, hvj⟩ := hval (q.coeff j) fun h ↦ hj (by simp [h])
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ci / cj, div_ne_zero hci hcj, ?_⟩
    have hcj' : V.valuation (algebraMap (Kbar k F) (Ω F) cj) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hcj)
    change V.valuation (algebraMap R (Ω F) _) = _ at hvi hvj
    rw [hvi, hvj] at hv
    rw [map_div₀, map_div₀, hv, map_pow, mul_div_cancel_left₀ _ hcj']
  refine ⟨V, isCoatom_of_valuation_pow_eq hr (π := (p : Kbar k F)) (by simpa using hp) hKV htor,
    hKV, ?_⟩
  rw [hts, map_mul, hVs, one_mul, map_pow]

variable {p k F} in
omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- The rounded norm on regular functions over the punctured line used in both
directions of the approximation argument in §5, `prop:arbitrary-roots`. -/
private theorem exists_punctured_ringNorm [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    {t : K₀} {a b : ℕ} (hS : (collarValuations p W t a b).Nonempty) (L : Subfield (Ω F)) :
    ∃ N : RingNorm (puncturedRing L t), ∀ (x : puncturedRing L t) (n : ℤ), N x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ collarValuations p W t a b, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let S := collarValuations p W t a b
  have hpS (V) (hV : V ∈ S) : (p : Ω F)⁻¹ ∉ V :=
    fun h ↦ hp ((hV.2.1 (p : Kbar k F)⁻¹).mp h)
  have hbnd (x : puncturedRing L t) : ∃ n : ℕ, ∀ V ∈ S, (p : Ω F) ^ n * (x : Ω F) ∈ V := by
    obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem_of_constants_bounded hF (a := a) (b := b)
      one_pos W hp (fun c ↦ exists_mul_pow_mem_of_isCoatom hr hp c)
      (x := (⟨x, IntermediateField.mem_top, x.property.2⟩ : collarRing ⊤ t))
    refine ⟨n, fun V hV ↦ hn V hV.1 hV.2.1 ?_ ?_⟩
    · rw [pow_one]; exact hV.2.2.1
    · rw [pow_one]; exact hV.2.2.2
  exact exists_ringNorm_iff_valuation_bounds (puncturedRing L t) S hS p hpS hbnd
    (fun V hV ↦ exists_mul_pow_mem_of_isCoatom hV.1 (hpS V hV))

omit [FiniteDimensional ℚ_[p] k] in
/-- Regular functions over the punctured line, normed by their valuation bounds on a nonempty
closed collar, complete to a Banach algebra over `ℚ_[p]` in which they are dense and each point
of the collar evaluates continuously. So a factorization of `t` with `‖h‖ ≤ p^{-D}` in every
such completion gives `HasAnnulusFactorization`; the binomial series removes the principal unit,
since `D > v_p(m) + 1/(p-1)`. -/
theorem hasAnnulusFactorization_of_forall_ringNorm [CharZero k] (hF : IsCurveFunctionField k F)
    (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) {L : Subfield (Ω F)}
    (hL : ∀ c : Kbar k F, (c : Ω F) ∈ L) {t : K₀} {m D a b : ℕ} (hm : 0 < m)
    (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (hS : (collarValuations p W t a b).Nonempty)
    (h : ∀ N : RingNorm (puncturedRing L t),
      (∀ (x : puncturedRing L t) (n : ℤ), N x ≤ (p : ℝ) ^ n ↔
        ∀ V ∈ collarValuations p W t a b,
          V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : puncturedRing L t →+* A),
        DenseRange f → (∀ x, ‖f x‖ = N x) →
          ∃ (s : puncturedRing L t) (d h : A), (s : Ω F) = t ∧ ‖h‖ ≤ ((p : ℝ) ^ D)⁻¹ ∧
            f s = d ^ m * (1 + h)) :
    HasAnnulusFactorization p W L t m D a b := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨N, hN⟩ := exists_punctured_ringNorm hF hp hr hS L
  let : NormedCommRing (puncturedRing L t) :=
    { N.toNormedRing, (inferInstance : CommRing (puncturedRing L t)) with }
  have hN1 : N 1 = 1 := by
    have h1 : N 1 ≤ 1 := by
      simpa using (hN 1 0).mpr fun V _ ↦ by simp
    have h0 : N 1 ≠ 0 := fun h0 ↦ one_ne_zero (N.eq_zero_of_map_eq_zero' 1 h0)
    have hpos : 0 < N 1 := lt_of_le_of_ne (apply_nonneg N 1) (Ne.symm h0)
    have hmul : N 1 ≤ N 1 * N 1 := by simpa using map_mul_le_mul N 1 1
    exact le_antisymm h1 (by nlinarith)
  have hKbar (c : Kbar k F) : (c : Ω F) ∈ puncturedRing L t :=
    ⟨hL c, fun _ V hV _ ↦ coe_mem_of_liesOver hV c⟩
  let ψ : ℚ_[p] →+* Ω F :=
    (algebraMap (Kbar k F) (Ω F)).comp ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k))
  let φ : ℚ_[p] →+* puncturedRing L t := ψ.codRestrict (puncturedRing L t) fun a ↦ hKbar _
  have hφ (a : ℚ_[p]) : N (φ a) ≤ ‖a‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, map_zero, norm_zero]
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let u : ℚ_[p] := a * (p : ℚ_[p]) ^ (-a.valuation)
    have hu : ‖u‖ ≤ 1 := by
      simp only [u, norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation ha]
      rw [inv_zpow', neg_neg, ← zpow_add₀ (by exact_mod_cast hp0), neg_add_cancel, zpow_zero]
    have hau : a = u * (p : ℚ_[p]) ^ a.valuation := by
      simp only [u, mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
    rw [Padic.norm_eq_zpow_neg_valuation ha]
    refine (hN (φ a) (-a.valuation)).mpr fun V hV ↦ ?_
    have huV : ψ u ∈ V :=
      (hV.2.1 (algebraMap k (Kbar k F) (algebraMap ℚ_[p] k u))).mpr (hW u hu)
    have hψa : ψ a = ψ u * (p : Ω F) ^ a.valuation := by
      conv_lhs => rw [hau]
      rw [map_mul, map_zpow₀, map_natCast]
    change V.valuation (ψ a) ≤ _
    rw [neg_neg, hψa, map_mul, map_zpow₀]
    exact mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr huV)
  let : Algebra ℚ_[p] (puncturedRing L t) := φ.toAlgebra
  let : NormedAlgebra ℚ_[p] (puncturedRing L t) :=
    { (inferInstance : Algebra ℚ_[p] (puncturedRing L t)) with
      norm_smul_le := fun a x ↦ by
        rw [Algebra.smul_def]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hφ a) (norm_nonneg _)) }
  let A := UniformSpace.Completion (puncturedRing L t)
  let f : puncturedRing L t →+* A := UniformSpace.Completion.coeRingHom
  have hn (x : puncturedRing L t) : ‖f x‖ = N x := UniformSpace.Completion.norm_coe x
  let : NormOneClass A := ⟨by rw [← map_one f, hn, hN1]⟩
  obtain ⟨s, d, h₀, hs, hh, hfs⟩ := h N hN A f UniformSpace.Completion.denseRange_coe hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := by positivity
  have hroot : ‖h₀‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) < 1 :=
    calc ‖h₀‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1))
        ≤ ((p : ℝ) ^ D)⁻¹ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hh (by positivity)
      _ < ((p : ℝ) ^ D)⁻¹ * (p : ℝ) ^ D := by
          refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hpD)
          rw [← Real.rpow_natCast]
          exact Real.rpow_lt_rpow_of_exponent_lt hp1 hD
      _ = 1 := inv_mul_cancel₀ hpD.ne'
  obtain ⟨z, hz⟩ := exists_pow_eq_one_add hm hroot
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, f,
    UniformSpace.Completion.denseRange_coe, ⟨s, d * z, 0, hs, ?_, ?_⟩, ?_⟩
  · rw [norm_zero]
    exact inv_pos.mpr hpD
  · rw [hfs, add_zero, mul_one, mul_pow, hz]
  · intro V hV hcV hb ht'
    refine ⟨1, one_pos, fun x hx ↦ (V.valuation_le_one_iff _).mp ?_⟩
    have h' := (hN x 0).mp (by rw [zpow_zero, ← hn]; exact hx.le) V ⟨hV, hcV, hb, ht'⟩
    rwa [neg_zero, zpow_zero] at h'

variable {p k F} in
omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] in
/-- Complete the ring of functions regular over the punctured line in the
rounded collar norm. This construction works for any field over the line. -/
theorem exists_punctured_completion [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W)
    {t : K₀} (ht : (t : Ω F) ∉ Kbar k F) {a b : ℕ} (hab : a < b) (L : Subfield (Ω F)) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (f : puncturedRing L t →+* A),
      DenseRange f ∧ ∀ (x : puncturedRing L t) (n : ℤ), ‖f x‖ ≤ (p : ℝ) ^ n ↔
        ∀ V ∈ collarValuations p W t a b, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n) := by
  have hS : (collarValuations p W t a b).Nonempty := by
    obtain ⟨V, hV, hcV, htV⟩ := exists_isCoatom_valuation_eq_pow p k F hF W hp hr t ht a
    have hpV : V.valuation (p : Ω F) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V p)
    exact ⟨V, hV, hcV, (pow_le_pow_right_of_le_one' hpV hab.le).trans htV.ge, htV.le⟩
  obtain ⟨N, hN⟩ := exists_punctured_ringNorm hF hp hr hS L
  obtain ⟨A, _, _, f, hd, hn⟩ := exists_dense_completion N
  exact ⟨A, inferInstance, inferInstance, f, hd, fun x n ↦ by rw [hn]; exact hN x n⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Every element becomes integral over `k̄[t]` after multiplication by a nonzero polynomial in
`t`, uniformly for all valuation subrings containing the constants and `t`. This clears
horizontal poles in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem exists_aeval_mul_mem [CharZero k] (hF : IsCurveFunctionField k F) {t : Ω F}
    (ht : t ∉ Kbar k F) (x : Ω F) :
    ∃ q : Polynomial (Kbar k F), q ≠ 0 ∧ ∀ V : ValuationSubring (Ω F),
      (∀ c : Kbar k F, (c : Ω F) ∈ V) → t ∈ V → Polynomial.aeval t q * x ∈ V := by
  have := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  have halg := Algebra.IsAlgebraic.trans (Algebra.adjoin (Kbar k F) {t})
    (IntermediateField.adjoin (Kbar k F) {t}) (Ω F)
  obtain ⟨d, hd, hdx⟩ := (halg.isAlgebraic x).exists_integral_multiple
  obtain ⟨q, hq⟩ := (Algebra.adjoin_singleton_eq_range_aeval (Kbar k F) t ▸ d.2 :
    (d : Ω F) ∈ (Polynomial.aeval t : Polynomial (Kbar k F) →ₐ[Kbar k F] Ω F).range)
  refine ⟨q, ?_, fun V hV htV ↦ ?_⟩
  · rintro rfl
    exact hd (Subtype.ext (hq.symm.trans (map_zero _)))
  · have hle : ∀ y : Algebra.adjoin (Kbar k F) {t}, (y : Ω F) ∈ V.toSubring := by
      rintro ⟨y, hy⟩
      induction hy using Algebra.adjoin_induction with
      | mem y hy => rcases hy with rfl; exact htV
      | algebraMap c => exact hV c
      | add y z _ _ hy hz => exact V.add_mem _ _ hy hz
      | mul y z _ _ hy hz => exact V.mul_mem _ _ hy hz
    let j := (algebraMap (Algebra.adjoin (Kbar k F) {t}) (Ω F)).codRestrict
      V.toSubring hle
    have h := LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl) hdx)
    have hq' : Polynomial.aeval t q = (d : Ω F) := hq
    rw [hq']
    exact h

open scoped Pointwise in
/-- **An approximate root of the inverse coordinate over one closed subannulus**, §5 of *The
p-adic section conjecture* (6 October 2026), `prop:arbitrary-roots`, lines 150–201, for the
cyclic cover `z ^ ℓ = t (t - 1) / (t - α)`. On the node annulus of `η` take the `m`-th root of the
inverse of the function `g` of `exists_torsion_function_on_node_annulus`, divided by the
constant term of `t / g`. By `NodeAnnulus.IsCyclicCover.exists_laurent` the two Laurent tails of
`t / g` are bounded by `|t|` and `|α / t|`. Patch these roots over the `ℓ` annuli
(`NodeAnnulus.exists_patched`). The field `Q` consists of all elements fixed by the horizontal
decomposition elements that fix `z`. It contains the roots, as the divisors of the functions `g`
are multiples of `m`. -/
theorem exists_cyclic_cover_root [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (α : Kbar k F) (hα : α ≠ 0)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hb : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ b) :
    ∃ Q : IntermediateField (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) (Ω F),
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ σ : Gal(Ω F / IntermediateField.adjoin (Kbar k F) {(t : Ω F)}),
          σ • V = V → σ z = z → ∀ x ∈ Q, σ x = x) ∧
      ∃ x ∈ Q, ∃ y ∈ Q, ∃ w ∈ Q,
        (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
          V.valuation (t : Ω F) = 1 →
            V.valuation x ≤ 1 ∧ V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
        (∀ V ∈ collarValuations p W t a b, V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
        (t : Ω F) * x ^ m - 1 = t * y + α / t * w := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
  have : Algebra.IsAlgebraic K (Ω F) := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  -- the values of the constants
  have hp0 : (p : Ω F) ≠ 0 := fun h ↦ hp (by rw [h, inv_zero]; exact W.zero_mem)
  have hp1 : W.valuation (p : Ω F) < 1 := by
    by_contra h
    refine hp ((W.valuation_le_one_iff _).mp ?_)
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.mp h)
  have hℓ1 : W.valuation (ℓ : Ω F) = 1 := by
    have hn : ‖(ℓ : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes Fact.out hℓ).mpr hne.symm
    have h1 := (W.valuation_le_one_iff _).mpr (hW ℓ hn.le)
    have h2 := (W.valuation_le_one_iff _).mpr (hW (ℓ : ℚ_[p])⁻¹ (by rw [norm_inv, hn, inv_one]))
    rw [map_inv₀, map_inv₀, map_inv₀] at h2
    rw [map_natCast, map_natCast] at h1 h2
    have h0 : (ℓ : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr h0)).mp h2)
  have hpc (n : ℕ) (V : ValuationSubring (Ω F)) : V.valuation (algebraMap (Kbar k F) (Ω F)
      ((p : Kbar k F) ^ n)) = V.valuation (p : Ω F) ^ n := by
    rw [map_pow, map_natCast, map_pow]
  have hb' : W.valuation (algebraMap (Kbar k F) (Ω F) α) <
      W.valuation (algebraMap (Kbar k F) (Ω F) ((p : Kbar k F) ^ b)) := by rw [hpc]; exact hb
  have hab' : W.valuation (algebraMap (Kbar k F) (Ω F) ((p : Kbar k F) ^ b)) ≤
      W.valuation (algebraMap (Kbar k F) (Ω F) ((p : Kbar k F) ^ a)) := by
    rw [hpc, hpc]
    exact pow_le_pow_right_of_le_one' hp1.le hab.le
  have ha' : W.valuation (algebraMap (Kbar k F) (Ω F) ((p : Kbar k F) ^ a)) < 1 := by
    rw [hpc]
    exact pow_lt_one₀ zero_le hp1 ha.ne'
  have hα1 : W.valuation (α : Ω F) < 1 := (hb'.trans_le hab').trans ha'
  have D (η : Kbar k F) (hη : η ^ ℓ = -1) :
      NodeAnnulus.IsCyclicCover W (t : Ω F) z α η ℓ :=
    ⟨hr, trdeg_Kbar_eq_one hF, transcendental_of_notMem_Kbar ht, hℓ, ho, hℓ1, hα, hα1, hz, hη⟩
  -- the points of the curve over the punctured line
  let H : Set (ValuationSubring (Ω F)) :=
    {V | (∃ P : Place k F, LiesOver k F V P) ∧ V.valuation (t : Ω F) = 1}
  have hH : NodeAnnulus.IsPunctured (Kbar k F) (t : Ω F) H := by
    refine ⟨fun V hV c ↦ coe_mem_of_liesOver hV.1.choose_spec c, fun V hV x hx ↦ ?_,
      fun V hV ↦ hV.2⟩
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hV.1.choose_spec ⟨x, hx⟩
    exact ⟨c, (V.valuation_lt_one_iff (⟨x, hx⟩ - ⟨c, hc⟩)).mp (Ideal.Quotient.eq.mp h)⟩
  have hS : NodeAnnulus.collar W (t : Ω F) ((p : Kbar k F) ^ a) ((p : Kbar k F) ^ b) =
      collarValuations p W t a b := by
    ext V
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    rw [hpc, hpc]
    rfl
  -- the maximal extension étale over the cyclic cover
  let Q : IntermediateField K (Ω F) :=
    { carrier := {x | ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ σ : Gal(Ω F / K), σ • V = V → σ z = z → σ x = x}
      mul_mem' := fun hx hy P V hV σ h h' ↦ by
        rw [map_mul, hx P V hV σ h h', hy P V hV σ h h']
      add_mem' := fun hx hy P V hV σ h h' ↦ by
        rw [map_add, hx P V hV σ h h', hy P V hV σ h h']
      algebraMap_mem' := fun c _ _ _ σ _ _ ↦ σ.commutes c
      inv_mem' := fun x hx P V hV σ h h' ↦ by rw [map_inv₀, hx P V hV σ h h'] }
  have hzfix (σ : Gal(Ω F / K)) (h : σ z = z) (f : Ω F)
      (hf : f ∈ IntermediateField.adjoin K {z}) : σ f = f := by
    let E : IntermediateField K (Ω F) :=
      (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField fun c ↦ σ.commutes c
    have hle : IntermediateField.adjoin K {z} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)
    exact hle hf
  obtain ⟨η₀, hη₀⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Kbar k F) hℓ.pos
  suffices h : ∃ x ∈ Q.toSubfield, ∃ y ∈ Q.toSubfield, ∃ w ∈ Q.toSubfield,
      (∀ V ∈ H, V.valuation x ≤ 1 ∧ V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
      (∀ V ∈ NodeAnnulus.collar W (t : Ω F) ((p : Kbar k F) ^ a) ((p : Kbar k F) ^ b),
        V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
      (t : Ω F) * x ^ m - 1 = t * y + α / t * w by
    obtain ⟨x, hx, y, hy, w, hw, hreg, hbd, hid⟩ := h
    exact ⟨Q, fun P V hV σ h h' x hx ↦ hx P V hV σ h h', x, hx, y, hy, w, hw,
      fun P V hV h ↦ hreg V ⟨⟨P, hV⟩, h⟩, hS ▸ hbd, hid⟩
  have hbdd : ∀ f : Ω F, (∀ V ∈ H, V.valuation f ≤ 1) →
      NodeAnnulus.Bdd (Kbar k F)
        (NodeAnnulus.collar W (t : Ω F) ((p : Kbar k F) ^ a) ((p : Kbar k F) ^ b)) f := by
    intro f hf
    -- regular functions are bounded on the collar
    obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem_of_constants_bounded hF (a := a) (b := b)
      one_pos W hp (fun c ↦ exists_mul_pow_mem_of_isCoatom hr hp c)
      (x := (⟨f, IntermediateField.mem_top, fun P V hV h ↦
        (V.valuation_le_one_iff _).mp (hf V ⟨⟨P, hV⟩, h⟩)⟩ : collarRing ⊤ t))
    refine ⟨((p : Kbar k F) ^ n)⁻¹, inv_ne_zero (pow_ne_zero _ fun h ↦ hp0 ?_), fun V hV ↦ ?_⟩
    · simpa using congrArg (algebraMap (Kbar k F) (Ω F)) h
    · rw [hS] at hV
      have h1 := (V.valuation_le_one_iff _).mpr (hn V hV.1 hV.2.1 (by rw [pow_one]; exact hV.2.2.1)
        (by rw [pow_one]; exact hV.2.2.2))
      rw [map_mul, map_pow] at h1
      rw [map_inv₀, map_inv₀, hpc, ← one_div,
        le_div_iff₀ (pow_pos ((Valuation.pos_iff _).mpr hp0) n), mul_comm]
      exact h1
  refine NodeAnnulus.exists_patched hη₀ D hH (Nat.cast_ne_zero.mpr hℓ.ne_zero) hb' hab' ha'
    hbdd (Q := Q.toSubfield) (fun f hf P V hV σ _ h ↦ hzfix σ h f hf) hm fun η hη ↦ ?_
  -- the root on the annulus of `η`
  obtain ⟨g, hgM, c, hc, hgm, hgu, hgV⟩ := exists_torsion_function_on_node_annulus p k F hF W hW hp
    hr ℓ hℓ ho hne t ht m hm α hα hα1 z hz η hη
  have ht0 := (D η hη).transcendental.ne_zero
  have hc0 : (c : Ω F) ≠ 0 := (_root_.map_ne_zero (algebraMap (Kbar k F) (Ω F))).mpr hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨V, hV, -⟩ := (D η hη).exists_gauss_point_zero (ρ := (p : Kbar k F) ^ a)
      (hb'.trans_le hab') ha'
    have := hgV V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2
    rw [map_zero, ← map_mul, eq_comm, map_eq_zero] at this
    exact mul_ne_zero hc0 ht0 this
  have htM : (t : Ω F) ∈ IntermediateField.adjoin K {z} := IntermediateField.algebraMap_mem _
    (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : K)
  have hcM (c : Kbar k F) : (c : Ω F) ∈ IntermediateField.adjoin K {z} :=
    IntermediateField.algebraMap_mem _ (⟨c, K.algebraMap_mem c⟩ : K)
  have hpb : (p : Kbar k F) ^ b ≠ 0 := NodeAnnulus.IsCyclicCover.ne_zero_of_lt hb'
  obtain ⟨c', P, R, hc', hPR, hlau⟩ := (D η hη).exists_laurent hb' hab' ha'
    (G := (c : Ω F) * t / g) (div_mem (mul_mem (hcM c) htM) hgM) (fun V hV ↦ by
      rw [map_div₀, map_mul, hgV V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2]
      exact div_self (mul_ne_zero ((Valuation.ne_zero_iff _).mpr hc0)
        ((Valuation.ne_zero_iff _).mpr ht0))) hpb
  have hc'0 : c' ≠ 0 := by rintro rfl; simp at hc'
  have hc'0' : (c' : Ω F) ≠ 0 := (_root_.map_ne_zero (algebraMap (Kbar k F) (Ω F))).mpr hc'0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((c : Ω F) / (c' * g)) hm
  have hxm0 : (c : Ω F) / (c' * g) ≠ 0 := div_ne_zero hc0 (mul_ne_zero hc'0' hg0)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxm0 (hx.symm.trans (zero_pow hm.ne'))
  have hconst {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P)
      {a : Kbar k F} (ha : a ≠ 0) : V.valuation (a : Ω F) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV a)) ?_
    have h := (V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV a⁻¹)
    rw [IntermediateField.coe_inv, map_inv₀] at h
    exact (inv_le_one₀ ((Valuation.pos_iff _).mpr
      ((_root_.map_ne_zero (algebraMap (Kbar k F) (Ω F))).mpr ha))).mp h
  have hxV {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) :
      V.valuation x ^ m = (V.valuation g)⁻¹ := by
    rw [← map_pow, hx, map_div₀, map_mul, hconst hV hc, hconst hV hc'0, one_mul, one_div]
  refine ⟨x, fun P V hV σ hσ hσz ↦ ?_, ?_, fun V hV β ζ h1 h2 h3 h4 h5 ↦ ?_, P, R,
    fun V hV ↦ hPR V hV.2.1 hV.2.2.1 hV.2.2.2, fun V hV hVη ↦ ?_⟩
  · -- the root is étale over the cyclic cover
    obtain ⟨b, hbM, hbv⟩ := hgm P V hV
    have hval : V.valuation b⁻¹ = V.valuation x := by
      refine (pow_left_inj₀ zero_le zero_le hm.ne').mp ?_
      rw [hxV hV, hbv, map_inv₀, inv_pow]
    have hb0 : b⁻¹ ≠ 0 := fun h ↦ hx0 (by rwa [h, map_zero, eq_comm, map_eq_zero] at hval)
    refine fixed_radical_of_same_value hF hV σ hσ hb0 (hzfix σ hσz _ (inv_mem hbM)) hval ?_
    apply mem_algebraicClosure_iff.mpr
    have h : (σ x / x) ^ m = 1 := by
      have hσx : σ (x ^ m) = x ^ m := hzfix σ hσz _ (by
        rw [hx]; exact div_mem (hcM c) (mul_mem (hcM c') hgM))
      rw [div_pow, ← map_pow, hσx, div_self (pow_ne_zero _ hx0)]
    exact (IsIntegral.of_pow hm (by rw [h]; exact isIntegral_one)).isAlgebraic
  · -- a denominator in `t`
    obtain ⟨q, hq, h⟩ := exists_aeval_mul_mem k F hF ht x
    exact ⟨q, hq, fun V hV ↦ (V.valuation_le_one_iff _).mpr
      (h V (hH.algebraMap_mem V hV) ((V.valuation_le_one_iff _).mp hV.2.le))⟩
  · -- no poles on the annulus
    obtain ⟨⟨P, hV⟩, -⟩ := hV
    have h := hxV hV
    rw [hgu P V hV β ζ h1 h2 h3 h4 (by rwa [map_sub] at h5), inv_one] at h
    exact ((pow_eq_one_iff_of_nonneg zero_le hm.ne').mp h).le
  · -- the Laurent tails
    have h1 := hlau V ⟨⟨hV.1, hV.2.1, ((hV.2.1.isEquiv.lt_iff_lt).mpr hb').trans_le hV.2.2.1,
      hV.2.2.2.trans_lt ((hV.2.1.isEquiv.lt_one_iff_lt_one).mpr ha'), hVη⟩, hV.2.2.1, hV.2.2.2⟩
    have hc'V : V.valuation (c' : Ω F) = 1 :=
      (hV.2.1.isEquiv.eq_one_iff_eq_one (x := c')).mpr hc'
    refine le_trans (le_of_eq ?_) h1
    rw [← one_mul (V.valuation _), ← hc'V, ← map_mul, hx]
    congr 1
    change (c' : Ω F) * _ = _ - (c' : Ω F) * _
    field_simp
    ring

open scoped Pointwise in
/-- **Local torus lifts over one closed subannulus**, §5 of *The p-adic section conjecture*
(6 October 2026), `prop:arbitrary-roots`, lines 75–171 and 185–201. The cyclic cover
`z^ℓ = t(t-1)/(t-α)` has two rational components joined by `ℓ` nodes. The preprint takes
for `Q` a component of the pullback of multiplication by `m` on its Jacobian, which is étale
over the cyclic cover, and gets the local data of `lem:division-roots` from local lifts of
the second projection to the uniformizing torus.

The proof here takes for `Q` the field of all elements fixed by the horizontal
decomposition elements that fix `z`; it contains the function field of every étale cover
of the cyclic cover. On each node annulus `exists_torsion_function_on_node_annulus` gives a
function `g` of slope one whose divisor is a multiple of `m`, so its `m`-th roots lie in
`Q`. By §4, `lem:annular-unit` (`NodeAnnulus.IsCyclicCover.exists_laurent`), the positive
and negative Laurent tails of `c t / g` on a closed subannulus, divided by `t` and `α/t`
respectively, have norm at most one. This gives an approximate `m`-th root of `1/t` on each
annulus. Cutoff functions patch the `ℓ` annuli and remove the poles
(`NodeAnnulus.exists_patched`), and the error is absorbed into the tails
(`exists_cyclic_cover_root`). An `m`-th power has division charts with one chart and trivial
period lattice (`HasDivisionCharts.of_pow`); the density and the norm of the collar
completion are not used. -/
theorem exists_cyclic_cover_division_charts [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (α : Kbar k F) (hα : α ≠ 0)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hb : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ b) :
    let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ Q : IntermediateField K (Ω F),
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ σ : Gal(Ω F / K), σ • V = V → σ z = z → ∀ x ∈ Q, σ x = x) ∧
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : puncturedRing Q.toSubfield t →+* A),
        DenseRange f → (∀ (x : puncturedRing Q.toSubfield t) (n : ℤ), ‖f x‖ ≤ (p : ℝ) ^ n ↔
          ∀ V ∈ collarValuations p W t a b, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
        HasLaurentDivision p W m a b α f := by
  intro K
  obtain ⟨Q, hfix, x, hx, y, hy, w, hw, hreg, hbd, hid⟩ :=
    exists_cyclic_cover_root p k F hF W hW hp hr ℓ hℓ ho hne t ht m hm α hα z hz a b ha hab hb
  refine ⟨Q, hfix, fun A _ _ f _ _ ↦ ?_⟩
  have htQ : (t : Ω F) ∈ Q := Q.algebraMap_mem ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hαQ : (α : Ω F) ∈ Q := Q.algebraMap_mem ⟨_, K.algebraMap_mem α⟩
  have hmem {f : Ω F} (hf : f ∈ Q) (h : ∀ (P : Place k F) (V : ValuationSubring (Ω F)),
      LiesOver k F V P → V.valuation (t : Ω F) = 1 → V.valuation f ≤ 1) :
      f ∈ puncturedRing Q.toSubfield t :=
    ⟨hf, fun P V hV h1 ↦ (V.valuation_le_one_iff _).mp (h P V hV h1)⟩
  let s : puncturedRing Q.toSubfield t := ⟨t, hmem htQ fun _ _ _ h ↦ h.le⟩
  let r : puncturedRing Q.toSubfield t := ⟨α / t, hmem (Q.div_mem hαQ htQ) fun P V hV h ↦ by
    rw [map_div₀, h, div_one]
    exact (V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV α)⟩
  let x' : puncturedRing Q.toSubfield t := ⟨x, hmem hx fun P V hV h ↦ (hreg P V hV h).1⟩
  let y' : puncturedRing Q.toSubfield t := ⟨y, hmem hy fun P V hV h ↦ (hreg P V hV h).2.1⟩
  let w' : puncturedRing Q.toSubfield t := ⟨w, hmem hw fun P V hV h ↦ (hreg P V hV h).2.2⟩
  have hc (c : Kbar k F) : (c : Ω F) ∈ puncturedRing Q.toSubfield t :=
    hmem (Q.algebraMap_mem ⟨_, K.algebraMap_mem c⟩) fun P V hV _ ↦
      (V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV c)
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  refine ⟨s, r, f x' ^ m, f y', f w', rfl, rfl,
    .of_pow (C := Kbar k F) (f.comp ((algebraMap (Kbar k F) (Ω F)).codRestrict _ hc)) (f x'),
    subset_closure ⟨y', fun V hV ↦ (V.valuation_le_one_iff _).mp (hbd V hV).1, rfl⟩,
    subset_closure ⟨w', fun V hV ↦ (V.valuation_le_one_iff _).mp (hbd V hV).2, rfl⟩, ?_⟩
  rw [← map_pow, ← map_mul, ← map_one f, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  exact congrArg f (Subtype.ext hid)

open scoped Pointwise in
/-- **Approximants of an `m`-th root of the coordinate on a closed collar**, *The p-adic section
conjecture* (6 October 2026), §5, proof of Proposition `prop:arbitrary-roots`
(`build/sections/05-arbitrary-roots.tex`, lines 75–201), for the line with coordinate `t`,
where `D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. If there are any admissible integer
collars, they lie in a largest one. Apply `exists_cyclic_cover_division_charts` on
this collar. The local character roots glue after period adjustment, and the Laurent
estimate gives one regular approximant `y` to a root of the normalized inverse character,
with `t * y ^ m` within `|p|^D` of one. Take the subcover generated by `y`. Its horizontal
indices divide `ℓ` by `horizontal_index_of_cyclic_etale`. On every smaller collar take
`d' = y` and `d = t * y ^ (m - 1)`, so both required bounds are identical. -/
theorem exists_line_cover_with_collar_approximants [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        ∃ d d' : puncturedRing (IntermediateField.adjoin
            (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t,
          ∀ V ∈ collarValuations p W t a b,
            V.valuation ((d : Ω F) * d' - 1) ≤ V.valuation (p : Ω F) ^ D ∧
              V.valuation ((t : Ω F) * (d' : Ω F) ^ m - 1) ≤ V.valuation (p : Ω F) ^ D := by
  classical
  -- The depth threshold is used later to remove the principal unit. Here the
  -- inequalities on each admissible collar already suffice, including the empty case.
  clear hD hαD
  let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
  have : Algebra.IsAlgebraic K (Ω F) := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α)) hℓ.pos
  have htK : (t : Ω F) ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hzK : z ^ ℓ ∈ K := by
    rw [hz]
    exact K.div_mem (K.mul_mem htK (K.sub_mem htK K.one_mem))
      (K.sub_mem htK (K.algebraMap_mem α))
  -- A single inverse approximant generates a sufficient subcover.
  suffices ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ σ : Gal(Ω F / K), σ • V = V → σ z = z → σ y = y) ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        V.valuation (t : Ω F) = 1 → y ∈ V) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        ∀ V ∈ collarValuations p W t a b,
          V.valuation ((t : Ω F) * y ^ m - 1) ≤ V.valuation (p : Ω F) ^ D by
    obtain ⟨y, hfix, hreg, hy⟩ := this
    let L := IntermediateField.adjoin K {y}
    refine ⟨y, fun P V hV x hx ↦ horizontal_index_of_cyclic_etale hF hV hℓ.pos hzK ?_,
      fun a b ha hab hb ↦ ?_⟩
    · intro σ hσ hσz
      let E : IntermediateField K (Ω F) :=
        (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField fun c ↦ σ.commutes c
      have hle : L ≤ E := IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (hfix P V hV σ hσ hσz))
      exact hle hx
    · let d' : puncturedRing L.toSubfield t :=
        ⟨y, IntermediateField.mem_adjoin_simple_self K y, hreg⟩
      let s : puncturedRing L.toSubfield t :=
        ⟨t, L.algebraMap_mem ⟨_, htK⟩, fun _ V _ h ↦ (V.valuation_le_one_iff _).mp h.le⟩
      refine ⟨s * d' ^ (m - 1), d', fun V hV ↦ ⟨?_, hy a b ha hab hb V hV⟩⟩
      change V.valuation ((t : Ω F) * y ^ (m - 1) * y - 1) ≤ _
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
      exact hy a b ha hab hb V hV
  let S (b : ℕ) := D + 1 < b ∧ W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D)
  by_cases hS : ∃ b, S b
  · -- All admissible integer collars lie in a largest one.
    have hp1 : W.valuation (p : Ω F) < 1 := by
      by_contra h
      refine hp ((W.valuation_le_one_iff _).mp ?_)
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_lt.mp h)
    obtain ⟨N, hN⟩ := exists_pow_lt_valuation_of_isCoatom hr hp1
      (show (α : Ω F) ≠ 0 from fun h ↦ hα (Subtype.ext h))
    have hbnd (b : ℕ) (hb : S b) : b ≤ N := by
      by_contra! hn
      exact hb.2.not_ge ((pow_le_pow_right_of_le_one' hp1.le
        (show N ≤ b + D by omega)).trans hN.le)
    let B := Nat.findGreatest S N
    obtain ⟨b₀, hb₀⟩ := hS
    obtain ⟨hB, hBα⟩ : S B := Nat.findGreatest_spec (hbnd b₀ hb₀) hb₀
    obtain ⟨Q, hfix, hcharts⟩ :=
      exists_cyclic_cover_division_charts p k F hF W hW hp hr ℓ hℓ ho hne t ht m hm α hα z hz
        (D + 1) B (Nat.succ_pos _) hB
        (hBα.trans_le (pow_le_pow_right_of_le_one' hp1.le (Nat.le_add_right _ _)))
    obtain ⟨A, _, _, f, hd, hf⟩ := exists_punctured_completion hF hp hr ht hB Q.toSubfield
    obtain ⟨y, hy⟩ := (hcharts A f hd hf).exists_inverse_approx hp hm (Nat.lt_succ_self D)
      hBα hd hf
    refine ⟨y, fun P V hV σ hσ hσz ↦ hfix P V hV σ hσ hσz _ y.property.1, y.property.2, ?_⟩
    intro a b ha hab hb V hV
    have hbS : S b := ⟨by omega, hb⟩
    have hbB : b ≤ B := Nat.le_findGreatest (hbnd b hbS) hbS
    have hpV : V.valuation (p : Ω F) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V p)
    have hV' : V ∈ collarValuations p W t (D + 1) B :=
      ⟨hV.1, hV.2.1, (pow_le_pow_right_of_le_one' hpV hbB).trans hV.2.2.1,
        hV.2.2.2.trans (pow_le_pow_right_of_le_one' hpV ha)⟩
    exact hy V hV'
  · exact ⟨0, fun _ _ _ σ _ _ ↦ map_zero σ, fun _ V _ _ ↦ V.zero_mem,
      fun a b ha hab hb ↦ (hS ⟨b, by omega, hb⟩).elim⟩

/-- **The factorization in the algebra of a closed collar**, *The p-adic section conjecture*
(6 October 2026), §5, proof of Proposition `prop:arbitrary-roots`
(`build/sections/05-arbitrary-roots.tex`, lines 75–201), for the line with coordinate `t`,
where `D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = t(t-1)/(t-α)` of the line, with Jacobian `J`, and `Q` a connected component of
`Z ×_{J,[m]} J`, with function field `k̄(t)(y)`. Its ramification indices over the line divide
`ℓ`: `Q → Z` is étale, and `Z` is totally ramified over `0, 1, α, ∞` and étale elsewhere.

Fix integers `D < a < b` with `b + D < v(α)`. Norm the functions regular over the punctured
line by their valuation bounds on the closed collar `a ≤ v(t) ≤ b`, rounded up to a power of
`p`. A completion `A` in this norm is the algebra of the affinoid inverse image of the collar
in `Q`, with the rounded supremum norm: those functions are finite over the Laurent
polynomials in `t`, whose scalar extensions are dense in the annulus algebra. The inverse image
in `Z` of `0 < v(t) < v(α)` is `ℓ` node annuli. On each, a slope-one character of the toric
uniformization of `J` is `u = c' t (1 + h)` with `|h| ≤ p^{-min(s, v(α)-s)} < p^{-D}` at
`s = v(t)` (`lem:annular-unit`), and `u` has an `m`-th root on the inverse image in `Q`
(`lem:division-roots`). So `t` is an `m`-th power times the principal unit `(1 + h)⁻¹`, whose
distance from `1` has norm at most `p^{-D}` in `A`. This needs further decomposition. -/
theorem exists_line_cover_with_completion_factorization [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        let L := (IntermediateField.adjoin
          (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield
        ∀ N : RingNorm (puncturedRing L t),
          (∀ (x : puncturedRing L t) (n : ℤ), N x ≤ (p : ℝ) ^ n ↔
            ∀ V ∈ collarValuations p W t a b,
              V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ (-n)) →
          ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : puncturedRing L t →+* A),
            DenseRange f → (∀ x, ‖f x‖ = N x) →
              ∃ (s : puncturedRing L t) (d h : A), (s : Ω F) = t ∧
                ‖h‖ ≤ ((p : ℝ) ^ D)⁻¹ ∧ f s = d ^ m * (1 + h) := by
  obtain ⟨y, hram, happ⟩ := exists_line_cover_with_collar_approximants p k F hF W hW hp hr ℓ hℓ
    ho hne t ht m hm D hD α hα hαD
  refine ⟨y, hram, fun a b ha hab hb N hN A _ _ f _ hn ↦ ?_⟩
  obtain ⟨d, d', hdd⟩ := happ a b ha hab hb
  have hD0 : 0 < D := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : (0 : ℝ) < 1 / ((p : ℝ) - 1) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have : (0 : ℝ) < D := by
      have : (0 : ℝ) ≤ padicValNat p m := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have htL : (t : Ω F) ∈ IntermediateField.adjoin
      (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y} :=
    IntermediateField.algebraMap_mem _
      (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ :
        IntermediateField.adjoin (Kbar k F) {(t : Ω F)})
  let s : puncturedRing (IntermediateField.adjoin
      (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t :=
    ⟨t, htL, fun _ V _ h ↦ (V.valuation_le_one_iff _).mp h.le⟩
  obtain ⟨e, h, hh, hfs⟩ := exists_pow_mul_one_add_of_approximants hD0 (s := s)
    (fun V hV ↦ (hdd V hV).1) (fun V hV ↦ (hdd V hV).2) N hN f hn
  exact ⟨s, e, h, rfl, hh, hfs⟩

/-- **The factorization on the auxiliary branched cover**, *The p-adic section conjecture*
(6 October 2026), §5, proof of Proposition `prop:arbitrary-roots`, for the line with
coordinate `t`, where `D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = T(T-1)/(T-α)` of the line, with Jacobian `J`, and `Q` a connected component of
`Z ×_{J,[m]} J`. Its ramification indices over the line divide `ℓ`. Over each node annulus of
`Z`, a slope-one character of the toric uniformization of `J` is `u = c' t (1 + h)` with
`|h| ≤ p^{-min(s, v(α)-s)}` at `s = v(t)` (`lem:annular-unit`), and `u` has an `m`-th root on
`Q` by `lem:division-roots`. So on the inverse image of a closed annulus `a ≤ v(t) ≤ b`
with `D < a` and `b + D < v(α)`, the coordinate is an `m`-th power times the principal unit
`(1 + h)⁻¹`, whose distance from `1` is below `p^{-D}`.

The functions regular over the punctured line are dense in the algebra of that inverse image,
as in the proof of `exists_line_cover_with_collar_root`: they are finite over the Laurent
polynomials, whose scalar extensions to the annulus are dense. The proof completes them in the
collar norm (`hasAnnulusFactorization_of_forall_ringNorm`, at a point from
`exists_isCoatom_valuation_eq_pow`) and factors `t` there by
`exists_line_cover_with_completion_factorization`. -/
theorem exists_line_cover_with_annulus_factorization
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        HasAnnulusFactorization p W (IntermediateField.adjoin
          (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t m D a b := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨y, hram, hfac⟩ := exists_line_cover_with_completion_factorization p k F hF W hW hp hr
    ℓ hℓ ho hne t ht m hm D hD α hα hαD
  refine ⟨y, hram, fun a b ha hab hb ↦ ?_⟩
  obtain ⟨V, hV, hcV, hVt⟩ := exists_isCoatom_valuation_eq_pow p k F hF W hp hr t ht a
  have hpV : V.valuation (p : Ω F) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V.toSubring p)
  refine hasAnnulusFactorization_of_forall_ringNorm p k F hF W hW hp hr
    (fun c ↦ IntermediateField.algebraMap_mem _ (algebraMap (Kbar k F) _ c)) hm hD
    ⟨V, hV, hcV, ?_, hVt.le⟩ (hfac a b ha hab hb)
  rw [hVt]
  exact pow_le_pow_right_of_le_one' hpV hab.le

/-- **An auxiliary branched cover**, *The p-adic section conjecture* (6 October 2026),
§5, Proposition `prop:arbitrary-roots`, for the line with coordinate `t`, where
`D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = T(T-1)/(T-α)` of the line, with Jacobian `J`. A connected component `Q` of
`Z ×_{J,[m]} J` is a cover of the line whose ramification indices divide `ℓ`. On the
inverse image of `A° = {D < v(T) < v(α) - D}` the coordinate has an analytic `m`-th
root: on each node annulus of `Z`, a slope-one character of the toric uniformization
of `J` gets a root on `Q` by `lem:division-roots`, and `lem:annular-unit` with the
logarithm and exponential gives a root of the remaining principal unit.

Restrict this root to the inverse image of a closed annulus with integer endpoints
inside `A°`. As in the proof of `exists_line_cover_with_collar_root`, the functions
regular over the punctured line are dense there: they are finite over the Laurent
polynomials, whose scalar extensions to the annulus are dense.

The proof combines the factorization `exists_line_cover_with_annulus_factorization` with the
binomial series for the root of the principal unit (`exists_pow_eq_one_add`). -/
theorem exists_line_cover_with_annulus_root
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        HasAnnulusRoot p W (IntermediateField.adjoin
          (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t m a b := by
  obtain ⟨y, hy, hfac⟩ := exists_line_cover_with_annulus_factorization p k F hF W hW hp hr ℓ hℓ
    ho hne t ht m hm D hD α hα hαD
  exact ⟨y, hy, fun a b ha hab hb ↦ (hfac a b ha hab hb).hasAnnulusRoot hm hD⟩

end ArbitraryRoots

end SectionConjecture.Phase2
