import SectionConjecture.Phase2.NodeDensity
import SectionConjecture.Phase2.PrincipalUnitRoot
import SectionConjecture.Phase2.RootOfSplit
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
  obtain ⟨N, hN⟩ := exists_ringNorm_iff_valuation_bounds (puncturedRing L t) S hS p hpS hbnd
    (fun V hV ↦ exists_mul_pow_mem_of_isCoatom hV.1 (hpS V hV))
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

/-- **Approximants of an `m`-th root of the coordinate on a closed collar**, *The p-adic section
conjecture* (6 October 2026), §5, proof of Proposition `prop:arbitrary-roots`
(`build/sections/05-arbitrary-roots.tex`, lines 75–201), for the line with coordinate `t`,
where `D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = t(t-1)/(t-α)` of the line, with Jacobian `J`, and `Q` a connected component of
`Z ×_{J,[m]} J`, with function field `k̄(t)(y)`. Its ramification indices over the line divide
`ℓ`: `Q → Z` is étale, and `Z` is totally ramified over `0, 1, α, ∞` and étale elsewhere.

Fix integers `D < a < b` with `b + D < v(α)`. The inverse image in `Z` of `0 < v(t) < v(α)` is
`ℓ` node annuli. On each, a slope-one character of the toric uniformization of `J` is
`u = c' t (1 + h)` with `|h| ≤ p^{-min(s, v(α)-s)} < p^{-D}` at `s = v(t)` (`lem:annular-unit`),
and `u` has an `m`-th root on the inverse image in `Q` (`lem:division-roots`). So on the
inverse image of the closed collar `a ≤ v(t) ≤ b` in `Q`, `t = δ ^ m (1 + h)⁻¹` for an analytic
unit `δ`. The functions regular over the punctured line are finite over the Laurent polynomials
in `t`, whose scalar extensions are dense in the annulus algebra; so they approximate `δ` and
`δ⁻¹` uniformly there, by `d` and `d'` with `d * d'` and `t * d' ^ m` within `|p|^D` of `1` at
every rank-one point of the collar. This needs further decomposition. -/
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
  sorry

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
