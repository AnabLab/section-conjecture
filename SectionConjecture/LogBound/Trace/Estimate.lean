import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Semicontinuity.Basic
/-!
# The trace of a bounded plurisubharmonic function

Theorem 22.3 (`thm:trace`), addendum Proposition 41. Work in the Lie
coordinates of the proof. A real basis gives the lattice. The compact sets
are represented by compact sets of lifts, with membership taken modulo
the lattice. For the divisor we use precisely its analytic properties from
Step 1 of the addendum. In particular the bound on the curvature is
independent of L.
-/

open Filter MeasureTheory Set Topology

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ}

/-- Lie coordinates on the universal cover. -/
abbrev Space (g : ℕ) := Fin g → ℂ

/-- A real basis, with the integer span as the period lattice. -/
abbrev Basis (g : ℕ) := (Fin (2 * g) → ℝ) ≃L[ℝ] Space g

/-- The period attached to an integral coordinate vector. -/
def period (B : Basis g) (n : Fin (2 * g) → ℤ) : Space g := B fun i => (n i : ℝ)

/-- A lifted function on the complex torus. -/
def Periodic (B : Basis g) (f : Space g → ℝ) : Prop :=
  ∀ n, Function.Periodic f (period B n)

/-- Plurisubharmonicity on an open set, by the local submean inequality
on complex lines. The functions in the trace estimate are locally bounded.
The continuous one-variable predicate in OAI `Analysis/Harmonic/Subharmonic`
would impose continuity in place of upper semicontinuity. -/
def PshOn (f : Space g → ℝ) (U : Set (Space g)) : Prop :=
  UpperSemicontinuousOn f U ∧ ∀ x ∈ U, ∀ v : Space g,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f x ≤ Real.circleAverage (fun z : ℂ => f (x + z • v)) 0 r

/-- Squared Euclidean norm in the curvature correction. -/
def square (x : Space g) : ℝ := ∑ i, Complex.normSq (x i)

/-- Analytic hypotheses on the depth in Theorem 22.3. For a divisor, U is
the lifted complement, b the negative log norm in a smooth metric. The last
field is the upper curvature bound on b used in addendum Proposition 41,
Step 1. No value of b on the divisor is used. -/
structure Depth (B : Basis g) (U : Set (Space g)) (b : Space g → ℝ) : Prop where
  isOpen : IsOpen U
  invariant : ∀ n x, x + period B n ∈ U ↔ x ∈ U
  periodic : ∀ n x, x ∈ U → b (x + period B n) = b x
  nonneg : ∀ x ∈ U, 0 ≤ b x
  continuous : ContinuousOn b U
  sublevel : ∀ r : ℝ, IsClosed {x | x ∈ U ∧ b x ≤ r}
  curvature : ∃ C : ℝ, 0 ≤ C ∧ PshOn (fun z => -b z + C * square z) U

/-- The inverse images under multiplication by m of the class of a,
one per residue vector. -/
def lift (B : Basis g) (m : ℕ) (a : Space g) (i : Fin (2 * g) → Fin m) : Space g :=
  (m : ℝ)⁻¹ • (a + B (fun j => ((i j).val : ℝ)))

/-- Angular average over the product of g circles of radius exp(−K)
in the chart coordinates, with total mass one. -/
def average (K : ℝ) (f : Space g → ℝ) : ℝ :=
  ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi),
    f (torusMap 0 (fun _ => Real.exp (-K)) θ)

/-- The positive part is taken relative to the supremum on C. The
normalization is by the full fibre, even when few of its points lie in D. -/
def deficit (B : Basis g) (D C : Set (Space g)) (κ : Space g → Space g)
    (K : ℝ) (m : ℕ) (a : Space g) (f : Space g → ℝ) : ℝ := by
  classical
  exact ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i : Fin (2 * g) → Fin m,
    if ∃ n, lift B m a i + period B n ∈ D then
      average K fun Δ => max ((⨆ y : C, f y) - f (lift B m a i + κ Δ)) 0
    else 0

/-! ### Global potentials and truncation (addendum Proposition 41, Step 1) -/

/-- A bounded periodic potential with curvature cost ε in Lie coordinates. -/
structure Potential (B : Basis g) (ε : ℝ) (v : Space g → ℝ) : Prop where
  periodic : Periodic B v
  bounded : ∃ M : ℝ, ∀ x, |v x| ≤ M
  psh : PshOn (fun z => v z + ε * square z) univ

variable {B : Basis g} {ε : ℝ} {v : Space g → ℝ}

private lemma Potential.le_sup (hv : Potential B ε v) (x : Space g) :
    v x ≤ ⨆ z, v z := by
  obtain ⟨M, hM⟩ := hv.bounded
  exact le_ciSup (show BddAbove (range v) from ⟨M, by
    rintro _ ⟨z, rfl⟩
    exact (le_abs_self _).trans (hM z)⟩) x

private lemma Potential.measurable (hv : Potential B ε v) : Measurable v := by
  have h : Continuous (fun z : Space g => ε * square z) := by
    unfold square
    fun_prop
  simpa only [Pi.sub_def, add_sub_cancel_right] using
    (upperSemicontinuousOn_univ_iff.mp hv.psh.1).measurable.sub h.measurable

private lemma Potential.integrableOn {n : ℕ} (hv : Potential B ε v)
    {p : (Fin n → ℝ) → Space g} (hp : Continuous p) (l u : Fin n → ℝ) :
    IntegrableOn (fun t => v (p t)) (Icc l u) := by
  obtain ⟨M, hM⟩ := hv.bounded
  refine Integrable.mono' (integrableOn_const (C := M) measure_Icc_lt_top.ne)
    (hv.measurable.comp hp.measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using hM (p t)

/-- The extension by the constant branch in Proposition 41, Step 1. -/
def truncate (U : Set (Space g)) (b : Space g → ℝ) (L : ℝ) (f : Space g → ℝ)
    (x : Space g) : ℝ := by
  classical
  exact if x ∈ U ∧ b x < L then max (f x - 8 * b x / L) (-3) else -3

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 1. On the strict sublevel use the maximum of two corrected psh functions.
Off the closed half sublevel the constant branch applies locally. -/
theorem truncate_psh {U : Set (Space g)} {b f : Space g → ℝ}
    (hb : Depth B U b) {H : ℝ} (hH : 0 ≤ H) (hbH : PshOn (fun z => -b z + H * square z) U)
    {L : ℝ} (hL : 0 < L) (hf : PshOn f {x | x ∈ U ∧ b x < L})
    (hbound : ∀ x ∈ U, b x < L → |f x| ≤ 1) :
    PshOn (fun z => truncate U b L f z + 8 * H / L * square z) univ := by
  sorry

private lemma truncate_potential {U : Set (Space g)} {b f : Space g → ℝ}
    (hb : Depth B U b) {H : ℝ} (hH : 0 ≤ H) (hbH : PshOn (fun z => -b z + H * square z) U)
    {L : ℝ} (hL : 0 < L) (hp : Periodic B f) (hf : PshOn f {x | x ∈ U ∧ b x < L})
    (hbound : ∀ x ∈ U, b x < L → |f x| ≤ 1) :
    Potential B (8 * H / L) (truncate U b L f) := by
  classical
  refine ⟨?_, ⟨3, ?_⟩, truncate_psh hb hH hbH hL hf hbound⟩
  · intro n x
    by_cases hx : x ∈ U
    · simp [truncate, hb.invariant, hx, hb.periodic n x hx, hp n x]
    · simp [truncate, hb.invariant, hx]
  · intro x
    unfold truncate
    split
    · next h =>
      have h₁ := (abs_le.mp (hbound x h.1 h.2)).2
      have h₂ := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hb.nonneg x h.1)) hL.le
      exact abs_le.mpr ⟨le_max_right .., max_le (by linarith) (by norm_num)⟩
    · norm_num

/-! ### The normalized trace (addendum Proposition 41, Steps 2–3) -/

private def fibreMean (g m : ℕ) (F : (Fin (2 * g) → Fin m) → ℝ) : ℝ :=
  ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i, F i

private lemma fibreMean_mono {m : ℕ} {F G : (Fin (2 * g) → Fin m) → ℝ}
    (h : ∀ i, F i ≤ G i) : fibreMean g m F ≤ fibreMean g m G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

private lemma fibreMean_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    fibreMean g m (fun _ => c) = c := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  simp [fibreMean, hm'.ne']

/-- Normalized trace along multiplication by m, Proposition 41, Step 3. -/
def fibreTrace (B : Basis g) (m : ℕ) (v : Space g → ℝ) (a : Space g) : ℝ :=
  fibreMean g m fun i => v (lift B m a i)

private lemma fibreTrace_bounded {m : ℕ} (hm : 1 ≤ m) (hv : Potential B ε v) :
    ∃ M : ℝ, ∀ x, |fibreTrace B m v x| ≤ M := by
  obtain ⟨M, hM⟩ := hv.bounded
  refine ⟨M, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← fibreMean_const (g := g) hm (-M)]
    exact fibreMean_mono fun i => (abs_le.mp (hM _)).1
  · rw [← fibreMean_const (g := g) hm M]
    exact fibreMean_mono fun i => (abs_le.mp (hM _)).2

/-- The torus mean in real basis coordinates, Proposition 41, Step 2. -/
def latticeMean (B : Basis g) (v : Space g → ℝ) : ℝ :=
  ⨍ t in Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1), v (B t)

private lemma latticeMean_le_sup (hv : Potential B ε v) : latticeMean B v ≤ ⨆ z, v z := by
  have h := hv.integrableOn B.continuous 0 (fun _ => 1)
  obtain ⟨x, _, hx⟩ := exists_setAverage_le (by
    intro he
    have hvol := Real.volume_Icc_pi_toReal (fun _ : Fin (2 * g) =>
      (zero_le_one : (0 : ℝ) ≤ 1))
    simp [Pi.zero_def] at he
    simp [he] at hvol) measure_Icc_lt_top.ne h
  exact hx.trans (hv.le_sup _)

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 2, (eq:mean). Centre a fixed large polydisc at a maximum and restrict the
volume integral of the nonnegative deficit to a fundamental domain. -/
theorem sup_le_latticeMean (hg : 0 < g) (B : Basis g) :
    ∃ M : ℝ, 0 < M ∧ ∀ {ε : ℝ} {v : Space g → ℝ}, 0 ≤ ε → Potential B ε v →
      (⨆ z, v z) ≤ latticeMean B v + M * ε := by
  sorry

open scoped Pointwise in
private lemma integral_sum_unitCube {n m : ℕ} (hm : 0 < (m : ℝ)) (w : (Fin n → ℝ) → ℝ) :
    let Q := Set.pi univ (fun _ : Fin n => Ico (0 : ℝ) 1)
    let a := fun (i : Fin n → Fin m) (j : Fin n) => ((i j).val : ℝ)
    (∀ i, IntegrableOn (fun t => w (t + a i)) Q) →
      (∫ t in Q, ∑ i, w (t + a i)) = ∫ t in (m : ℝ) • Q, w t := by
  intro Q a hi
  let S := fun i => (· + a i) '' Q
  -- Each coordinate's floor recovers the unique translate containing the point.
  have hmem (i : Fin n → Fin m) (x : Fin n → ℝ) :
      x ∈ S i ↔ ∀ j, 0 ≤ x j ∧ ⌊x j⌋₊ = (i j).val := by
    constructor
    · rintro ⟨t, ht, rfl⟩ j
      obtain ⟨hl, hu⟩ := mem_univ_pi.mp ht j
      refine ⟨add_nonneg hl (Nat.cast_nonneg _), ?_⟩
      simp only [Pi.add_apply, a, Nat.floor_add_natCast hl, Nat.floor_eq_zero.mpr hu, zero_add]
    · intro hx
      refine ⟨x - a i, mem_univ_pi.mpr fun j => ?_, sub_add_cancel ..⟩
      change x j - ((i j).val : ℝ) ∈ Ico (0 : ℝ) 1
      rw [← (hx j).2]
      exact ⟨Nat.zero_le_self_sub_floor (hx j).1, Nat.self_sub_floor_lt_one _⟩
  have hd : Pairwise (fun i k => Disjoint (S i) (S k)) := by
    intro i k hik
    refine Set.disjoint_left.mpr fun x hx hy => hik ?_
    exact funext fun j => Fin.ext (((hmem i x).mp hx j).2.symm.trans ((hmem k x).mp hy j).2)
  have hcover : (m : ℝ) • Q = ⋃ i, S i := by
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem₀ hm.ne', Q, mem_univ_pi, Pi.smul_apply,
      smul_eq_mul, mem_Ico, le_inv_mul_iff₀ hm, inv_mul_lt_iff₀ hm, mul_zero, mul_one,
      mem_iUnion, hmem]
    constructor
    · intro hx
      exact ⟨fun j => ⟨⌊x j⌋₊, (Nat.floor_lt (hx j).1).mpr (hx j).2⟩, fun j => ⟨(hx j).1, rfl⟩⟩
    · rintro ⟨i, hi⟩ j
      refine ⟨(hi j).1, Nat.lt_of_floor_lt ?_⟩
      rw [(hi j).2]
      exact (i j).isLt
  have hQ : MeasurableSet Q := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico
  have hs (i) : MeasurableSet (S i) := (measurableEmbedding_addRight (a i)).measurableSet_image' hQ
  have hw (i) : IntegrableOn w (S i) :=
    ((measurePreserving_add_right volume (a i)).integrableOn_image
      (measurableEmbedding_addRight (a i))).mpr (hi i)
  rw [integral_finsetSum _ (fun i _ => hi i), hcover, integral_iUnion_fintype hs hd hw]
  exact Finset.sum_congr rfl fun i _ =>
    ((measurePreserving_add_right volume (a i)).setIntegral_image_emb
      (measurableEmbedding_addRight (a i)) w Q).symm

/-- Theorem 22.3, addendum Proposition 41, Step 3. Under the affine
lifts the unit cube splits into subcubes of volume m⁻²ᵍ with null overlaps. -/
theorem latticeMean_fibreTrace (B : Basis g) {m : ℕ} (hm : 1 ≤ m)
    (hv : Measurable v) (hb : ∃ M : ℝ, ∀ x, |v x| ≤ M) :
    latticeMean B (fibreTrace B m v) = latticeMean B v := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let Q := Set.pi univ (fun _ : Fin (2 * g) => Ico (0 : ℝ) 1)
  have hQ : Q =ᵐ[volume] Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1) :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin (2 * g) => (volume : Measure ℝ))
      (f := 0) (g := fun _ => 1)
  let w := fun t => v (B ((m : ℝ)⁻¹ • t))
  let a := fun (i : Fin (2 * g) → Fin m) (j : Fin (2 * g)) => ((i j).val : ℝ)
  have hi (i) : IntegrableOn (fun t => w (t + a i)) Q := by
    obtain ⟨M, hM⟩ := hb
    have hc : Continuous (fun t => B ((m : ℝ)⁻¹ • (t + a i))) := by fun_prop
    refine IntegrableOn.congr_set_ae ?_ hQ
    refine Integrable.mono' (integrableOn_const (C := M) measure_Icc_lt_top.ne)
      (hv.comp hc.measurable).aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by simpa [w] using hM (B ((m : ℝ)⁻¹ • (t + a i)))
  unfold latticeMean
  rw [setAverage_eq, setAverage_eq]
  congr 1
  rw [← setIntegral_congr_set hQ, ← setIntegral_congr_set hQ]
  simp only [fibreTrace, fibreMean, lift, ← map_add, ← map_smul]
  rw [integral_const_mul, integral_sum_unitCube hm' w hi]
  simpa only [w, inv_smul_smul₀ hm'.ne', Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
    using (Measure.setIntegral_comp_smul_of_pos volume w Q hm').symm

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 3. Pull back the corrected line means, remove the affine part of the
translated quadratic and average over the finitely many lifts. -/
theorem fibreTrace_psh {m : ℕ} (hm : 1 ≤ m) (hε : 0 ≤ ε) (hv : Potential B ε v) :
    PshOn (fun z => fibreTrace B m v z + ε / (m : ℝ) ^ 2 * square z) univ := by
  sorry

private lemma fibreTrace_periodic {m : ℕ} (hm : 1 ≤ m) (hp : Periodic B v) :
    Periodic B (fibreTrace B m v) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have : NeZero m := ⟨by omega⟩
  intro n a
  let r : Fin (2 * g) → Fin m := fun j =>
    ⟨(n j % m).toNat, by
      have := Int.emod_lt_of_pos (n j) (show (0 : ℤ) < m by omega)
      omega⟩
  unfold fibreTrace fibreMean
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i => ?_
  let q : Fin (2 * g) → ℤ := fun j =>
    n j / m + if m ≤ (i j).val + (r j).val then 1 else 0
  have he : (fun j => (n j : ℝ)) + (fun j => ((i j).val : ℝ)) =
      (fun j => (((i + r) j).val : ℝ)) + (m : ℝ) • (fun j => (q j : ℝ)) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    suffices n j + ((i j).val : ℤ) = ((i j + r j).val : ℤ) + (m : ℤ) * q j by
      exact_mod_cast this
    have hr : ((r j).val : ℤ) = n j % m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [Fin.val_add_eq_ite]
    simp only [q, mul_add]
    have := Int.emod_add_mul_ediv (n j) m
    split <;> simp only [mul_one, mul_zero] <;> omega
  change v (lift B m (a + period B n) i) = v (lift B m a (i + r))
  rw [← hp q (lift B m a (i + r))]
  unfold lift period
  rw [add_assoc, ← map_add, he, map_add, map_smul, ← add_assoc, smul_add,
    inv_smul_smul₀ hm'.ne']

private lemma fibreTrace_potential {m : ℕ} (hm : 1 ≤ m) (hε : 0 ≤ ε)
    (hv : Potential B ε v) : Potential B (ε / (m : ℝ) ^ 2) (fibreTrace B m v) :=
  ⟨fibreTrace_periodic hm hv.periodic, fibreTrace_bounded hm hv, fibreTrace_psh hm hε hv⟩

/-! ### Angular means and the common displacement (Proposition 41, Steps 4–5) -/

/-- The deficit after correcting for curvature at radius exp(−T). -/
def correctedDeficit (w : Space g → ℝ) (δ : ℝ) (a : Space g) (T : ℝ) : ℝ :=
  average T (fun z => (⨆ y, w y) - w (a + z)) - δ * g * Real.exp (-T) ^ 2

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 4. The corrected circular mean on each complex line is convex in log radius.
Average over directions and use invariance under a common phase. -/
theorem concave_correctedDeficit (hg : 0 < g) (hε : 0 ≤ ε) (hv : Potential B ε v)
    (a : Space g) : ConcaveOn ℝ univ (correctedDeficit v ε a) := by
  sorry

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 4. Choose exp S so the half polydisc contains a maximum modulo periods.
The product Poisson kernel there is bounded below by 3⁻ᵍ. -/
theorem large_radius_estimate (hg : 0 < g) (B : Basis g) :
    ∃ S D : ℝ, 0 < S ∧ 0 < D ∧ ∀ {δ : ℝ} {w : Space g → ℝ}, 0 ≤ δ → Potential B δ w →
      ∀ a : Space g, average (-S) (fun z => (⨆ y, w y) - w (a + z)) ≤ D * δ := by
  sorry

private lemma extrapolate {J : ℝ → ℝ} (hj : ConcaveOn ℝ univ J)
    {S T d q : ℝ} (hS : 0 < S) (hT : 0 ≤ T) (hd : J (-S) ≤ d) (hq : -q ≤ J (-S - 1)) :
    J T ≤ d + (d + q) * (T + S) := by
  have hst : -S < T := by linarith
  have hs := hj.slope_anti_adjacent (mem_univ (-S - 1)) (mem_univ T) (by linarith) hst
  rw [show -S - (-S - 1) = 1 by ring, div_one, div_le_iff₀ (sub_pos.mpr hst),
    sub_neg_eq_add] at hs
  exact (sub_le_iff_le_add'.mp hs).trans
    (add_le_add hd (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- Theorem 22.3, addendum Proposition 41, Step 4, (eq:radial). Extrapolate
the unit secant in logarithmic coordinates to every radius at most one. -/
theorem radial_estimate (hg : 0 < g) (B : Basis g) :
    ∃ R : ℝ, 0 < R ∧ ∀ {δ : ℝ} {w : Space g → ℝ}, 0 ≤ δ → Potential B δ w →
      ∀ a : Space g, ∀ T : ℝ, 0 ≤ T →
        average T (fun z => (⨆ y, w y) - w (a + z)) ≤ R * δ * (1 + T) := by
  obtain ⟨S, D, hS, hD, hlarge⟩ := large_radius_estimate hg B
  let Q := (g : ℝ) * Real.exp (-(-S - 1)) ^ 2
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨D + g + (D + Q) * (1 + S), by positivity, ?_⟩
  intro δ w hδ hw a T hT
  have hd : correctedDeficit w δ a (-S) ≤ D * δ :=
    (sub_le_self _ (by positivity)).trans (hlarge hδ hw a)
  have hq : -(Q * δ) ≤ correctedDeficit w δ a (-S - 1) := by
    have hnonneg : 0 ≤ average (-S - 1) (fun z => (⨆ y, w y) - w (a + z)) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sub_nonneg.mpr (hw.le_sup _))
    unfold correctedDeficit Q
    linarith only [hnonneg]
  have hsec := extrapolate (concave_correctedDeficit hg hδ hw a) hS hT hd hq
  have he : Real.exp (-T) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  unfold correctedDeficit at hsec
  calc
    _ ≤ D * δ + (D * δ + Q * δ) * (T + S) + δ * g * Real.exp (-T) ^ 2 :=
      sub_le_iff_le_add.mp hsec
    _ ≤ D * δ + (D * δ + Q * δ) * ((1 + T) * (1 + S)) + δ * g * 1 := by
      have : T + S ≤ (1 + T) * (1 + S) := by nlinarith
      gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ (D + g) * δ * T by positivity]

private lemma continuous_angles (T : ℝ) :
    Continuous (torusMap (0 : Space g) (fun _ => Real.exp (-T))) := by
  unfold torusMap
  fun_prop

private lemma norm_angles_le (T : ℝ) (θ : Fin g → ℝ) :
    ‖torusMap 0 (fun _ => Real.exp (-T)) θ‖ ≤ Real.exp (-T) := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  simp [torusMap, Complex.norm_exp]

private lemma exists_le_angular_mean (hv : Potential B ε v) (a : Space g) (T : ℝ) :
    ∃ z : Space g, ‖z‖ ≤ Real.exp (-T) ∧
      (⨆ y, v y) - v (a + z) ≤ average T (fun z => (⨆ y, v y) - v (a + z)) := by
  have hi := hv.integrableOn ((continuous_const (y := a)).add (continuous_angles T))
    0 (fun _ => 2 * Real.pi)
  have vol : (volume (Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi))).toReal =
      (2 * Real.pi) ^ g := by
    simp only [Pi.zero_def, Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le,
      sub_zero, Fin.prod_const]
  obtain ⟨θ, _, hθ⟩ := exists_le_setAverage (by
    intro h
    rw [h, ENNReal.toReal_zero] at vol
    exact (by positivity : 0 < (2 * Real.pi) ^ g).ne vol)
    measure_Icc_lt_top.ne ((integrableOn_const (C := ⨆ y, v y) measure_Icc_lt_top.ne).sub hi)
  refine ⟨_, norm_angles_le T θ, ?_⟩
  simpa only [setAverage_eq, measureReal_def, vol, smul_eq_mul, average, Pi.sub_apply,
    Pi.add_apply] using hθ

private lemma radius_le {K c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {T : ℝ} (hT : K - Real.log m + c ≤ T) {z : Space g} (hz : ‖z‖ ≤ Real.exp (-T)) :
    ‖(m : ℝ)⁻¹ • z‖ ≤ Real.exp (-K - c) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm'), inv_mul_le_iff₀ hm']
  refine hz.trans ?_
  conv_rhs => lhs; rw [← Real.exp_log hm']
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-! ### Chart comparison (addendum Proposition 41, Step 6) -/

/-- **Open, needs further decomposition.** Theorem 22.3, addendum Proposition 41,
Step 6 for one centre. The inverse chart sends the smaller ball into the half
polydisc. Apply product Poisson after correcting for the chart derivative. -/
theorem chart_estimate (hg : 0 < g) (κ : Space g → Space g) (hκ : AnalyticAt ℂ κ 0)
    (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ P c K₂ : ℝ, 0 < P ∧ 0 ≤ c ∧ 0 < K₂ ∧ ∀ K ≥ K₂,
      ∀ {B : Basis g} {ε : ℝ} {v : Space g → ℝ}, 0 ≤ ε → Potential B ε v →
      ∀ h : ℝ, (∀ y, v y ≤ h) → ∀ x d : Space g, ‖d‖ ≤ Real.exp (-K - c) →
        average K (fun Δ => h - v (x + κ Δ)) ≤ P * (h - v (x + d) + ε) := by
  sorry

private lemma compact_bounds {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U)
    {κ : Space g → Space g} (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) :
    ∃ b₀ K₁ : ℝ, 0 < b₀ ∧ 0 < K₁ ∧ (∀ y ∈ C, b y < b₀) ∧
      ∀ K ≥ K₁, ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) →
        ContinuousAt κ Δ ∧ ∀ x : Space g, (∃ n, x + period B n ∈ D) →
          x + κ Δ ∈ U ∧ b (x + κ Δ) < b₀ := by
  obtain ⟨M, hM⟩ := (hD.union hC).bddAbove_image (hb.continuous.mono (union_subset hDU hCU))
  let b₀ := max M 0 + 1
  have hbound : ∀ x ∈ D ∪ C, b x < b₀ := fun x hx =>
    lt_of_le_of_lt ((hM (mem_image_of_mem b hx)).trans (le_max_left M 0))
      (lt_add_one _)
  let S := U ∩ b ⁻¹' Iio b₀
  have hopen : IsOpen S := hb.continuous.isOpen_inter_preimage hb.isOpen isOpen_Iio
  obtain ⟨V, W, _, hW, hV, hzero, hVW⟩ := generalized_tube_lemma hD
    (isCompact_singleton (x := (0 : Space g))) (hopen.preimage continuous_add) (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have : y = 0 := hy
      change x + y ∈ S
      rw [this, add_zero]
      exact ⟨hDU hx, hbound x (Or.inl hx)⟩)
  have hnear : ∀ᶠ Δ in 𝓝 (0 : Space g), ContinuousAt κ Δ ∧ κ Δ ∈ W :=
    hκ.eventually_continuousAt.and (hκ.continuousAt.eventually
      (hW.eventually_mem (hz.symm ▸ hzero (mem_singleton 0))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr))
  refine ⟨b₀, max K₁ 1, by unfold b₀; positivity, by positivity,
    fun y hy => hbound y (Or.inr hy), ?_⟩
  intro K hK Δ hΔ
  obtain ⟨hc, hw⟩ := hball (show Δ ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, dist_zero_right]
    exact hΔ.trans_lt (hK₁ K ((le_max_left ..).trans hK)))
  refine ⟨hc, ?_⟩
  rintro x ⟨n, hn⟩
  have hs : x + period B n + κ Δ ∈ S := hVW (a := (x + period B n, κ Δ)) ⟨hV hn, hw⟩
  rw [add_right_comm] at hs
  have hx := (hb.invariant n _).mp hs.1
  exact ⟨hx, (hb.periodic n _ hx) ▸ hs.2⟩

private lemma fibreMean_loss {m : ℕ} (hm : 1 ≤ m) (P h ε : ℝ)
    (F : (Fin (2 * g) → Fin m) → ℝ) :
    fibreMean g m (fun i => P * (h - F i + ε)) = P * (h - fibreMean g m F + ε) := by
  have h₁ := fibreMean_const (g := g) hm h
  have h₂ := fibreMean_const (g := g) hm ε
  unfold fibreMean at *
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm,
    mul_add, mul_sub, h₁, h₂]

private lemma lift_add (B : Basis g) (m : ℕ) (a z : Space g) (i : Fin (2 * g) → Fin m) :
    lift B m (a + z) i = lift B m a i + (m : ℝ)⁻¹ • z := by
  unfold lift
  rw [add_right_comm, smul_add]

private lemma integrable_chart_loss {S : Set (Space g)} {f : Space g → ℝ}
    (hf : UpperSemicontinuousOn f S) (hb : ∀ y ∈ S, |f y| ≤ 1)
    {p : (Fin g → ℝ) → Space g} (hp : Continuous p) (hs : ∀ θ, p θ ∈ S) (s : ℝ) :
    IntegrableOn (fun θ => max (s - f (p θ)) 0)
      (Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)) := by
  have hm : Measurable (f ∘ p) := (upperSemicontinuousOn_univ_iff.mp
    (hf.comp hp.continuousOn (fun θ _ => hs θ))).measurable
  refine Integrable.pos_part (Integrable.sub
    (integrableOn_const (C := s) measure_Icc_lt_top.ne)
    (Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      hm.aestronglyMeasurable ?_))
  exact Eventually.of_forall fun θ => by simpa using hb (p θ) (hs θ)

/-- A single displacement works at every centre. Keep the full normalization
even at the centres whose contributions to the original deficit vanish. -/
private lemma deficit_le_trace {D C : Set (Space g)} {κ : Space g → Space g}
    {K h P : ℝ} {m : ℕ} (hm : 1 ≤ m) (a z : Space g) {f : Space g → ℝ}
    {S : Set (Space g)} (hf : UpperSemicontinuousOn f S) (hb : ∀ y ∈ S, |f y| ≤ 1)
    (hv : Potential B ε v) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hc : ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) → ContinuousAt κ Δ)
    (hupper : ∀ y, v y ≤ h) (hC : (⨆ y : C, f y) ≤ h)
    (hD : ∀ x : Space g, (∃ n, x + period B n ∈ D) →
      ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) → x + κ Δ ∈ S ∧ v (x + κ Δ) ≤ f (x + κ Δ))
    (hchart : ∀ x, average K (fun Δ => h - v (x + κ Δ)) ≤
      P * (h - v (x + (m : ℝ)⁻¹ • z) + ε)) :
    deficit B D C κ K m a f ≤ P * (h - fibreTrace B m v (a + z) + ε) := by
  classical
  unfold fibreTrace
  rw [← fibreMean_loss hm]
  unfold deficit
  apply fibreMean_mono
  intro i
  rw [lift_add]
  split
  · next hi =>
    let x := lift B m a i
    refine le_trans ?_ (hchart x)
    have hcont : Continuous (fun θ : Fin g → ℝ =>
        x + κ (torusMap 0 (fun _ => Real.exp (-K)) θ)) := by
      apply continuous_const.add
      exact continuous_iff_continuousAt.mpr fun θ =>
        (hc _ (norm_angles_le K θ)).comp (continuous_angles K).continuousAt
    have hint := hv.integrableOn hcont 0 (fun _ => 2 * Real.pi)
    have hfint := integrable_chart_loss hf hb hcont
      (fun θ => (hD x hi _ (norm_angles_le K θ)).1) (⨆ y : C, f y)
    unfold average
    refine mul_le_mul_of_nonneg_left (integral_mono hfint
      (Integrable.sub (integrableOn_const (C := h) measure_Icc_lt_top.ne) hint) ?_)
      (by positivity)
    exact fun θ => max_le (sub_le_sub hC (hD x hi _ (norm_angles_le K θ)).2)
      (sub_nonneg.mpr (hupper _))
  · exact mul_nonneg hP (add_nonneg (sub_nonneg.mpr (hupper _)) hε)

private lemma estimate_arithmetic {A M R P b₀ L K c : ℝ} {m : ℕ}
    (hA : 0 ≤ A) (hM : 0 < M) (hR : 0 < R) (hP : 0 < P) (hb : 0 < b₀)
    (hL : 0 < L) (hc : 0 ≤ c) (hm : 1 ≤ m) :
    P * (8 * b₀ / L + M * (A / L) + R * (A / L / (m : ℝ) ^ 2) *
        (1 + max 0 (K - Real.log m + c)) + A / L) ≤
      P * (8 * b₀ + (M + 1) * A + R * A * (1 + c)) / L *
        (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  let X := max (K - Real.log m) 0
  have hx : 0 ≤ X := le_max_right ..
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₂ : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have ht : max 0 (K - Real.log m + c) ≤ X + c :=
    max_le (add_nonneg hx hc) (add_le_add_left (le_max_left ..) _)
  have hs : (1 + max 0 (K - Real.log m + c)) / (m : ℝ) ^ 2 ≤
      1 + c + X / (m : ℝ) ^ 2 := by
    calc
      _ ≤ (1 + c + X) / (m : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [ht]
      _ ≤ _ := by rw [add_div]; gcongr; exact div_le_self (by positivity) hm₂
  let F := 8 * b₀ + (M + 1) * A + R * A * (1 + c)
  have hF : R * A ≤ F := by
    unfold F
    nlinarith [show 0 ≤ M * A by positivity, show 0 ≤ R * A * c by positivity]
  calc
    _ = P / L * (8 * b₀ + (M + 1) * A +
        R * A * ((1 + max 0 (K - Real.log m + c)) / (m : ℝ) ^ 2)) := by ring
    _ ≤ P / L * (8 * b₀ + (M + 1) * A + R * A * (1 + c + X / (m : ℝ) ^ 2)) := by
      gcongr
    _ = P / L * (F + R * A * (X / (m : ℝ) ^ 2)) := by unfold F; ring
    _ ≤ P / L * (F + F * (X / (m : ℝ) ^ 2)) := by gcongr
    _ = _ := by unfold F X; ring

set_option maxHeartbeats 400000 in
/-- Theorem 22.3, (22.4)
(`eq:trace`), addendum Proposition 41 (`prop:T223`). Uniform in the
bounded function, the order and the fibre. The chart is the lift of the
chart at zero. A function built by averaging over a finite étale cover
enters only via its descended plurisubharmonic mean. -/
theorem estimate (hg : 0 < g) {B : Basis g} {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (κ : Space g → Space g) (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0)
    (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ C₀ K₀ L₀ : ℝ, 0 < C₀ ∧ 0 < K₀ ∧ 0 < L₀ ∧
      ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ a : Space g, ∀ f : Space g → ℝ,
        Periodic B f → PshOn f {x | x ∈ U ∧ b x < L} →
        (∀ x ∈ U, b x < L → |f x| ≤ 1) →
        deficit B D C κ K m a f ≤
          C₀ / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  obtain ⟨H, hH, hbH⟩ := hb.curvature
  obtain ⟨b₀, K₁, hb₀, hK₁, hC₀, hD₀⟩ := compact_bounds hb hD hDU hC hCU hκ hz
  obtain ⟨M, hM, hmean⟩ := sup_le_latticeMean hg B
  obtain ⟨R, hR, hrad⟩ := radial_estimate hg B
  obtain ⟨P, c, K₂, hP, hc, hK₂, hchart⟩ := chart_estimate hg κ hκ hz hinv
  let A := 8 * H
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨P * (8 * b₀ + (M + 1) * A + R * A * (1 + c)), max K₁ K₂, b₀,
    by positivity, by positivity, hb₀, ?_⟩
  intro K hK L hL m hm a f hp hf hbound
  have hL' := hb₀.trans_le hL
  have hε : 0 ≤ A / L := div_nonneg hA hL'.le
  let v := truncate U b L f
  have hv : Potential B (A / L) v := truncate_potential hb hH hbH hL' hp hf hbound
  have hw := fibreTrace_potential hm hε hv
  have hgap := hmean hε hv
  rw [← latticeMean_fibreTrace B hm hv.measurable hv.bounded] at hgap
  have hsup := hgap.trans (add_le_add_left (latticeMean_le_sup hw) _)
  let T := max 0 (K - Real.log m + c)
  obtain ⟨z, hzT, hloss⟩ := exists_le_angular_mean hw a T
  have hflat := hloss.trans (hrad (by positivity) hw a T (le_max_left ..))
  have hd := radius_le (K := K) (c := c) hm (le_max_right ..) hzT
  let h := (⨆ y, v y) + 8 * b₀ / L
  have hupper : ∀ y, v y ≤ h := fun y =>
    (hv.le_sup y).trans (le_add_of_nonneg_right (by positivity))
  have hC' : (⨆ y : C, f y) ≤ h := by
    have : Nonempty C := hne.to_subtype
    apply ciSup_le
    intro y
    have hy := hC₀ y y.property
    have h₁ : f y - 8 * b y / L ≤ v y := by
      simp only [v, truncate, ite_eq_left (And.intro (hCU y.property) (hy.trans_le hL))]
      exact le_max_left ..
    exact (sub_le_iff_le_add.mp h₁).trans
      (add_le_add (hv.le_sup _) (by gcongr))
  have hsmall := hD₀ K ((le_max_left ..).trans hK)
  have hD' : ∀ x : Space g, (∃ n, x + period B n ∈ D) →
      ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) →
        x + κ Δ ∈ {y | y ∈ U ∧ b y < L} ∧ v (x + κ Δ) ≤ f (x + κ Δ) := by
    intro x hx Δ hΔ
    obtain ⟨hu, ht⟩ := (hsmall Δ hΔ).2 x hx
    have hlt := ht.trans_le hL
    refine ⟨⟨hu, hlt⟩, ?_⟩
    simp only [v, truncate, ite_eq_left (And.intro hu hlt)]
    have hb' := hb.nonneg _ hu
    exact max_le (sub_le_self _ (by positivity))
      (le_trans (by norm_num : (-3 : ℝ) ≤ -1) (abs_le.mp (hbound _ hu hlt)).1)
  refine (deficit_le_trace hm a z hf.1 (fun y hy => hbound y hy.1 hy.2)
    hv hε hP.le (fun Δ hΔ => (hsmall Δ hΔ).1)
    hupper hC' hD' (fun x => hchart K ((le_max_right ..).trans hK)
      hε hv h hupper x _ hd)).trans ?_
  refine le_trans ?_ (estimate_arithmetic (K := K) hA hM hR hP hb₀ hL' hc hm)
  apply mul_le_mul_of_nonneg_left _ hP.le
  unfold h
  dsimp only [T] at hflat
  linarith only [hsup, hflat]

end

end SectionConjecture.LogBound.Trace
