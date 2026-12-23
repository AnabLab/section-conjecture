import SectionConjecture.PartI.LevelTest
import SectionConjecture.PartI.LogBounded

/-!
# The bounded test in logarithm coordinates

Criterion 6.1 (`crit:sc`, `eq:mv`) states the second test as membership of the tuple of
local logarithms above `ℓ` in `ℒ_ℓ(J/K)`, with "one list of coefficients" for all places
above `ℓ`. The Lean form of the test (`BoundedSpanTest`) quantifies over bounded additive
maps. We show that it implies the draft's form at every finite set of places whose
completions are finite extensions of `ℚ_ℓ`: the logarithm of each local point is the same
`ℚ_ℓ`-linear combination of the logarithms of global points, at every such place.

The map recording the `ℚ_ℓ`-coordinates of the logarithms on a generating set of the chart
is bounded (`AV.Local.exists_bound_hasLog`). A logarithm is a derivation at the origin, so
it is determined by its values on generators.
-/

open SAV

namespace SectionConjecture.PartI

open AV

section Derivation

variable {k : Type} [Field k] {G : AbVar k} {L : Type} [Field L] [Algebra k L]
  (O : OriginChart G)

/-- A derivation at the origin of the chart `O`: additive, Leibniz at `O.atZero`, and zero
on constants. Logarithms are such derivations (`AV.OriginChart.HasLog.mul`). -/
def IsOriginDerivation (f : O.R → L) : Prop :=
  (∀ a b, f (a + b) = f a + f b) ∧
    (∀ a b, f (a * b) = f a * O.atZero L b + O.atZero L a * f b) ∧
      ∀ r : k, f (algebraMap k O.R r) = 0

variable {O}

/-- A local logarithm is a derivation at the origin (draft (L) and §6). -/
theorem isOriginDerivation_of_hasLog [TopologicalSpace L] [T2Space L]
    [IsTopologicalRing L] {y : G.Point L} {z : O.R → L} (h : O.HasLog y z) :
    IsOriginDerivation O z :=
  ⟨h.add, h.mul, h.on_scalars⟩

theorem isOriginDerivation_zero : IsOriginDerivation O (0 : O.R → L) :=
  ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ => rfl⟩

theorem IsOriginDerivation.sub {f g : O.R → L} (hf : IsOriginDerivation O f)
    (hg : IsOriginDerivation O g) : IsOriginDerivation O (f - g) :=
  ⟨fun a b => by simp only [Pi.sub_apply, hf.1, hg.1]; ring,
    fun a b => by simp only [Pi.sub_apply, hf.2.1, hg.2.1]; ring,
    fun r => by simp only [Pi.sub_apply, hf.2.2, hg.2.2, sub_zero]⟩

theorem IsOriginDerivation.add {f g : O.R → L} (hf : IsOriginDerivation O f)
    (hg : IsOriginDerivation O g) : IsOriginDerivation O (f + g) :=
  ⟨fun a b => by simp only [Pi.add_apply, hf.1, hg.1]; ring,
    fun a b => by simp only [Pi.add_apply, hf.2.1, hg.2.1]; ring,
    fun r => by simp only [Pi.add_apply, hf.2.2, hg.2.2, add_zero]⟩

theorem IsOriginDerivation.smul {R : Type*} [CommRing R] [Algebra R L] {f : O.R → L}
    (hf : IsOriginDerivation O f) (c : R) : IsOriginDerivation O (c • f) :=
  ⟨fun a b => by simp only [Pi.smul_apply, hf.1, smul_add],
    fun a b => by simp only [Pi.smul_apply, hf.2.1, smul_add, smul_mul_assoc, mul_smul_comm],
    fun r => by simp only [Pi.smul_apply, hf.2.2, smul_zero]⟩

theorem IsOriginDerivation.sum {ι : Type*} (s : Finset ι) {f : ι → O.R → L}
    (hf : ∀ i ∈ s, IsOriginDerivation O (f i)) : IsOriginDerivation O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOriginDerivation_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A derivation at the origin vanishing on generators vanishes. This is why logarithms may
be compared on a finite generating set of the chart (draft §6, `eq:mv`). -/
theorem IsOriginDerivation.eq_zero_of_adjoin {f : O.R → L} (hf : IsOriginDerivation O f)
    {s : Set O.R} (hs : Algebra.adjoin k s = ⊤) (h0 : ∀ a ∈ s, f a = 0) : f = 0 := by
  refine funext fun a => ?_
  change f a = 0
  have ha : a ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h0 x hx
  | algebraMap r => exact hf.2.2 r
  | add x y _ _ hx hy => rw [hf.1, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [hf.2.1, hx, hy, zero_mul, mul_zero, add_zero]

end Derivation

section Coordinates

variable {K : Type} [Field K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {J : AbVar K} {O : OriginChart J}

/-- A `ℚ_ℓ`-linear coordinate of one logarithm coordinate is bounded on the local points
(draft Theorem 7.5, `thm:cutoff`: "the logarithms in coordinates are bounded on the compact
local groups"). The logarithm takes values in a closed ball, which is compact. -/
theorem exists_bound_coord_log {L : Type} [NormedField L] [IsUltrametricDist L] [ProperSpace L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[ℓ] L] [ContinuousSMul ℚ_[ℓ] L]
    [FiniteDimensional ℚ_[ℓ] L] (u : O.Logarithm L) (hv : ‖(ℓ : L)‖ < 1) (a : O.R)
    (f : L →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : ∃ C : ℝ, ∀ P : J.Point L, ‖f (u.log P a)‖ ≤ C := by
  obtain ⟨B, hB⟩ := AV.Local.exists_bound_hasLog O hℓ.out hv a
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : L) B).image hf).isBounded.exists_norm_le
  exact ⟨C, fun P => hC _ ⟨_, mem_closedBall_zero_iff.mpr (hB P _ (u.spec P)), rfl⟩⟩

variable {W : Type} [Fintype W] {Lw : W → Type} [∀ w, NormedField (Lw w)]
  [∀ w, IsUltrametricDist (Lw w)] [∀ w, ProperSpace (Lw w)] [∀ w, CharZero (Lw w)]
  [∀ w, Algebra K (Lw w)] [∀ w, Algebra ℚ_[ℓ] (Lw w)] [∀ w, ContinuousSMul ℚ_[ℓ] (Lw w)]
  [∀ w, FiniteDimensional ℚ_[ℓ] (Lw w)]

/-- **The test (6.1) with one list of coefficients** (draft Criterion 6.1, `crit:sc`,
`eq:mv`: "One list of coefficients works over all places above `ℓ`"). Let `W` be a finite
set of places whose completions are finite extensions of `ℚ_ℓ`, with logarithms in one origin
chart. If the tuple `y` passes the bounded test against the diagonal images of `J(K)`, then
a single finitely supported family of coefficients writes the logarithm of `y` at every
place of `W` through the logarithms of global points. -/
theorem exists_coefficients_of_boundedSpanTest (u : ∀ w, O.Logarithm (Lw w))
    (hv : ∀ w, ‖(ℓ : Lw w)‖ < 1) (y : ∀ w, J.Point (Lw w))
    (h : BoundedSpanTest ℓ y
      (Set.range fun P : J.Point K => fun w => J.map (Algebra.ofId K (Lw w)) P)) :
    ∃ c : J.Point K →₀ ℚ_[ℓ], ∀ w, (u w).log (y w) =
      c.sum fun P a => a • (u w).log (J.map (Algebra.ofId K (Lw w)) P) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := O.R)
  let b (w : W) := Module.finBasis ℚ_[ℓ] (Lw w)
  let I := Σ w : W, (s × Fin (Module.finrank ℚ_[ℓ] (Lw w)))
  let coord (x : ∀ w, J.Point (Lw w)) (i : I) : ℚ_[ℓ] :=
    (b i.1).repr ((u i.1).log (x i.1) i.2.1) i.2.2
  let e := Fintype.equivFin I
  let Lm : (∀ w, J.Point (Lw w)) →+ (Fin (Fintype.card I) → ℚ_[ℓ]) :=
    { toFun := fun x j => coord x (e.symm j)
      map_zero' := by funext j; simp [coord]
      map_add' := fun x x' => by funext j; simp [coord] }
  have hLm (x : ∀ w, J.Point (Lw w)) (i : I) : Lm x (e i) = coord x i := by
    change coord x (e.symm (e i)) = coord x i
    rw [Equiv.symm_apply_apply]
  choose C hC using fun i : I =>
    exists_bound_coord_log (u i.1) (hv i.1) i.2.1 ((b i.1).coord i.2.2)
  have hbd : ∃ B : ℝ, ∀ x, ‖Lm x‖ ≤ B := by
    refine ⟨∑ i, |C i|, fun x => (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr fun j => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hLm]
    exact ((hC i (x i.1)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hm := h _ Lm hbd
  rw [← Set.range_comp] at hm
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨c, fun w => ?_⟩
  have hd : IsOriginDerivation O ((u w).log (y w) -
      ∑ P ∈ c.support, c P • (u w).log (J.map (Algebra.ofId K (Lw w)) P)) :=
    (isOriginDerivation_of_hasLog ((u w).spec _)).sub
      (IsOriginDerivation.sum _ fun P _ => (isOriginDerivation_of_hasLog ((u w).spec _)).smul _)
  have h0 : ∀ a ∈ (s : Set O.R), ((u w).log (y w) -
      ∑ P ∈ c.support, c P • (u w).log (J.map (Algebra.ofId K (Lw w)) P)) a = 0 := by
    intro a ha
    apply (b w).repr.injective
    ext k
    have hk := congrFun hc (e ⟨w, ⟨a, ha⟩, k⟩)
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hLm,
      Function.comp_apply] at hk
    simp only [coord] at hk
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul,
      Finsupp.sub_apply, Finsupp.coe_finsetSum, Finsupp.smul_apply, smul_eq_mul, map_zero,
      Finsupp.coe_zero, Pi.zero_apply]
    linear_combination (-1 : ℚ_[ℓ]) * hk
  exact sub_eq_zero.mp (hd.eq_zero_of_adjoin hs h0)

end Coordinates

end SectionConjecture.PartI
