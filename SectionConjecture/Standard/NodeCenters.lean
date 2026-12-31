import SectionConjecture.Standard.NodeCircuit

/-!
# A circuit from the incidence of the component and node primes

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture* (6 October 2026).
On a common affine open, the contractions of the component primes
identify the endpoints of the edges. A common smoothing parameter
fixes the scale and separates the closed nodes from the components.
-/

noncomputable section

namespace SectionConjecture.Standard.NodeExpansion

open scoped NNReal unitInterval

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {ρ : ℝ≥0}

namespace SplitNode

variable (N M : SplitNode R K)

/-- The generic point at the initial end of the edge. -/
def initialPrime : Ideal R := (Ideal.span {N.w}).comap N.chart

/-- The generic point at the terminal end of the edge. -/
def terminalPrime : Ideal R := (Ideal.span {N.u}).comap N.chart

/-- The closed node in the common chart. -/
def nodePrime : Ideal R := (IsLocalRing.maximalIdeal N.A).comap N.chart

/-- Denominators can be cleared by units of the stalk. -/
def HasDenominators : Prop :=
  ∀ a : N.A, ∃ r s : R, IsUnit (N.chart s) ∧ a * N.chart s = N.chart r

/-- Every localization chart admits denominators in the common affine ring. -/
theorem hasDenominators_of_isLocalization [Algebra R N.A]
    (hc : N.chart = algebraMap R N.A) (S : Submonoid R) [IsLocalization S N.A] :
    N.HasDenominators := by
  intro a
  obtain ⟨⟨r, s⟩, he⟩ := IsLocalization.surj S a
  rw [hc]
  exact ⟨r, s, IsLocalization.map_units N.A s, he⟩

variable (hρ : 0 < ρ) (hρ' : ρ < 1)

private theorem initial_bounds (a : N.A) :
    (N.w ∣ a → N.path hρ hρ' 0 (algebraMap N.A K a) ≤ ρ) ∧
    (¬ N.w ∣ a → N.path hρ hρ' 0 (algebraMap N.A K a) = 1) := by
  constructor
  · rintro ⟨b, rfl⟩
    have hw : N.path hρ hρ' 0 (algebraMap N.A K N.w) = ρ := by
      rw [path, arc_right]
      simp
    rw [map_mul, map_mul, hw]
    apply mul_le_of_le_one_right zero_le
    rw [path, arc, fractionValuation_map]
    exact valuation_le_one _ N.params N.maximal b
  · intro ha
    have hne : a ≠ 0 := fun he => ha (he.symm ▸ dvd_zero N.w)
    rw [path, arc_zero N.params N.maximal K hρ hρ' hne,
      multiplicity_eq_zero_of_not_dvd ha, pow_zero]

/-- The center of the initial valuation in the common chart. -/
theorem initial_center :
    {r : R | N.path hρ hρ' 0 (algebraMap R K r) < 1} = (N.initialPrime : Set R) := by
  ext r
  change N.path hρ hρ' 0 (algebraMap R K r) < 1 ↔ N.chart r ∈ Ideal.span {N.w}
  rw [← N.coord, Ideal.mem_span_singleton]
  obtain ⟨h, h'⟩ := N.initial_bounds hρ hρ' (N.chart r)
  exact ⟨fun he => by_contra fun hn => he.ne (h' hn), fun hd => (h hd).trans_lt hρ'⟩

/-- Read off the values of the initial valuation of M on the local
ring of N, when its contraction on R agrees with that of the ideal J. -/
private theorem bounds_of_comap (hd : N.HasDenominators) {J : Ideal N.A}
    (h : J.comap N.chart = M.initialPrime) (a : N.A) :
    (a ∈ J → M.path hρ hρ' 0 (algebraMap N.A K a) ≤ ρ) ∧
    (a ∉ J → M.path hρ hρ' 0 (algebraMap N.A K a) = 1) := by
  have mem (r : R) : N.chart r ∈ J ↔ M.w ∣ M.chart r := by
    change r ∈ J.comap N.chart ↔ _
    rw [h, initialPrime, Ideal.mem_comap, Ideal.mem_span_singleton]
  obtain ⟨r, s, hs, he⟩ := hd a
  have hs' : ¬ M.w ∣ M.chart s := by
    intro hdv
    have h1 : (1 : N.A) ∈ J := (J.mul_unit_mem_iff_mem hs).mp
      (by rw [one_mul]; exact (mem s).mpr hdv)
    have h1' := (mem 1).mp (by rw [map_one]; exact h1)
    rw [map_one] at h1'
    exact M.params.right.not_dvd_one h1'
  have hr : a ∈ J ↔ M.w ∣ M.chart r := by
    rw [← mem, ← he, J.mul_unit_mem_iff_mem hs]
  have he' : algebraMap N.A K a * algebraMap M.A K (M.chart s) =
      algebraMap M.A K (M.chart r) := by
    rw [M.coord s, M.coord r, ← N.coord s, ← N.coord r, ← map_mul, he]
  have hval := congrArg (M.path hρ hρ' 0) he'
  rw [map_mul, (M.initial_bounds hρ hρ' (M.chart s)).2 hs', mul_one] at hval
  rw [hval, hr]
  exact M.initial_bounds hρ hρ' (M.chart r)

include hρ hρ' in
/-- The common smoothing parameter has value ρ, so it cannot be a
product of two elements of value at most ρ at a component. -/
theorem node_ne_initial (hd : N.HasDenominators)
    (he : algebraMap N.A K (N.u * N.w) = algebraMap M.A K (M.u * M.w)) :
    N.nodePrime ≠ M.initialPrime := by
  intro h
  have hu := (N.bounds_of_comap M hρ hρ' hd (J := IsLocalRing.maximalIdeal N.A) h N.u).1
    (mem_nonunits_iff.mpr N.params.left.not_isUnit)
  have hw := (N.bounds_of_comap M hρ hρ' hd (J := IsLocalRing.maximalIdeal N.A) h N.w).1
    (mem_nonunits_iff.mpr N.params.right.not_isUnit)
  have hl := (mul_le_mul hu hw zero_le zero_le).trans_lt (mul_lt_of_lt_one_right hρ hρ')
  rw [← map_mul, ← map_mul, he, path, arc_mul] at hl
  exact (lt_irrefl _) hl

/-- Endpoints whose component primes agree in the chart have the same
normalized component valuation. -/
theorem terminal_branch (hd : N.HasDenominators)
    (he : algebraMap N.A K (N.u * N.w) = algebraMap M.A K (M.u * M.w))
    (h : N.terminalPrime = M.initialPrime) :
    N.Branch N.u ρ (M.path hρ hρ' 0) := by
  refine ⟨by rw [he, path, arc_mul], fun a ha => ?_⟩
  exact (N.bounds_of_comap M hρ hρ' hd (J := Ideal.span {N.u}) h a).2
    (fun hdv => ha (Ideal.mem_span_singleton.mp hdv))

end SplitNode

/-- Construct the circuit from a cycle of distinct components and
distinct nodes. Only incidence of the primes on the affine open and
the common smoothing parameter are needed for gluing. -/
def NodeCircuit.ofCharts {n : ℕ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (N : ZMod n → SplitNode R K) (hd : ∀ i, (N i).HasDenominators)
    {δ : K} (hs : ∀ i, algebraMap (N i).A K ((N i).u * (N i).w) = δ)
    (join : ∀ i, (N i).terminalPrime = (N (i + 1)).initialPrime)
    (components : Function.Injective fun i => (N i).initialPrime)
    (nodes : Function.Injective fun i => (N i).nodePrime) :
    NodeCircuit R K ρ n where
  node := N
  vertex i := (N i).path hρ hρ' 0
  start i := ⟨arc_mul .., fun a => ((N i).initial_bounds hρ hρ' a).2⟩
  finish i := (N i).terminal_branch (N (i + 1)) hρ hρ' (hd i)
    ((hs i).trans (hs (i + 1)).symm) (join i)
  separate := by
    have disjoint (i j : ZMod n) : (N i).nodePrime ≠ (N j).initialPrime :=
      (N i).node_ne_initial (N j) hρ hρ' (hd i) ((hs i).trans (hs j).symm)
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, SplitNode.initial_center] at h
    · refine Prod.ext ?_ rfl
      apply components
      exact SetLike.coe_injective h
    · exact (disjoint j i (SetLike.coe_injective h.symm)).elim
    · exact (disjoint i j (SetLike.coe_injective h)).elim
    · refine Prod.ext ?_ rfl
      apply nodes
      exact SetLike.coe_injective h

end SectionConjecture.Standard.NodeExpansion

end
